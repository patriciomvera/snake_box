import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s36640 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 8781451909986754379812) (lf 57349)) (node (lf 58827831894059) (lf 92361929850896) (lf 58827831894059) (lf 58827831894059)) (node (lf 140200686117039) (lf 837761897721184296) (lf 140200686117039) (lf 140200686117039)) (node (lf 1990887) (lf 1153044111160246308) (lf 1990887) (lf 1990887))) (node (node (lf 113810124955783) (lf 3539285) (lf 9445804913718660546598) (lf 113810124955783)) (node (lf 7010555477762724118670) (lf 1008916274136809488) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13893165191) (lf 1144037459110920236) (lf 13893165191) (lf 13893165191)) (node (lf 16846282987) (lf 1044951125986181200) (lf 16846282987) (lf 16846282987))) (node (node (lf 119309428007061) (lf 13086654480) (lf 1071953475719888944) (lf 119309428007061)) (node (lf 64324987297813) (lf 7379517368183718068248) (lf 64324987297813) (lf 64324987297813)) (node (lf 8191291231262545068174) (lf 927851479636181044) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 64329148440629) (lf 1152996279987961864) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 88859811120685952352403462) (lf 116561319460916) (lf 1062957271447273532) (lf 88859811120685952352403462)) (node (lf 105565532782744) (lf 927828389891833886) (lf 105565532782744) (lf 105565532782744)) (node (lf 8120901717) (lf 8265069192104676802624) (lf 8120901717) (lf 8120901717)) (node (lf 140204310388927) (lf 6494019607249497178132) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4630683653) (lf 3162419) (lf 1071946878650122276) (lf 4630683653)) (node (lf 59927477723179) (lf 105557411594256) (lf 59927477723179) (lf 59927477723179)) (node (lf 9371806279240076607646) (lf 837765192095219756) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15906709733) (lf 950373881993625642) (lf 15906709733) (lf 15906709733))) (node (node (lf 5436219409) (lf 3539297) (lf 7231952432688632627242) (lf 5436219409)) (node (lf 35737416605713) (lf 6715326495137909162008) (lf 35737416605713) (lf 35737416605713)) (node (lf 99135754527527676485861384) (lf 8264961095818015064110) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449731119) (lf 666607515668217864) (lf 7449731119) (lf 7449731119))) (node (node (lf 1269909) (lf 139646432993296) (lf 9003074054247129382960) (lf 1269909)) (node (lf 101717107957927) (lf 7600959361861928157208) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101206735) (lf 7600896327959819272246) (lf 15101206735) (lf 15101206735)) (node (lf 17114783927) (lf 6272631653468280750094) (lf 17114783927) (lf 17114783927))) (node (node (lf 22542605918217) (lf 927848738507571264) (lf 1099009158747635772) (lf 22542605918217)) (node (lf 138001528610987) (lf 8264979101420431556638) (lf 138001528610987) (lf 138001528610987)) (node (lf 761931) (lf 1008919574282502222) (lf 761931) (lf 761931)) (node (lf 8657838145) (lf 855765297222090772) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 7305658333200028598407) (lf 3277117) (lf 8781713118765142343716) (lf 7305658333200028598407)) (node (lf 34637770743847) (lf 1144009971319816208) (lf 34637770743847) (lf 34637770743847)) (node (lf 141300197744825) (lf 837769590141796396) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040927463) (lf 1044957720908464176) (lf 16040927463) (lf 16040927463))) (node (node (lf 10182981059645083369476) (lf 3506545) (lf 8560145027595900534826) (lf 10182981059645083369476)) (node (lf 63225878470707) (lf 783709901133545496) (lf 63225878470707) (lf 63225878470707)) (node (lf 8560262138234951729288) (lf 7822320302841473335342) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976881) (lf 7674593206973476683784) (lf 7449976881) (lf 7449976881))) (node (node (lf 4362330129) (lf 878301993499017246) (lf 1153019369732145202) (lf 4362330129)) (node (lf 9076653868811560468630) (lf 6715371534432717832222) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704738771093) (lf 9371873831031705026614) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056435) (lf 792711603769704462) (lf 2056435) (lf 2056435))) (node (node (lf 57727649128457) (lf 116561319755860) (lf 9445777915210640457808) (lf 57727649128457)) (node (lf 1564735) (lf 8265096195010743402526) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 1062924286098661384) (lf 1663131) (lf 1663131)) (node (lf 3178761) (lf 7674593222366639472676) (lf 3178761) (lf 3178761)))) (node (node (node (lf 109961364447366) (lf 3162439) (lf 828753594928267302) (lf 109961364447366)) (node (lf 105015240155303) (lf 1144014369366392848) (lf 105015240155303) (lf 105015240155303)) (node (lf 46734143692805) (lf 954868679756480556) (lf 46734143692805) (lf 46734143692805)) (node (lf 66527500509225) (lf 127558314950716) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12282159251) (lf 3359103) (lf 9445831937515448074282) (lf 12282159251)) (node (lf 64325255864371) (lf 7600842268271616311320) (lf 64325255864371) (lf 64325255864371)) (node (lf 1695823) (lf 1008906378532012084) (lf 1695823) (lf 1695823)) (node (lf 8657707057) (lf 8707655911099364409352) (lf 8657707057) (lf 8657707057))) (node (node (lf 88253503491431971867082756) (lf 107215269134380) (lf 8560145035292481929272) (lf 88253503491431971867082756)) (node (lf 66524816023593) (lf 1008893184392396830) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777863) (lf 9371846811632964010042) (lf 1777863) (lf 1777863)) (node (lf 17181868268) (lf 8707718964792682594318) (lf 17181868268) (lf 17181868268))) (node (node (lf 101716168319113) (lf 1008889885857349648) (lf 101716168319113) (lf 101716168319113)) (node (lf 69823216705567) (lf 7084333443002902364200) (lf 69823216705567) (lf 69823216705567)) (node (lf 141302345441489) (lf 950352990869733412) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522841) (lf 6567833613938326896676) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 155655) (lf 3162411) (lf 7010591500505180471332) (lf 155655)) (node (lf 90068884532267569981440010) (lf 837761893560287248) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 140200551866551) (lf 9371810772940340330536) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990851) (lf 122606687060006) (lf 1990851) (lf 1990851))) (node (node (lf 113260302033030) (lf 3473751) (lf 7010555475006696325162) (lf 113260302033030)) (node (lf 8781505959233624260750) (lf 113257751363600) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 57729259987013) (lf 864786790262145070) (lf 57729259987013) (lf 57729259987013)) (node (lf 15772246187) (lf 1099000918584492112) (lf 15772246187) (lf 15772246187))) (node (node (lf 972878684850667668) (lf 107214866432016) (lf 8707718983484380266544) (lf 972878684850667668)) (node (lf 1499191) (lf 9371765728147973521432) (lf 1499191) (lf 1499191)) (node (lf 1712209) (lf 1144024264971190324) (lf 1712209) (lf 1712209)) (node (lf 13724904574675183108148) (lf 8707745983091911983112) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 100616656707719) (lf 878304194132918326) (lf 1044949469739221052) (lf 100616656707719)) (node (lf 33539064487979) (lf 1144001175226843166) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288921) (lf 1008911877701107776) (lf 6510288921) (lf 6510288921)) (node (lf 9445881518900173848766) (lf 792714902304587796) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 2617319431) (lf 3391797) (lf 8707718976887310499876) (lf 2617319431)) (node (lf 59927477723173) (lf 123151745122320) (lf 59927477723173) (lf 59927477723173)) (node (lf 4362592317) (lf 954858784151683116) (lf 4362592317) (lf 4362592317)) (node (lf 16443613413) (lf 1071979318270083114) (lf 16443613413) (lf 16443613413))) (node (node (lf 82814444134824463330082835) (lf 3309923) (lf 8781478934883053535274) (lf 82814444134824463330082835)) (node (lf 4362477609) (lf 7822131139562495524888) (lf 4362477609) (lf 4362477609)) (node (lf 114912455614601) (lf 7379535394676855488558) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203773452463) (lf 6493992579054663139336) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 4228112399) (lf 878297595049787416) (lf 828760191998033970) (lf 4228112399)) (node (lf 135802505339063) (lf 9371846792941266337816) (lf 135802505339063) (lf 135802505339063)) (node (lf 696403) (lf 9371783759039157452854) (lf 696403) (lf 696403)) (node (lf 70926621122617) (lf 7010501416418004992014) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 57727649128487) (lf 1144021520621748288) (lf 8707908142365311565886) (lf 57727649128487)) (node (lf 1126004372998078634) (lf 7600923336363444011038) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1007699) (lf 1144037459111116896) (lf 1007699) (lf 1007699)) (node (lf 17248821441) (lf 1062930883168141332) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 40134926016521) (lf 3277119) (lf 9445831934216913190948) (lf 40134926016521)) (node (lf 61027123585067) (lf 109955995041808) (lf 61027123585067) (lf 61027123585067)) (node (lf 1153027620231119024) (lf 1008906378532012076) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16577847527) (lf 1153037514895786032) (lf 16577847527) (lf 16577847527))) (node (node (lf 14295408787) (lf 3309941) (lf 9002893906963499352106) (lf 14295408787)) (node (lf 92487031319405306755432466) (lf 864774695634173976) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7181295691) (lf 927837188803641390) (lf 7181295691) (lf 7181295691)) (node (lf 8657952849) (lf 6789167505832317108232) (lf 8657952849) (lf 8657952849))) (node (node (lf 6509764625) (lf 900827138461597726) (lf 9445669812326908952626) (lf 6509764625)) (node (lf 31339772813337) (lf 7822176178857304195102) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098997070630109332) (lf 1008906380142968886) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17114816747) (lf 828740400788733966) (lf 17114816747) (lf 17114816747))) (node (node (lf 101716168335525) (lf 139651063988344) (lf 9003074085033454960744) (lf 101716168335525)) (node (lf 69823350956091) (lf 1144001175227400222) (lf 69823350956091) (lf 69823350956091)) (node (lf 794719) (lf 1004399483456716814) (lf 794719) (lf 794719)) (node (lf 3162383) (lf 6494019616045590200356) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2885804043) (lf 3408201) (lf 882796790993616934) (lf 2885804043)) (node (lf 131404458762415) (lf 954865381221548048) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295834821) (lf 927851479636181036) (lf 14295834821) (lf 14295834821)) (node (lf 128108541542600) (lf 134154579509308) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1253401) (lf 3473791) (lf 9002812845468741419056) (lf 1253401)) (node (lf 29140480991253) (lf 9371729699350954491928) (lf 29140480991253) (lf 29140480991253)) (node (lf 100949364644900102929465358) (lf 900822184887795764) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380158383141290032) (lf 828737102253850632) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 88255274414894044026257412) (lf 123158389325868) (lf 9445669815625443835960) (lf 88255274414894044026257412)) (node (lf 94300641436780481776877608) (lf 6715398556030482104350) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 2023635) (lf 9371873833230728282170) (lf 2023635) (lf 2023635)) (node (lf 69826975227967) (lf 9445777878926756741134) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 128105521225897) (lf 86864371630096) (lf 128105521225897) (lf 128105521225897)) (node (lf 69823216607263) (lf 9371729708147047514152) (lf 69823216607263) (lf 69823216607263)) (node (lf 1153045214564909264) (lf 950360687451242532) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3490079) (lf 7674638258362913259556) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3326251) (lf 8781478931584518651940) (lf 1204359)) (node (lf 15704899755) (lf 954855485616750608) (lf 15704899755) (lf 15704899755)) (node (lf 105015642808479) (lf 927833890268758056) (lf 105015642808479) (lf 105015642808479)) (node (lf 7852597349) (lf 1004399485335765034) (lf 7852597349) (lf 7852597349))) (node (node (lf 26939175854089) (lf 3490139) (lf 8707655929791062081578) (lf 26939175854089)) (node (lf 35737416622121) (lf 1144030862041055248) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535120437257) (lf 1008901980485484590) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941739) (lf 1153051261945249900) (lf 1941739) (lf 1941739))) (node (node (lf 1269787) (lf 109964249595920) (lf 8560226095687728234544) (lf 1269787)) (node (lf 34638307680295) (lf 7822257240352062128152) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510223439) (lf 1144027563506122804) (lf 6510223439) (lf 6510223439)) (node (lf 2023543) (lf 9002947931467330224136) (lf 2023543) (lf 2023543))) (node (node (lf 819750800968704134) (lf 900827140340645946) (lf 1153035862406725692) (lf 819750800968704134)) (node (lf 94905178124558541550665770) (lf 7822239229252087496734) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101272277) (lf 927851482454802504) (lf 15101272277) (lf 15101272277)) (node (lf 70927023808609) (lf 7010564470111323176980) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 10134560903) (lf 3506487) (lf 8560172045895129923620) (lf 10134560903)) (node (lf 34637904994347) (lf 819750793317302288) (lf 34637904994347) (lf 34637904994347)) (node (lf 35738222010417) (lf 100059182432300) (lf 35738222010417) (lf 35738222010417)) (node (lf 15369543845) (lf 801737496265637936) (lf 15369543845) (lf 15369543845))) (node (node (lf 12013723795) (lf 3195245) (lf 936842186350624810) (lf 12013723795)) (node (lf 106114751783081) (lf 756688303235072024) (lf 106114751783081) (lf 106114751783081)) (node (lf 128106595131529) (lf 837765196256067630) (lf 128106595131529) (lf 128106595131529)) (node (lf 1144045712696983726) (lf 7231862342004387381256) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 999886538786652302) (lf 900827138058944536) (lf 9445561725935851864114) (lf 999886538786652302)) (node (lf 100617327796375) (lf 954846691940007960) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728707) (lf 864791192066850870) (lf 1728707) (lf 1728707)) (node (lf 113643749955258445950943288) (lf 8781388847497343172622) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 31339370061861) (lf 1144024269602144328) (lf 9445804926912800079934) (lf 31339370061861)) (node (lf 35738222026805) (lf 9371810767442782191646) (lf 35738222026805) (lf 35738222026805)) (node (lf 104576584825608356753915930) (lf 1004399483054063624) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3227907) (lf 9445588731040941719572) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79791760605869319544422404) (lf 3473729) (lf 8560054953404329705510) (lf 79791760605869319544422404)) (node (lf 61026049777679) (lf 8053489680) (lf 61026049777679) (lf 61026049777679)) (node (lf 565315) (lf 900822184887795756) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 1153019369732333618) (lf 15503777959) (lf 15503777959))) (node (node (lf 2080579607) (lf 3424633) (lf 8707908131370195288106) (lf 2080579607)) (node (lf 102266796662930) (lf 1008889885857513496) (lf 102266796662930) (lf 102266796662930)) (node (lf 1712331) (lf 9371900848231422787630) (lf 1712331) (lf 1712331)) (node (lf 7315726417) (lf 8560054936911655288840) (lf 7315726417) (lf 7315726417))) (node (node (lf 1297089473536049168) (lf 107212987891742) (lf 855785088431390776) (lf 1297089473536049168)) (node (lf 66524816023607) (lf 783713199668428830) (lf 66524816023607) (lf 66524816023607)) (node (lf 974937) (lf 7600923351756606799930) (lf 974937) (lf 974937)) (node (lf 17249034485) (lf 855761998687207438) (lf 17249034485) (lf 17249034485))) (node (node (lf 97318121824393) (lf 783709901133381648) (lf 97318121824393) (lf 97318121824393)) (node (lf 35738356146207) (lf 837761893560320040) (lf 35738356146207) (lf 35738356146207)) (node (lf 1843423) (lf 1004407180038225934) (lf 1843423) (lf 1843423)) (node (lf 3375377) (lf 7010528450110397169700) (lf 3375377) (lf 3375377)))) (node (node (node (lf 43432789811215) (lf 3359055) (lf 1071947978161750054) (lf 43432789811215)) (node (lf 131403384971431) (lf 900825483422728208) (lf 131403384971431) (lf 131403384971431)) (node (lf 6912811079) (lf 1144024264971190316) (lf 6912811079) (lf 6912811079)) (node (lf 128108541313192) (lf 140752454680636) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 3825410069) (lf 107212584452112) (lf 8560118009296671146032) (lf 3825410069)) (node (lf 33538930286613) (lf 900803493190074392) (lf 33538930286613) (lf 33538930286613)) (node (lf 131405666967755) (lf 102262634922036) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577896691) (lf 9445561702846107680776) (lf 16577896691) (lf 16577896691))) (node (node (lf 15302197413) (lf 878307492130979886) (lf 882809985133166652) (lf 15302197413)) (node (lf 106115288719529) (lf 7600842271570151194654) (lf 106115288719529) (lf 106115288719529)) (node (lf 1826967) (lf 1008908579166224442) (lf 1826967) (lf 1826967)) (node (lf 115457138711701987074490430) (lf 738671706776043540) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8560118009301034123428) (lf 837756396002066448) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115691405495) (lf 927833887449972776) (lf 106115691405495) (lf 106115691405495)) (node (lf 876647) (lf 1004407181514620964) (lf 876647) (lf 876647)) (node (lf 3227941) (lf 9002803831672416895012) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1409359877) (lf 3522863) (lf 882795691481989156) (lf 1409359877)) (node (lf 33538393350187) (lf 95660598984720) (lf 33538393350187) (lf 33538393350187)) (node (lf 7084410014100092207262) (lf 9371954888128416448552) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7315693605) (lf 122606955495466) (lf 7315693605) (lf 7315693605))) (node (node (lf 44533509398543) (lf 3440993) (lf 801734196187250730) (lf 44533509398543)) (node (lf 4362477615) (lf 6198817661073102192664) (lf 4362477615) (lf 4362477615)) (node (lf 57729796874249) (lf 7084369475098456277038) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960527) (lf 639585917903945736) (lf 7449960527) (lf 7449960527))) (node (node (lf 1532059) (lf 123151745310736) (lf 8707908134668730171440) (lf 1532059)) (node (lf 93696104730989123407855654) (lf 7379562404179991855128) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53331750363153) (lf 123153356161076) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523800631) (lf 8781713103371979554824) (lf 8523800631) (lf 8523800631))) (node (node (lf 1035927981531652230) (lf 107214866939962) (lf 1153049056546455612) (lf 1035927981531652230)) (node (lf 105015911276715) (lf 7084387480700872769566) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272217) (lf 9371954905720602493000) (lf 15101272217) (lf 15101272217)) (node (lf 70927023611969) (lf 828743699323617300) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 9445669804630327558180) (lf 11208351879)) (node (lf 26941189316623) (lf 927837185984806928) (lf 26941189316623) (lf 26941189316623)) (node (lf 8657575997) (lf 116553870114860) (lf 8657575997) (lf 8657575997)) (node (lf 7047274535) (lf 950363986791481392) (lf 7047274535) (lf 7047274535))) (node (node (lf 46732801122323) (lf 3375473) (lf 1098971775351881770) (lf 46732801122323)) (node (lf 12886352040) (lf 7379454317788934766616) (lf 12886352040) (lf 12886352040)) (node (lf 128107668906121) (lf 8265006131814288850990) (lf 128107668906121) (lf 128107668906121)) (node (lf 9372022478413690945710) (lf 8781388844198808289288) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 8191210140077751713934) (lf 1144021517937393688) (lf 1044932977064640562) (lf 8191210140077751713934)) (node (lf 9076653869361651925158) (lf 1143997876692516888) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 900819989085880374) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955257345633878072) (lf 6789167509130851991566) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 57728185999397) (lf 113257751363651) (lf 9003074065242245660740) (lf 57728185999397)) (node (lf 11658630518499585720364) (lf 900806794946347038) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1728715) (lf 1004417075240370184) (lf 1728715) (lf 1728715)) (node (lf 3350935) (lf 6272640672762163413028) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110511187370119) (lf 3195205) (lf 792724797909237798) (lf 110511187370119)) (node (lf 97318524510375) (lf 900819985864507408) (lf 97318524510375) (lf 97318524510375)) (node (lf 1630403) (lf 102262634922028) (lf 1630403) (lf 1630403)) (node (lf 8121032805) (lf 122608297689148) (lf 8121032805) (lf 8121032805))) (node (node (lf 10671562903) (lf 3539321) (lf 8781713122063677227050) (lf 10671562903)) (node (lf 1089973376620322962) (lf 6715398552731947221016) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1712325) (lf 837769590141796404) (lf 1712325) (lf 1712325)) (node (lf 7315529777) (lf 792708305234821128) (lf 7315529777) (lf 7315529777))) (node (node (lf 417827) (lf 1008913530189774888) (lf 1062950674377441336) (lf 417827)) (node (lf 35737953542169) (lf 864777994169057310) (lf 35737953542169) (lf 35737953542169)) (node (lf 974871) (lf 7600959380553625829434) (lf 974871) (lf 974871)) (node (lf 140754267570412) (lf 1062927584633257998) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 128104447402121) (lf 864774695634010128) (lf 128104447402121) (lf 128104447402121)) (node (lf 34638576148511) (lf 1008898681950535720) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843297) (lf 950352989795991572) (lf 1843297) (lf 1843297)) (node (lf 3293461) (lf 8707628904894762926116) (lf 3293461) (lf 3293461)))) (node (node (node (lf 81605370723237347941498886) (lf 3490127) (lf 8707800042780114944038) (lf 81605370723237347941498886)) (node (lf 105015105872015) (lf 105561169854480) (lf 105015105872015) (lf 105015105872015)) (node (lf 13893181639) (lf 1144027563506122796) (lf 13893181639) (lf 13893181639)) (node (lf 7315742763) (lf 1153044112905076798) (lf 7315742763) (lf 7315742763))) (node (node (lf 101715094462613) (lf 13086588944) (lf 882802288551755824) (lf 101715094462613)) (node (lf 64325255864341) (lf 83570937200664) (lf 64325255864341) (lf 64325255864341)) (node (lf 113813078204559) (lf 954868679756480564) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 1044909887320457224) (lf 16846315699) (lf 16846315699))) (node (node (lf 88858040197222780681601030) (lf 107214597963828) (lf 1071961172301299772) (lf 88858040197222780681601030)) (node (lf 105565532897448) (lf 819741997224329246) (lf 105565532897448) (lf 105565532897448)) (node (lf 9076798002143725928598) (lf 7822320312737077985344) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141304358953199) (lf 8781388850795878055956) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 8560118009301034107016) (lf 954849988058529808) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115691372719) (lf 7600878305864728363048) (lf 106115691372719) (lf 106115691372719)) (node (lf 1925349) (lf 1044957720103157796) (lf 1925349) (lf 1925349)) (node (lf 3162407) (lf 7010564478907416199204) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 9002812838871671652388) (lf 90117)) (node (lf 90067113590792198824411146) (lf 783718697226534928) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 140200686117023) (lf 7600923341861002149928) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892547) (lf 950352991003951142) (lf 1892547) (lf 1892547))) (node (node (lf 113811198697607) (lf 3359063) (lf 6567833617236861780010) (lf 113811198697607)) (node (lf 8781505959783715651750) (lf 109959216431120) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15503777927) (lf 139646433427500) (lf 15503777927) (lf 15503777927)) (node (lf 16040943819) (lf 1044957723055947856) (lf 16040943819) (lf 16040943819))) (node (node (lf 119309428007049) (lf 100060054863888) (lf 1098975073886765104) (lf 119309428007049)) (node (lf 93091568025198314593337364) (lf 7822239225953552613400) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8781650092566125297806) (lf 954873077803057204) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528305913909) (lf 7674701293364533772296) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 100617059377319) (lf 123158389325876) (lf 1071964470836232252) (lf 100617059377319)) (node (lf 1531963) (lf 954849988058710046) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 927847084408291392) (lf 5973385241) (lf 5973385241)) (node (lf 9445881521099734106334) (lf 6567806583544469602324) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630814725) (lf 3195187) (lf 1098968476816998436) (lf 4630814725)) (node (lf 33538393350181) (lf 109955994976272) (lf 33538393350181) (lf 33538393350181)) (node (lf 1581121) (lf 864786790262095916) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 1044951123436044330) (lf 16443580645) (lf 16443580645))) (node (node (lf 10035389090457605750792) (lf 3162467) (lf 7674674290458467172394) (lf 10035389090457605750792)) (node (lf 4362477613) (lf 6862900447727854010392) (lf 4362477613) (lf 4362477613)) (node (lf 128106595147973) (lf 819750797746552878) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826438324303) (lf 7674512142180183867400) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1261716) (lf 139651063988240) (lf 9445795912016963928112) (lf 1261716)) (node (lf 101717107957911) (lf 7822320290746845429784) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085573321) (lf 7822257256844736544822) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577781943) (lf 6493992582353198022670) (lf 16577781943) (lf 16577781943))) (node (node (lf 57727112241189) (lf 954870336271843392) (lf 1153052355081388092) (lf 57727112241189)) (node (lf 102816351084699) (lf 837756400163045406) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007709) (lf 1144027563506466894) (lf 1007709) (lf 1007709)) (node (lf 17249067233) (lf 882786895388966932) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1122313) (lf 3162431) (lf 9003074047650059616292) (lf 1122313)) (node (lf 25841409253391) (lf 100059182432272) (lf 25841409253391) (lf 25841409253391)) (node (lf 141300197744817) (lf 900819985864507436) (lf 141300197744817) (lf 141300197744817)) (node (lf 16577798375) (lf 1062965522348212272) (lf 16577798375) (lf 16577798375))) (node (node (lf 10182981059645284720644) (lf 3391859) (lf 8707718980185845383210) (lf 10182981059645284720644)) (node (lf 92484965266054652776169490) (lf 83566373732376) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8560262142083443769480) (lf 8265042160611307880494) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8657952873) (lf 8560036922513145774088) (lf 8657952873) (lf 8657952873))) (node (node (lf 6509813777) (lf 878304192522305566) (lf 8560145031993947045938) (lf 6509813777)) (node (lf 1515577) (lf 7084306415907579953182) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 8265096208204882935862) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056427) (lf 8781442890692871716878) (lf 2056427) (lf 2056427))) (node (node (lf 57728185999369) (lf 1144030866671910996) (lf 8781713142954398154832) (lf 57728185999369)) (node (lf 35738356244535) (lf 9371900839435329765406) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056347) (lf 950352989393338382) (lf 2056347) (lf 2056347)) (node (lf 3211529) (lf 8560036937906308562980) (lf 3211529) (lf 3211529)))) (node (node (node (lf 109962438189190) (lf 3293511) (lf 8560118003799113007142) (lf 109962438189190)) (node (lf 97318524477583) (lf 864793387331960848) (lf 97318524477583) (lf 97318524477583)) (node (lf 11953940559313576148996) (lf 1008911876090232876) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751456828358694338600) (lf 129756532932668) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10671546503) (lf 3383707) (lf 6789203556619568693296) (lf 10671546503)) (node (lf 33538661834789) (lf 7822203197156533583896) (lf 33538661834789) (lf 33538661834789)) (node (lf 61028331806735) (lf 100063611633716) (lf 61028331806735) (lf 61028331806735)) (node (lf 13577380159482921549904) (lf 801715504489578504) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 88255274414894044227608610) (lf 109964249595948) (lf 8707718987882426777656) (lf 88255274414894044227608610)) (node (lf 66524816023577) (lf 86869472018462) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023641) (lf 7822347331036307374138) (lf 2023641) (lf 2023641)) (node (lf 2089087) (lf 8560226076996030562318) (lf 2089087) (lf 2089087))) (node (node (lf 128105521160357) (lf 83570936971280) (lf 128105521160357) (lf 128105521160357)) (node (lf 34638307647519) (lf 7822203205952626606120) (lf 34638307647519) (lf 34638307647519)) (node (lf 123709958062288) (lf 1004396186398179364) (lf 123709958062288) (lf 123709958062288)) (node (lf 3359007) (lf 6789194542823244169252) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 548875) (lf 3195179) (lf 7674674287159932289060) (lf 548875)) (node (lf 129205167055019) (lf 864783491727163408) (lf 129205167055019) (lf 129205167055019)) (node (lf 105015911243935) (lf 8265042157312772997160) (lf 105015911243935) (lf 105015911243935)) (node (lf 1089999768121016514) (lf 1004417077253636134) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 113261375774854) (lf 3490135) (lf 7231916403891613597738) (lf 113261375774854)) (node (lf 1450033) (lf 1144027563506122768) (lf 1450033) (lf 1450033)) (node (lf 40136939708425) (lf 900815587817979950) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 1153037517043269712) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7969822186296669536392) (lf 105557613084688) (lf 7674728336952530599984) (lf 7969822186296669536392)) (node (lf 34638441930803) (lf 7084387477402337886232) (lf 34638441930803) (lf 34638441930803)) (node (lf 53331750412361) (lf 954876376337989684) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662549) (lf 8560226073697495678984) (lf 16443662549) (lf 16443662549))) (node (node (lf 127005875314855) (lf 927848737836482614) (lf 1062963868517138492) (lf 127005875314855)) (node (lf 34638576115755) (lf 6863008537417445982238) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901705) (lf 9371954901322555981888) (lf 8120901705) (lf 8120901705)) (node (lf 9408965512754617893054) (lf 8707655917696434176020) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617368583) (lf 3359031) (lf 8781505953182282924068) (lf 2617368583)) (node (lf 11068532865974057410602) (lf 8053424144) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 35738356228145) (lf 1008901980485435436) (lf 35738356228145) (lf 35738356228145)) (node (lf 15906676901) (lf 1098994318964588586) (lf 15906676901) (lf 15906676901))) (node (node (lf 10134659219) (lf 3342691) (lf 9445561721537805353002) (lf 10134659219)) (node (lf 3288670225) (lf 8264852997332330070040) (lf 3288670225) (lf 3288670225)) (node (lf 128106595147913) (lf 7600896323561772761134) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407143362735) (lf 6789140484234552836104) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 86441664369572064459407374) (lf 107212584681496) (lf 7674674294856513683506) (lf 86441664369572064459407374)) (node (lf 135802102669479) (lf 927825094175735832) (lf 135802102669479) (lf 135802102669479)) (node (lf 680003) (lf 7379562420672666271798) (lf 680003) (lf 680003)) (node (lf 66528306077753) (lf 7674584203072756809742) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31338833174537) (lf 954873085252239432) (lf 9003056047545201262654) (lf 31338833174537)) (node (lf 1126004372998078618) (lf 7822284265248361283614) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1007691) (lf 1004392885984198664) (lf 1007691) (lf 1007691)) (node (lf 141304291655872) (lf 1098959680723976212) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 6789167522324991524902) (lf 40134926082057)) (node (lf 61026049810447) (lf 113254932578320) (lf 61026049810447) (lf 61026049810447)) (node (lf 140750441922744) (lf 100063611633708) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040911047) (lf 1153044111965552688) (lf 16040911047) (lf 16040911047))) (node (node (lf 14295441557) (lf 3252619) (lf 8560226092389193351210) (lf 14295441557)) (node (lf 102816619585683) (lf 900803493190008856) (lf 102816619585683) (lf 102816619585683)) (node (lf 1695947) (lf 9371873826633658515502) (lf 1695947) (lf 1695947)) (node (lf 8657952817) (lf 765686707470549000) (lf 8657952817) (lf 8657952817))) (node (node (lf 6510092313) (lf 927848736225869854) (lf 9003056040948131495986) (lf 6510092313)) (node (lf 66524279136309) (lf 8264898036627138740254) (lf 66524279136309) (lf 66524279136309)) (node (lf 1098995421161226388) (lf 9371954895824997842998) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114816699) (lf 8560117990604973473806) (lf 17114816699) (lf 17114816699))) (node (node (lf 92919941079177) (lf 711652306021711888) (lf 9445804950002544263272) (lf 92919941079177)) (node (lf 35738356211759) (lf 783718697226567720) (lf 35738356211759) (lf 35738356211759)) (node (lf 778319) (lf 116008006680590) (lf 778319) (lf 778319)) (node (lf 3211535) (lf 6567806592340562624548) (lf 3211535) (lf 3211535)))) (node (node (node (lf 5033287691) (lf 3424585) (lf 936839987327369254) (lf 5033287691)) (node (lf 131403519221903) (lf 1008908577555300368) (lf 131403519221903) (lf 131403519221903)) (node (lf 1026937276696404162) (lf 954873077803057196) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 128108541542568) (lf 140746078969916) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1677910025) (lf 3506559) (lf 9445534703238575964208) (lf 1677910025)) (node (lf 64324987412517) (lf 819738698689445912) (lf 64324987412517) (lf 64324987412517)) (node (lf 100949364644900102929432590) (lf 927843783054671924) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1990771) (lf 7674674271766769500168) (lf 1990771) (lf 1990771))) (node (node (lf 1376421) (lf 139651063988268) (lf 8707908139066776682552) (lf 1376421)) (node (lf 94300641405253634983526424) (lf 6862972508620426952734) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1728663) (lf 8265096210403906191418) (lf 1728663) (lf 1728663)) (node (lf 115457138711704186634747998) (lf 6493992585651732906004) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 128104984289417) (lf 783713199668314128) (lf 128104984289417) (lf 128104984289417)) (node (lf 96111964126363120197550110) (lf 837761893560385576) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 843877) (lf 1004403882979688484) (lf 843877) (lf 843877)) (node (lf 3277089) (lf 8560081973902582349860) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1597575) (lf 3440941) (lf 9002839860469435924516) (lf 1597575)) (node (lf 15704998059) (lf 1008898681950502928) (lf 15704998059) (lf 15704998059)) (node (lf 140200551833775) (lf 9371873823335123632168) (lf 140200551833775) (lf 140200551833775)) (node (lf 7047258181) (lf 950357389318963242) (lf 7047258181) (lf 7047258181))) (node (node (lf 44531361898505) (lf 3318163) (lf 8781442906086034505770) (lf 44531361898505)) (node (lf 26941189333009) (lf 123153356161040) (lf 26941189333009) (lf 26941189333009)) (node (lf 57730333745221) (lf 95665565106222) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941733) (lf 1153052361456877678) (lf 1941733) (lf 1941733))) (node (node (lf 3959676955) (lf 113254932701200) (lf 8707800048277673082928) (lf 3959676955)) (node (lf 30239992635415) (lf 8264979098121896673304) (lf 30239992635415) (lf 30239992635415)) (node (lf 53331750412305) (lf 1008922871206674484) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523817079) (lf 9445669789237164769288) (lf 8523817079) (lf 8523817079))) (node (node (lf 1035927981531660455) (lf 927848738104918074) (lf 1062977062656868412) (lf 1035927981531660455)) (node (lf 94905178124558541550665754) (lf 8264961087021922041886) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368585) (lf 8265096218100487585864) (lf 14564368585) (lf 14564368585)) (node (lf 70927023808577) (lf 7674647256766074994708) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 11208302727) (lf 3522871) (lf 8560226089090658467876) (lf 11208302727)) (node (lf 26941189349391) (lf 837765192095219728) (lf 26941189349391) (lf 26941189349391)) (node (lf 4362575929) (lf 102258474123308) (lf 4362575929) (lf 4362575929)) (node (lf 9003074085041038983332) (lf 1004403883784994864) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12013756563) (lf 3244397) (lf 1044928579018129450) (lf 12013756563)) (node (lf 11879694504) (lf 6420223625954293252120) (lf 11879694504) (lf 11879694504)) (node (lf 128107668971721) (lf 9371783754641110941742) (lf 128107668971721) (lf 128107668971721)) (node (lf 1076488969238724782) (lf 7674584199774221926408) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 999903581552459926) (lf 927848735823216664) (lf 855781789896507442) (lf 999903581552459926)) (node (lf 135801968418983) (lf 9371900836136794882072) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990867) (lf 9371810780636921724982) (lf 1990867) (lf 1990867)) (node (lf 113643749955258445950812216) (lf 747675607495917582) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 26940786647049) (lf 954876383787122766) (lf 9445831948510564352062) (lf 26940786647049)) (node (lf 35738222026797) (lf 7600959365160463040542) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827019) (lf 1004403881100640264) (lf 1827019) (lf 1827019)) (node (lf 3252619) (lf 8560226080294565445652) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79791760605869320014209030) (lf 3522881) (lf 9002776811174164250662) (lf 79791760605869320014209030)) (node (lf 61027123585039) (lf 139646432870416) (lf 61027123585039) (lf 61027123585039)) (node (lf 581699) (lf 927843783054671916) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 1004417078461595704) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3691192343) (lf 3449251) (lf 8781695107665167712298) (lf 3691192343)) (node (lf 133053390700723) (lf 83570937135128) (lf 133053390700723) (lf 133053390700723)) (node (lf 15906463941) (lf 1008901982096457774) (lf 15906463941) (lf 15906463941)) (node (lf 7315726385) (lf 8707628889501600137224) (lf 7315726385) (lf 7315726385))) (node (node (lf 303139) (lf 1144021518340046878) (lf 882806686598266936) (lf 303139)) (node (lf 31339772715033) (lf 86864908615710) (lf 31339772715033) (lf 31339772715033)) (node (lf 729111) (lf 8265006138411358617658) (lf 729111) (lf 729111)) (node (lf 17249034477) (lf 882783596854083598) (lf 17249034477) (lf 17249034477))) (node (node (lf 128104984289447) (lf 83566373568528) (lf 128104984289447) (lf 128104984289447)) (node (lf 69823350956079) (lf 864783491727196200) (lf 69823350956079) (lf 69823350956079)) (node (lf 1827023) (lf 1004417075643023374) (lf 1827023) (lf 1827023)) (node (lf 3522833) (lf 7231889378995314442276) (lf 3522833) (lf 3522833)))) (node (node (node (lf 43433863553039) (lf 3408207) (lf 1153012772662378534) (lf 43433863553039)) (node (lf 105015105904783) (lf 927847081589604368) (lf 105015105904783) (lf 105015105904783)) (node (lf 4899528711) (lf 954876376337989676) (lf 4899528711) (lf 4899528711)) (node (lf 128108407095464) (lf 1044957721847988286) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 31337759285257) (lf 86865915133968) (lf 8707691961886615994416) (lf 31337759285257)) (node (lf 64325524332597) (lf 927825091356950552) (lf 64325524332597) (lf 64325524332597)) (node (lf 114912858300559) (lf 1144016568389681204) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443662515) (lf 855758700152324104) (lf 16443662515) (lf 16443662515))) (node (node (lf 1867941) (lf 954870335063883822) (lf 936853181466918972) (lf 1867941)) (node (lf 106115288719513) (lf 8264925058224903012382) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023623) (lf 9371954898024021098554) (lf 2023623) (lf 2023623)) (node (lf 115457101795695841518534718) (lf 7010501419716539875348) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8560081976655523119240) (lf 864777994168942608) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115691405487) (lf 1008898681950601256) (lf 106115691405487) (lf 106115691405487)) (node (lf 942187) (lf 950367284521107492) (lf 942187) (lf 942187)) (node (lf 3260709) (lf 9445525689442251440164) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 2483101701) (lf 3178801) (lf 936838887815741476) (lf 2483101701)) (node (lf 59926672416811) (lf 3490021392) (lf 59926672416811) (lf 59926672416811)) (node (lf 9371810785588751548590) (lf 1144006672785539112) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 7852564549) (lf 950363986388828202) (lf 7852564549) (lf 7852564549))) (node (node (lf 3288473609) (lf 3473761) (lf 9445534699940041080874) (lf 3288473609)) (node (lf 3288719377) (lf 711652306961285144) (lf 3288719377) (lf 3288719377)) (node (lf 99135754527527676485877828) (lf 7379517380278345973806) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449960495) (lf 7674485120582419595272) (lf 7449960495) (lf 7449960495))) (node (node (lf 10671579283) (lf 123158389325840) (lf 8781695110963702595632) (lf 10671579283)) (node (lf 93696104730989123407855638) (lf 8265006119719660945432) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5436416017) (lf 1144037459110920244) (lf 5436416017) (lf 5436416017)) (node (lf 17114783987) (lf 6051198666989325418510) (lf 17114783987) (lf 17114783987))) (node (node (lf 1384489) (lf 1144021520219095098) (lf 1071986461069115452) (lf 1384489)) (node (lf 105015911276699) (lf 7379535385880762466334) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564270233) (lf 1144024264971583560) (lf 14564270233) (lf 14564270233)) (node (lf 8658034785) (lf 7674674278363839266836) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 8707908128071660404772) (lf 13355835527)) (node (lf 61026184060967) (lf 954858784151683088) (lf 61026184060967) (lf 61026184060967)) (node (lf 4362543153) (lf 123151745187884) (lf 4362543153) (lf 4362543153)) (node (lf 7449927719) (lf 1004407182319927344) (lf 7449927719) (lf 7449927719))) (node (node (lf 46732801155093) (lf 3441009) (lf 1153014971685634090) (lf 46732801155093)) (node (lf 1466419) (lf 7600815246673852039192) (lf 1466419) (lf 1466419)) (node (lf 8560262142083443769540) (lf 864786794020339758) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449976937) (lf 6272640657369000624136) (lf 7449976937) (lf 7449976937))) (node (node (lf 2080579601) (lf 878294296917508126) (lf 1062947375842558002) (lf 2080579601)) (node (lf 9076653869361651925142) (lf 756691601769955358) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762089264516544363790356) (lf 9371846809433940754486) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2056315) (lf 765690006005432334) (lf 2056315) (lf 2056315))) (node (node (lf 57727112224777) (lf 113262784872526) (lf 8707908152260916215888) (lf 57727112224777)) (node (lf 11658630518499585720364) (lf 9371846796239801221150) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 2056403) (lf 1044957718224109576) (lf 2056403) (lf 2056403)) (node (lf 3482023) (lf 6494001601647080685604) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110512261111943) (lf 3227973) (lf 8560081975002093977638) (lf 110512261111943)) (node (lf 105015240155307) (lf 954863182198259728) (lf 105015240155307) (lf 105015240155307)) (node (lf 1663171) (lf 1144016568389681196) (lf 1663171) (lf 1663171)) (node (lf 8121032777) (lf 116012436029500) (lf 8121032777) (lf 8121032777))) (node (node (lf 10268893319) (lf 3187075) (lf 9003074050948594499626) (lf 10268893319)) (node (lf 33538930286643) (lf 6862972505321892069400) (lf 33538930286643) (lf 33538930286643)) (node (lf 1941713) (lf 864791188308672564) (lf 1941713) (lf 1941713)) (node (lf 8657903697) (lf 7231916385199915925512) (lf 8657903697) (lf 8657903697))) (node (node (lf 1351717) (lf 107213658980392) (lf 1071957873766400056) (lf 1351717)) (node (lf 66524816023605) (lf 900806791724892190) (lf 66524816023605) (lf 66524816023605)) (node (lf 103367511432038938879508502) (lf 7822320309438543102010) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17181917428) (lf 1071934784022216718) (lf 17181917428) (lf 17181917428))) (node (node (lf 101716705222821) (lf 900803493189845008) (lf 101716705222821) (lf 101716705222821)) (node (lf 69823216705591) (lf 92367030157352) (lf 69823216705591) (lf 69823216705591)) (node (lf 8657838173) (lf 801722103908155412) (lf 8657838173) (lf 8657838173)) (node (lf 3375385) (lf 8781415881189735350308) (lf 3375385) (lf 3375385)))) (node (node (node (lf 81605370723245044590043146) (lf 3539279) (lf 9445669805729839185958) (lf 81605370723245044590043146)) (node (lf 131404458746023) (lf 1144019866924613648) (lf 131404458746023) (lf 131404458746023)) (node (lf 15503794375) (lf 1008922871206674476) (lf 15503794375) (lf 15503794375)) (node (lf 7449960491) (lf 1004417079266902084) (lf 7449960491) (lf 7449960491))) (node (node (lf 101715094462601) (lf 95662008287248) (lf 936845484885508144) (lf 101715094462601)) (node (lf 33538661720085) (lf 1143997876691959832) (lf 33538661720085) (lf 33538661720085)) (node (lf 131405532717199) (lf 1008911876090232884) (lf 131405532717199) (lf 131405532717199)) (node (lf 9224480056519836713138) (lf 1062924286098374664) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88859811120685952419553314) (lf 107214866432052) (lf 1153025966801928252) (lf 88859811120685952419553314)) (node (lf 105565532897432) (lf 837756396002246686) (lf 105565532897432) (lf 105565532897432)) (node (lf 1777753) (lf 8265042170506912530496) (lf 1777753) (lf 1777753)) (node (lf 141304358953151) (lf 9002749779680795328532) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1400875) (lf 1008893184392282128) (lf 1400875) (lf 1400875)) (node (lf 106115691372703) (lf 8264961092519480180776) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990885) (lf 1062965521542905892) (lf 1990885) (lf 1990885)) (node (lf 3211559) (lf 7231925407792333471780) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155653) (lf 3424553) (lf 9445534696641506197540) (lf 155653)) (node (lf 90068884532267570048622626) (lf 92362466721808) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 105015911309487) (lf 8265006128515753967656) (lf 105015911309487) (lf 105015911309487)) (node (lf 1990891) (lf 1004399485067329574) (lf 1990891) (lf 1990891))) (node (node (lf 113811198828687) (lf 3408215) (lf 6789194546121779052586) (lf 113811198828687)) (node (lf 8781442908838841073806) (lf 1144024264971190288) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8486430125394151096454) (lf 819750793317351470) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943787) (lf 1071979320820219984) (lf 16040943787) (lf 16040943787))) (node (node (lf 828746454143238280) (lf 107214597963792) (lf 1153018270220517424) (lf 828746454143238280)) (node (lf 93091568007182266614972436) (lf 8264961083723387158552) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8781650092566125265038) (lf 1008916274136809524) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 64328208916533) (lf 8707718961494147710984) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 96218610196615) (lf 13087211572) (lf 1098986069003108412) (lf 96218610196615)) (node (lf 34638710399027) (lf 1008893184392462366) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288969) (lf 9371873836529263165504) (lf 6510288969) (lf 6510288969)) (node (lf 9445881521099733975230) (lf 7010528441314304147476) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1105927) (lf 3227955) (lf 1153011673150750756) (lf 1105927)) (node (lf 59926672416805) (lf 113254932512784) (lf 59926672416805) (lf 59926672416805)) (node (lf 35738356260921) (lf 900815587817930796) (lf 35738356260921) (lf 35738356260921)) (node (lf 15638241477) (lf 1062965521945559082) (lf 15638241477) (lf 15638241477))) (node (node (lf 1204243) (lf 3195235) (lf 8560118005998136262698) (lf 1204243)) (node (lf 3288702993) (lf 7084261376612771282968) (lf 3288702993) (lf 3288702993)) (node (lf 110514274869385) (lf 9371765740242601426990) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438094895) (lf 6125057697579801018376) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1302559) (lf 878288798956634136) (lf 9445804919216218685488) (lf 1302559)) (node (lf 135802102669491) (lf 8265042148516679974936) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101206729) (lf 8264979114614571089974) (lf 15101206729) (lf 15101206729)) (node (lf 1144050111280365750) (lf 6789140487533087719438) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 31339370061863) (lf 1008913531800387648) (lf 1153055653616320572) (lf 31339370061863)) (node (lf 138001260109995) (lf 9371783745845017919518) (lf 138001260109995) (lf 138001260109995)) (node (lf 761883) (lf 9371954912317672259668) (lf 761883) (lf 761883)) (node (lf 17249067201) (lf 936830091722719252) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 40133852209157) (lf 3211583) (lf 9445795905419894161444) (lf 40133852209157)) (node (lf 61026049810471) (lf 102258474123280) (lf 61026049810471) (lf 61026049810471)) (node (lf 141300197695665) (lf 927841584031383596) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638257863) (lf 1062972119417978928) (lf 15638257863) (lf 15638257863))) (node (node (lf 10268876947) (lf 3195253) (lf 7674728333653995716650) (lf 10268876947)) (node (lf 92487031319406406334308386) (lf 819738698689380376) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8560262142083443753096) (lf 900815591039369262) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449944145) (lf 8707610875103090622472) (lf 7449944145) (lf 7449944145))) (node (node (lf 6510092319) (lf 864777994370547742) (lf 9445588747533616136242) (lf 6510092319)) (node (lf 35737953558581) (lf 7379454321087469649950) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098997070630109380) (lf 954863184614424630) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2056379) (lf 801718803024461838) (lf 2056379) (lf 2056379))) (node (node (lf 89464347826477860678565896) (lf 123158389522528) (lf 9445795929609149972560) (lf 89464347826477860678565896)) (node (lf 35738356244527) (lf 1008893186003435550) (lf 35738356244527) (lf 35738356244527)) (node (lf 1126021966727823514) (lf 1004396184921784334) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3293449) (lf 8707610890496253411364) (lf 3293449) (lf 3293449)))) (node (node (node (lf 900812294652502150) (lf 3342663) (lf 8707691956389057855526) (lf 900812294652502150)) (node (lf 131403519221927) (lf 900822184887795728) (lf 131403519221927) (lf 131403519221927)) (node (lf 97926681115941660810297348) (lf 105561169854508) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608430249) (lf 129757338239036) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 12282224791) (lf 3408255) (lf 801737494722134064) (lf 12282224791)) (node (lf 33538661834773) (lf 8264925054926368129048) (lf 33538661834773) (lf 33538661834773)) (node (lf 100949364644900102929465414) (lf 1144014369366392884) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577380159482921353264) (lf 7674647250169005228040) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 88255274378863047984037892) (lf 113262784528428) (lf 8707746009480191049784) (lf 88255274378863047984037892)) (node (lf 66524279021593) (lf 1144001175226777630) (lf 66524279021593) (lf 66524279021593)) (node (lf 1777815) (lf 8265069188806141919290) (lf 1777815) (lf 1777815)) (node (lf 70927023726655) (lf 8707800029585975410702) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 128104447385737) (lf 1143997876691730448) (lf 128104447385737) (lf 128104447385737)) (node (lf 69823216672815) (lf 8264925063722461151272) (lf 69823216672815) (lf 69823216672815)) (node (lf 140752589668568) (lf 950356289404665892) (lf 140752589668568) (lf 140752589668568)) (node (lf 3440927) (lf 792723698397610020) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 548883) (lf 3244331) (lf 8560118002699601379364) (lf 548883)) (node (lf 12483674283) (lf 900812289282998288) (lf 12483674283) (lf 12483674283)) (node (lf 140200551866543) (lf 900812292504485928) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876069) (lf 1044957720237375526) (lf 1876069) (lf 1876069))) (node (node (lf 113261375897743) (lf 3539287) (lf 7674638261661448142890) (lf 113261375897743)) (node (lf 35737416622125) (lf 1008922871206674448) (lf 35737416622125) (lf 35737416622125)) (node (lf 57729259986953) (lf 927837185984856110) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 1153044114113036368) (lf 1941613) (lf 1941613))) (node (node (lf 972878684850667656) (lf 107215269134352) (lf 8560172052492199690288) (lf 972878684850667656)) (node (lf 31339772796967) (lf 7379535382582227583000) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436465225) (lf 1008919572671742004) (lf 5436465225) (lf 5436465225)) (node (lf 16443547861) (lf 8707800026287440527368) (lf 16443547861) (lf 16443547861))) (node (node (lf 100617059360903) (lf 1008913531129298998) (lf 1071971067906097212) (lf 100617059360903)) (node (lf 67624193450027) (lf 7084369466302363254814) (lf 67624193450027) (lf 67624193450027)) (node (lf 5973286937) (lf 1144019866925072448) (lf 5973286937) (lf 5973286937)) (node (lf 2105473) (lf 6789203541226405904404) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4765048839) (lf 3408183) (lf 9445588739837034741796) (lf 4765048839)) (node (lf 1433647) (lf 139646432804880) (lf 1433647) (lf 1433647)) (node (lf 4362592313) (lf 95665565057068) (lf 4362592313) (lf 4362592313)) (node (lf 16443547845) (lf 1153037514493132842) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403094675) (lf 3178857) (lf 855777391849996330) (lf 10403094675)) (node (lf 4362477585) (lf 711652312061558808) (lf 4362477585) (lf 4362477585)) (node (lf 114912455598217) (lf 7822257252446690033710) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773255855) (lf 738665109706276872) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 105014032031887) (lf 878304192119652376) (lf 8781478939281100046386) (lf 105014032031887)) (node (lf 105015642841255) (lf 9371873814539030609944) (lf 105015642841255) (lf 105015642841255)) (node (lf 942163) (lf 7600923349557583544374) (lf 942163) (lf 942163)) (node (lf 70926621024313) (lf 8560027918612425900046) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 57728185999399) (lf 1008916280780783688) (lf 9445777905315035807806) (lf 57728185999399)) (node (lf 1126004372998013082) (lf 8265006123018195828766) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 614427) (lf 1004393985495842824) (lf 614427) (lf 614427)) (node (lf 3162371) (lf 1153002877057728532) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79790579942186610048679940) (lf 3375425) (lf 765703200144965670) (lf 79790579942186610048679940)) (node (lf 34637770711055) (lf 116553870114832) (lf 34637770711055) (lf 34637770711055)) (node (lf 140750441922736) (lf 1144014369366392876) (lf 140750441922736) (lf 140750441922736)) (node (lf 16040911015) (lf 116010422599730) (lf 16040911015) (lf 16040911015))) (node (node (lf 116558434312338) (lf 3375481) (lf 8707800044979138199594) (lf 116558434312338)) (node (lf 133603213631667) (lf 927825091356885016) (lf 133603213631667) (lf 133603213631667)) (node (lf 1925323) (lf 8265096203806836424750) (lf 1925323) (lf 1925323)) (node (lf 7449747505) (lf 7010528434717234380808) (lf 7449747505) (lf 7449747505))) (node (node (lf 6510092305) (lf 954870333990141982) (lf 9003083062545895768114) (lf 6510092305)) (node (lf 35737953558569) (lf 756691606870229022) (lf 35737953558569) (lf 35737953558569)) (node (lf 778329) (lf 1144014369366933558) (lf 778329) (lf 778329)) (node (lf 16846315707) (lf 8707691943194918322190) (lf 16846315707) (lf 16846315707))) (node (node (lf 128104447402149) (lf 756688302966505488) (lf 128104447402149) (lf 128104447402149)) (node (lf 35738356211743) (lf 92362466754600) (lf 35738356211743) (lf 35738356211743)) (node (lf 1040479) (lf 122605076447246) (lf 1040479) (lf 1040479)) (node (lf 3244303) (lf 6789167521225479897124) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1171471) (lf 3457353) (lf 1044926379994873894) (lf 1171471)) (node (lf 105015105904807) (lf 102262634922000) (lf 105015105904807) (lf 105015105904807)) (node (lf 1630279) (lf 1008916274136809516) (lf 1630279) (lf 1630279)) (node (lf 1049465172316979368) (lf 140751649374268) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3825410071) (lf 3539327) (lf 828759092486406192) (lf 3825410071)) (node (lf 64324987412501) (lf 837753097467363352) (lf 64324987412501) (lf 64324987412501)) (node (lf 100949364644899552838074382) (lf 954865381221548084) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852679219) (lf 8560117987306438590472) (lf 7852679219) (lf 7852679219))) (node (node (lf 15302197413) (lf 107214061076526) (lf 8781713129760258621496) (lf 15302197413)) (node (lf 94300641436780481776779288) (lf 7084333437505344225310) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1827015) (lf 954865383637680186) (lf 1827015) (lf 1827015)) (node (lf 115457138711704186634616894) (lf 6567779561946705330196) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 128105521160329) (lf 86864908501008) (lf 128105521160329) (lf 128105521160329)) (node (lf 96114251527134608856891438) (lf 864783491727261736) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 876645) (lf 116009483075620) (lf 876645) (lf 876645)) (node (lf 3178789) (lf 8707655926492527198244) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597587) (lf 3359023) (lf 9445561718239270469668) (lf 1597587)) (node (lf 128655344124075) (lf 92367030124560) (lf 128655344124075) (lf 128655344124075)) (node (lf 140200551833759) (lf 954855488033030184) (lf 140200551833759) (lf 140200551833759)) (node (lf 7047258149) (lf 950360687853895722) (lf 7047258149) (lf 7047258149))) (node (node (lf 3288473615) (lf 3375457) (lf 9002803834970951778346) (lf 3288473615)) (node (lf 3288719401) (lf 1144037459110920208) (lf 3288719401) (lf 3288719401)) (node (lf 48933166948361) (lf 1144009971319865390) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 6051171642093026263048) (lf 1957999) (lf 1957999))) (node (node (lf 1302683) (lf 113262784528400) (lf 8781587024572645507120) (lf 1302683)) (node (lf 34638307581975) (lf 837753101628162072) (lf 34638307581975) (lf 34638307581975)) (node (lf 5436465169) (lf 116556286296116) (lf 5436465169) (lf 5436465169)) (node (lf 8121147447) (lf 8707908112678497615880) (lf 8121147447) (lf 8121147447))) (node (node (lf 1035923583082487942) (lf 954870335869190202) (lf 1071984262045827132) (lf 1035923583082487942)) (node (lf 94905178124558541550600218) (lf 819742001653530654) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368537) (lf 9371900862525073948744) (lf 14564368537) (lf 14564368537)) (node (lf 8658083937) (lf 9002812830075578630164) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 13355786375) (lf 3211577) (lf 8707800041680603316260) (lf 13355786375)) (node (lf 61026184060971) (lf 864786790262095888) (lf 61026184060971) (lf 61026184060971)) (node (lf 70922862567481) (lf 105557411659820) (lf 70922862567481) (lf 70922862567481)) (node (lf 1892455) (lf 116010288382000) (lf 1892455) (lf 1892455))) (node (node (lf 7748434236364146507923) (lf 3342701) (lf 1062942977796046890) (lf 7748434236364146507923)) (node (lf 12886352046) (lf 756688303771942936) (lf 12886352046) (lf 12886352046)) (node (lf 119311039013001) (lf 7379562416274619760686) (lf 119311039013001) (lf 119311039013001)) (node (lf 1144045712696787118) (lf 8560027915313891016712) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 999903581552459918) (lf 1008913529116033048) (lf 882803388063383602) (lf 999903581552459918)) (node (lf 105015642742935) (lf 1008889887468552216) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728659) (lf 7822320307239519846454) (lf 1728659) (lf 1728659)) (node (lf 113643491687329514818043960) (lf 8707610878401625505806) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 57727649128485) (lf 1008919579315667022) (lf 8560226106682844512324) (lf 57727649128485)) (node (lf 33539064504365) (lf 7822320294045380313118) (lf 33539064504365) (lf 33539064504365)) (node (lf 2056415) (lf 116007604027400) (lf 2056415) (lf 2056415)) (node (lf 3293443) (lf 9445777882225291624468) (lf 3293443) (lf 3293443)))) (node (node (node (lf 79791760605869320014209028) (lf 3547567) (lf 9445498668943998795814) (lf 79791760605869320014209028)) (node (lf 91277957943850287122169870) (lf 837769590141796368) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 614467) (lf 954865381221548076) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 1044957721445335096) (lf 1908841) (lf 1908841))) (node (node (lf 3691241495) (lf 3473785) (lf 9003056036550084984874) (lf 3691241495)) (node (lf 133053122240658) (lf 1143997876691894296) (lf 133053122240658) (lf 133053122240658)) (node (lf 1663173) (lf 9371954891426951331886) (lf 1663173) (lf 1663173)) (node (lf 8657936465) (lf 8781415865796572561416) (lf 8657936465) (lf 8657936465))) (node (node (lf 319523) (lf 92363473453096) (lf 936849882932019256) (lf 319523)) (node (lf 66524279136297) (lf 819741997224263710) (lf 66524279136297) (lf 66524279136297)) (node (lf 974919) (lf 864793391090106426) (lf 974919) (lf 974919)) (node (lf 16846332141) (lf 936826793187835918) (lf 16846332141) (lf 16846332141))) (node (node (lf 101716168335497) (lf 819738698689216528) (lf 101716168335497) (lf 101716168335497)) (node (lf 69823350956063) (lf 900812289283031080) (lf 69823350956063) (lf 69823350956063)) (node (lf 2089183) (lf 1071979316391034894) (lf 2089183) (lf 2089183)) (node (lf 3391763) (lf 7674611236765148987428) (lf 3391763) (lf 3391763)))) (node (node (node (lf 43433863667727) (lf 3440975) (lf 8707718977986822127654) (lf 43433863667727)) (node (lf 131404458746027) (lf 954868679756480528) (lf 131404458746027) (lf 131404458746027)) (node (lf 5302181895) (lf 1008919572671741996) (lf 5302181895) (lf 5302181895)) (node (lf 1925227) (lf 1071972722542493758) (lf 1925227) (lf 1925227))) (node (node (lf 3825410057) (lf 107212987154448) (lf 9002839867066505691184) (lf 3825410057)) (node (lf 31339638464533) (lf 954846689523826712) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912858267791) (lf 900825483422728244) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846348531) (lf 882780298319200264) (lf 16846348531) (lf 16846348531))) (node (node (lf 1368103) (lf 1008913530592428078) (lf 1044939574134423612) (lf 1368103)) (node (lf 101717107875993) (lf 783713204634501150) (lf 101717107875993) (lf 101717107875993)) (node (lf 1630359) (lf 1144016568390189114) (lf 1630359) (lf 1630359)) (node (lf 141304358985975) (lf 7674584206371291693076) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 8560118005452542083208) (lf 900806791724777488) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115691405471) (lf 92367030222888) (lf 106115691405471) (lf 106115691405471)) (node (lf 106994141370981130044981282) (lf 950373881590972452) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309861) (lf 6789203550022498926628) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 4630585349) (lf 3211569) (lf 1044925280483246116) (lf 4630585349)) (node (lf 33538124898341) (lf 100059182366736) (lf 33538124898341) (lf 33538124898341)) (node (lf 9371810785588751548574) (lf 95661001654316) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7852564517) (lf 1004407181917274154) (lf 7852564517) (lf 7852564517))) (node (node (lf 5435957257) (lf 3490145) (lf 828755793951522858) (lf 5435957257)) (node (lf 26941055115281) (lf 6420178589958019465240) (lf 26941055115281) (lf 26941055115281)) (node (lf 99135164195684672269221896) (lf 7600878309163263246382) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8523735119) (lf 8559928836122088685576) (lf 8523735119) (lf 8523735119))) (node (node (lf 12550660251) (lf 8053612560) (lf 9445777897618454413360) (lf 12550660251)) (node (lf 93696104730989123407757334) (lf 864774699392434200) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510223377) (lf 139646433427508) (lf 6510223377) (lf 6510223377)) (node (lf 16577880247) (lf 666610814203101198) (lf 16577880247) (lf 16577880247))) (node (node (lf 26940786663461) (lf 900827140743299136) (lf 1099008059235991612) (lf 26940786663461)) (node (lf 138001528610995) (lf 7600896314765679738910) (lf 138001528610995) (lf 138001528610995)) (node (lf 1008925627771322520) (lf 954876378753957966) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 8658034753) (lf 9002839851673342902292) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11208417415) (lf 3178813) (lf 8781695104366632828964) (lf 11208417415)) (node (lf 34637904994319) (lf 1008901980485435408) (lf 34637904994319) (lf 34637904994319)) (node (lf 96718788228421268288241712) (lf 8053489708) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7986798631) (lf 950373882396278832) (lf 7986798631) (lf 7986798631))) (node (node (lf 10182836929063844724740) (lf 3457393) (lf 7231979454286396899370) (lf 10182836929063844724740)) (node (lf 32439284441139) (lf 8264898033328603856920) (lf 32439284441139) (lf 32439284441139)) (node (lf 7969930299079227113608) (lf 9371810776238875213870) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8657952877) (lf 6494001586253917896712) (lf 8657952877) (lf 8657952877))) (node (node (lf 4362330137) (lf 878297595452440606) (lf 1071954575231516722) (lf 4362330137)) (node (lf 9076626847213796245654) (lf 6420223629252828135454) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632852) (lf 7822347328837284118582) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523833403) (lf 8560054940210190172174) (lf 8523833403) (lf 8523833403))) (node (node (lf 31339370061833) (lf 1144027568137027662) (lf 8781695128555888640080) (lf 31339370061833)) (node (lf 1423171021246464044) (lf 927828392710619166) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1728667) (lf 1062924286098563080) (lf 1728667) (lf 1728667)) (node (lf 3514795) (lf 6789149506826970382372) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110512261243017) (lf 3293509) (lf 801731997163995174) (lf 110512261243017)) (node (lf 97318524510351) (lf 1008906378532012048) (lf 97318524510351) (lf 97318524510351)) (node (lf 1613893) (lf 900825483422728236) (lf 1613893) (lf 1613893)) (node (lf 8121032745) (lf 122609505796156) (lf 8121032745) (lf 8121032745))) (node (node (lf 12282175639) (lf 3219847) (lf 9445795908718429044778) (lf 12282175639)) (node (lf 31339638579237) (lf 7084333434206809341976) (lf 31339638579237) (lf 31339638579237)) (node (lf 1941701) (lf 900819985864507444) (lf 1941701) (lf 1941701)) (node (lf 8657903665) (lf 7674638242969750470664) (lf 8657903665) (lf 8657903665))) (node (node (lf 29140078370853) (lf 13086654508) (lf 1098979471933276216) (lf 29140078370853)) (node (lf 66524279119913) (lf 927828389891768350) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777875) (lf 8265042167208377647162) (lf 1777875) (lf 1777875)) (node (lf 17181917420) (lf 1098956382189092878) (lf 17181917420) (lf 17181917420))) (node (node (lf 97318121808009) (lf 927825091356721168) (lf 97318121808009) (lf 97318121808009)) (node (lf 34638576082975) (lf 1144006672784916520) (lf 34638576082975) (lf 34638576082975)) (node (lf 8657838161) (lf 950350791846445092) (lf 8657838161) (lf 8657838161)) (node (lf 3424537) (lf 9002776810074652622884) (lf 3424537) (lf 3424537)))) (node (node (node (lf 81605370723245044590043142) (lf 3375445) (lf 8707908129171172032550) (lf 81605370723245044590043142)) (node (lf 131403384938639) (lf 927851479636181008) (lf 131403384938639) (lf 131403384938639)) (node (lf 13490512007) (lf 1144030862041055276) (lf 13490512007) (lf 13490512007)) (node (lf 16040960235) (lf 1099000917779185732) (lf 16040960235) (lf 16040960235))) (node (node (lf 101715094446217) (lf 107214061027344) (lf 1044931877553012784) (lf 101715094446217)) (node (lf 64325524299813) (lf 6863008534118911098904) (lf 64325524299813) (lf 64325524299813)) (node (lf 131405532684431) (lf 105561169854516) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007157) (lf 1071931485487333384) (lf 2007157) (lf 2007157))) (node (node (lf 88859811084653856798556166) (lf 107215269134388) (lf 936856480001851452) (lf 88859811084653856798556166)) (node (lf 101717040758936) (lf 864777994169122846) (lf 101717040758936) (lf 101717040758936)) (node (lf 6510288981) (lf 900825486644019264) (lf 6510288981) (lf 6510288981)) (node (lf 141304358887615) (lf 9445471637450629873684) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 32438747504683) (lf 86869471903760) (lf 32438747504683) (lf 32438747504683)) (node (lf 140200686117047) (lf 819747499211669544) (lf 140200686117047) (lf 140200686117047)) (node (lf 1876163) (lf 1062972118612672548) (lf 1876163) (lf 1876163)) (node (lf 3227943) (lf 7674647265562168016932) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90119) (lf 3457321) (lf 828752495416639524) (lf 90119)) (node (lf 90068884478223274941366282) (lf 819747494782369808) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 105015911309471) (lf 864783495485456424) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925315) (lf 1004403883113906214) (lf 1925315) (lf 1925315))) (node (node (lf 95668115988614) (lf 3424599) (lf 792726996932493354) (lf 95668115988614)) (node (lf 8781505959783715618958) (lf 954876376337989648) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1646665) (lf 837765192095268910) (lf 1646665) (lf 1646665)) (node (lf 16846250155) (lf 1098994321514725456) (lf 16846250155) (lf 16846250155))) (node (node (lf 972861642219094152) (lf 102259078152208) (lf 8560145030894435418160) (lf 972861642219094152)) (node (lf 93091568025198314593222676) (lf 819738703118647320) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8781650092016033906830) (lf 109959216431156) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724918087124272316468) (lf 7674728314962298044424) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 127005338443943) (lf 139651063988276) (lf 1153029265336860732) (lf 127005338443943)) (node (lf 34638710399019) (lf 86869472083998) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120967257) (lf 8265096213702441074752) (lf 8120967257) (lf 8120967257)) (node (lf 9445881521099197104318) (lf 6567833605142233874452) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1006706695) (lf 3277107) (lf 8560145024297365651492) (lf 1006706695)) (node (lf 59927477755949) (lf 116553870049296) (lf 59927477755949) (lf 59927477755949)) (node (lf 35738356260913) (lf 927837185984806956) (lf 35738356260913) (lf 35738356260913)) (node (lf 15638241445) (lf 1071972721200316458) (lf 15638241445) (lf 15638241445))) (node (node (lf 3422724115) (lf 3228003) (lf 8707691958588081111082) (lf 3422724115)) (node (lf 35737416572945) (lf 7379409281792660979736) (lf 35737416572945) (lf 35737416572945)) (node (lf 128107132035271) (lf 7084387489496965791790) (lf 128107132035271) (lf 128107132035271)) (node (lf 140203773485231) (lf 6272631650169745866760) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 4228112407) (lf 107212584615960) (lf 9445831940813982957616) (lf 4228112407)) (node (lf 105015777091751) (lf 900803496411463704) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159329751240) (lf 837769594302578742) (lf 123159329751240) (lf 123159329751240)) (node (lf 70926621122665) (lf 738668408241160206) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 26940786663433) (lf 107215269593152) (lf 8707746012778725933118) (lf 26940786663433)) (node (lf 855786745484361882) (lf 7379562407478526738462) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 680011) (lf 1144030862041350228) (lf 680011) (lf 680011)) (node (lf 141304358772929) (lf 1044916484390223892) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 40133852274697) (lf 3244351) (lf 9003083054849314373668) (lf 40133852274697)) (node (lf 34637770743823) (lf 105557411659792) (lf 34637770743823) (lf 34637770743823)) (node (lf 106115624272048) (lf 954863182198259756) (lf 106115624272048) (lf 106115624272048)) (node (lf 15638257831) (lf 1071972721602969648) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108257235091) (lf 3277173) (lf 8560172049193664806954) (lf 117108257235091)) (node (lf 92487031301390908245950482) (lf 837753097467297816) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1663051) (lf 9371846805035894243374) (lf 1663051) (lf 1663051)) (node (lf 7449944113) (lf 6494019600652427411464) (lf 7449944113) (lf 7449944113))) (node (node (lf 4362280977) (lf 878307491057238046) (lf 8560226096787239862322) (lf 4362280977)) (node (lf 31339772813353) (lf 7600815249972386922526) (lf 31339772813353) (lf 31339772813353)) (node (lf 972894631594852500) (lf 9371900852629469298742) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17114816755) (lf 8781451897892126474254) (lf 17114816755) (lf 17114816755))) (node (node (lf 97318121824421) (lf 1144037463741677664) (lf 8781713156148537688168) (lf 97318121824421)) (node (lf 35738356244511) (lf 9371954882630858309662) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321749) (lf 950356287928270862) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 8781397866791225835556) (lf 3326217) (lf 3326217)))) (node (node (node (lf 109962438312073) (lf 3375433) (lf 855775192826740774) (lf 109962438312073)) (node (lf 105015240155279) (lf 927843783054671888) (lf 105015240155279) (lf 105015240155279)) (node (lf 11953940565910645915652) (lf 1144019866924613676) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 128108474212521) (lf 130856044576828) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12282159239) (lf 3441023) (lf 7674647272159237783600) (lf 12282159239)) (node (lf 64325524299827) (lf 783709906099617816) (lf 64325524299827) (lf 64325524299827)) (node (lf 100948774286038799349235726) (lf 864793387331960884) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13577380159482652917808) (lf 8560090965708674318344) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 88255274414891845003001860) (lf 116561319460908) (lf 8707800052675719594040) (lf 88255274414891845003001860)) (node (lf 94298575369917379513745432) (lf 783713200071098398) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1728711) (lf 927843785873408058) (lf 1728711) (lf 1728711)) (node (lf 69827243663423) (lf 8781695092272004923406) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 101716705222793) (lf 756691601501437968) (lf 101716705222793) (lf 101716705222793)) (node (lf 69823216672799) (lf 783718702192640040) (lf 69823216672799) (lf 69823216672799)) (node (lf 140752589668560) (lf 1004399484933111844) (lf 140752589668560) (lf 140752589668560)) (node (lf 3473695) (lf 7010555471708161441828) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260715) (lf 8707691955289546227748) (lf 77978150488493595035746308)) (node (lf 128655344124075) (lf 927833887449874448) (lf 128655344124075) (lf 128655344124075)) (node (lf 140200551866527) (lf 8265069178910537269288) (lf 140200551866527) (lf 140200551866527)) (node (lf 7315726437) (lf 950356289807319082) (lf 7315726437) (lf 7315726437))) (node (node (lf 1140973577) (lf 3391835) (lf 8560081977201117233194) (lf 1140973577)) (node (lf 3288719405) (lf 116556286296080) (lf 3288719405) (lf 3288719405)) (node (lf 57729796874309) (lf 954858784151732270) (lf 57729796874309) (lf 57729796874309)) (node (lf 1639370194860933164) (lf 1099008066416705644) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 972878684850651272) (lf 109955995164688) (lf 8707746005082144538672) (lf 972878684850651272)) (node (lf 34638441930791) (lf 7600896311467144855576) (lf 34638441930791) (lf 34638441930791)) (node (lf 44535523123217) (lf 113257751363636) (lf 44535523123217) (lf 44535523123217)) (node (lf 134706416615636) (lf 8781587002582412951560) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 127005875364007) (lf 878307492936286266) (lf 1098992666072973372) (lf 127005875364007)) (node (lf 94902964506261946789871642) (lf 7379517371482252951582) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8120901657) (lf 8265069196502723313736) (lf 8120901657) (lf 8120901657)) (node (lf 8658083961) (lf 801722101559345172) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 9597689991) (lf 3424567) (lf 7674728330355460833316) (lf 9597689991)) (node (lf 26941189349415) (lf 95661001654288) (lf 26941189349415) (lf 26941189349415)) (node (lf 4362592305) (lf 1144009971319816236) (lf 4362592305) (lf 4362592305)) (node (lf 16443547813) (lf 1153044111562899498) (lf 16443547813) (lf 16443547813))) (node (node (lf 12013707411) (lf 3309929) (lf 882798990016872490) (lf 12013707411)) (node (lf 91880723694654925561987088) (lf 9371657641756916432920) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 128107668906181) (lf 8264979110216524578862) (lf 128107668906181) (lf 128107668906181)) (node (lf 1144045712696983758) (lf 7010501413119470108680) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 105014031999119) (lf 878307490654584856) (lf 9002839868166017318962) (lf 105014031999119)) (node (lf 135802505322675) (lf 8265096191712208519192) (lf 135802505322675) (lf 135802505322675)) (node (lf 1745107) (lf 8265006136212335362102) (lf 1745107) (lf 1745107)) (node (lf 113643749955258445950943320) (lf 8707601871202370748430) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 57727112241161) (lf 109964249989192) (lf 8781713133058793504830) (lf 57727112241161)) (node (lf 1126002723126591642) (lf 864777997927317534) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007643) (lf 950352988990685192) (lf 1007643) (lf 1007643)) (node (lf 3195139) (lf 8707718968091217477652) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79791760605864921497911300) (lf 3440961) (lf 7231889380094826070054) (lf 79791760605864921497911300)) (node (lf 61027123585063) (lf 123151745187856) (lf 61027123585063) (lf 61027123585063)) (node (lf 140750441873584) (lf 864793387331960876) (lf 140750441873584) (lf 140750441873584)) (node (lf 16577781927) (lf 1044951123972915250) (lf 16577781927) (lf 16577781927))) (node (node (lf 1237015) (lf 3408249) (lf 9445669807928862441514) (lf 1237015)) (node (lf 133603213598867) (lf 954846689523761176) (lf 133603213598867) (lf 133603213598867)) (node (lf 15906513099) (lf 954858786567913518) (lf 15906513099) (lf 15906513099)) (node (lf 8657936489) (lf 7674611221371986198536) (lf 8657936489) (lf 8657936489))) (node (node (lf 1297089473536049176) (lf 1008913529518686238) (lf 9445831941913494585394) (lf 1297089473536049176)) (node (lf 35737953558553) (lf 9371702681051725103134) (lf 35737953558553) (lf 35737953558553)) (node (lf 729159) (lf 7379562422871689527354) (lf 729159) (lf 729159)) (node (lf 16846250171) (lf 8781478919489890746382) (lf 16846250171) (lf 16846250171))) (node (node (lf 101716705222823) (lf 83565836697616) (lf 101716705222823) (lf 101716705222823)) (node (lf 69823350956087) (lf 819747494782402600) (lf 69823350956087) (lf 69823350956087)) (node (lf 778271) (lf 950363984509779982) (lf 778271) (lf 778271)) (node (lf 3293455) (lf 765702100633337892) (lf 3293455) (lf 3293455)))) (node (node (node (lf 25840603766799) (lf 3490121) (lf 1062940778772791334) (lf 25840603766799)) (node (lf 96218744414351) (lf 1144016568389681168) (lf 96218744414351) (lf 96218744414351)) (node (lf 5302198343) (lf 109959216431148) (lf 5302198343) (lf 5302198343)) (node (lf 1049465172316979368) (lf 140746079068220) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1677893641) (lf 83567380201488) (lf 7010591507102250238000) (lf 1677893641)) (node (lf 33538930286629) (lf 864774695634239512) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912858300615) (lf 1008908577555300404) (lf 114912858300615) (lf 114912858300615)) (node (lf 111830139851395719213236274) (lf 8707691939896383438856) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 15302197413) (lf 864786790463569966) (lf 9003074058645175894072) (lf 15302197413)) (node (lf 94300641436780481642561560) (lf 7379481342685233922078) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 2023647) (lf 9371900854828492554298) (lf 2023647) (lf 2023647)) (node (lf 115457138711704186097745982) (lf 6789140490831622602772) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 6789194545579406164104) (lf 819741997224149008) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 96114251527134608588390430) (lf 900812289283096616) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 942181) (lf 122606552842276) (lf 942181) (lf 942181)) (node (lf 3195173) (lf 8781442902787499622436) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 13020315782) (lf 3457327) (lf 855774093315112996) (lf 13020315782)) (node (lf 26941055131685) (lf 1144006672784883728) (lf 26941055131685) (lf 26941055131685)) (node (lf 140200551768223) (lf 1008898683561574440) (lf 140200551768223) (lf 140200551768223)) (node (lf 7315693637) (lf 116009885728810) (lf 7315693637) (lf 7315693637))) (node (node (lf 5435957263) (lf 3408225) (lf 9445525692740786323498) (lf 5435957263)) (node (lf 35737416622097) (lf 139646433427472) (lf 35737416622097) (lf 35737416622097)) (node (lf 57729259970569) (lf 6863008546213539004462) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523735147) (lf 6272532570977943535624) (lf 8523735147) (lf 8523735147))) (node (node (lf 1269907) (lf 116561319460880) (lf 9445669811227397324848) (lf 1269907)) (node (lf 93694038668630720082395158) (lf 9371783742546483036184) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510223433) (lf 1144030862041055284) (lf 6510223433) (lf 6510223433)) (node (lf 8523800691) (lf 9445777875628221857800) (lf 8523800691) (lf 8523800691))) (node (node (lf 1035927981128999046) (lf 1008913531397734458) (lf 1099005860212703292) (lf 1035927981128999046)) (node (lf 94905178124557991190806554) (lf 9371765731446508404766) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101272265) (lf 1008916275747618888) (lf 15101272265) (lf 15101272265)) (node (lf 8658083905) (lf 9445534687845413175316) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 10134610055) (lf 3277113) (lf 9002947946860493013028) (lf 10134610055)) (node (lf 34637904994343) (lf 900815587817930768) (lf 34637904994343) (lf 34637904994343)) (node (lf 4362575921) (lf 109955995041836) (lf 4362575921) (lf 4362575921)) (node (lf 7449944167) (lf 122607358148656) (lf 7449944167) (lf 7449944167))) (node (node (lf 1220629) (lf 3285391) (lf 1071950177185005610) (lf 1220629)) (node (lf 105564995961000) (lf 7084306412609045069848) (lf 105564995961000) (lf 105564995961000)) (node (lf 128107132035209) (lf 7600923345159537033262) (lf 128107132035209) (lf 128107132035209)) (node (lf 1144045712428351662) (lf 8707601867903835865096) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 999903581552427150) (lf 107212585238552) (lf 936846584397135922) (lf 999903581552427150)) (node (lf 7010591510958326464662) (lf 9371954879332323426328) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 8265042165009354391606) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445145505848) (lf 8781397854696597929998) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 31338833158153) (lf 113257751363619) (lf 8707800059272789360708) (lf 31338833158153)) (node (lf 35738221977645) (lf 8265042151815214858270) (lf 35738221977645) (lf 35738221977645)) (node (lf 1826971) (lf 950373879711924232) (lf 1826971) (lf 1826971)) (node (lf 3318163) (lf 8781713109969049321492) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92919001325703) (lf 3178821) (lf 6789194543922755797030) (lf 92919001325703)) (node (lf 91277957943850287122137102) (lf 864791188308672528) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1614019) (lf 1008908577555300396) (lf 1614019) (lf 1614019)) (node (lf 8121032807) (lf 1071979319209607224) (lf 8121032807) (lf 8121032807))) (node (node (lf 10268893331) (lf 3506553) (lf 9445777894319919530026) (lf 10268893331)) (node (lf 133053390676114) (lf 783709901536215064) (lf 133053390676114) (lf 133053390676114)) (node (lf 1941707) (lf 1144009971320422446) (lf 1941707) (lf 1941707)) (node (lf 8657936433) (lf 9002776794681489833992) (lf 8657936433) (lf 8657936433))) (node (node (lf 352291) (lf 927848736896958504) (lf 1044936275599523896) (lf 352291)) (node (lf 66524279136281) (lf 837756396002181150) (lf 66524279136281) (lf 66524279136281)) (node (lf 581655) (lf 9371810782835944980538) (lf 581655) (lf 581655)) (node (lf 17248985325) (lf 1044913185855340558) (lf 17248985325) (lf 17248985325))) (node (node (lf 128105521160359) (lf 837753097467133968) (lf 128105521160359) (lf 128105521160359)) (node (lf 34638576148527) (lf 954855485616783400) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826975) (lf 1153044109683851278) (lf 1826975) (lf 1826975)) (node (lf 3277077) (lf 8560054952304818077732) (lf 3277077) (lf 3277077)))) (node (node (node (lf 81604190059559036492267526) (lf 3457359) (lf 8707745999584586399782) (lf 81604190059559036492267526)) (node (lf 131403384971407) (lf 1008911876090232848) (lf 131403384971407) (lf 131403384971407)) (node (lf 98531217785703672605851654) (lf 113257751363628) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742795) (lf 1071979319612260414) (lf 7315742795) (lf 7315742795))) (node (node (lf 84628054252196339615170568) (lf 107213658325008) (lf 855780690384879664) (lf 84628054252196339615170568)) (node (lf 64325255864357) (lf 1008889885857579032) (lf 64325255864357) (lf 64325255864357)) (node (lf 131405666967695) (lf 927847081589604404) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577880243) (lf 936823494652952584) (lf 16577880243) (lf 16577880243))) (node (node (lf 30239724216359) (lf 1144021519413788718) (lf 1062953972912341052) (lf 30239724216359)) (node (lf 106115288604825) (lf 9371729702649489375262) (lf 106115288604825) (lf 106115288604825)) (node (lf 2023575) (lf 7600959383852160712768) (lf 2023575) (lf 2023575)) (node (lf 141304358985967) (lf 8707601874500905631764) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 8560118009301034123400) (lf 927828389891653648) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 140200686117051) (lf 1144006672784982056) (lf 140200686117051) (lf 140200686117051)) (node (lf 1892581) (lf 1004417077119418404) (lf 1892581) (lf 1892581)) (node (lf 3326245) (lf 801730897652367396) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 2483200005) (lf 3244337) (lf 1062939679261163556) (lf 2483200005)) (node (lf 59926403964965) (lf 102258474057744) (lf 59926403964965) (lf 59926403964965)) (node (lf 9371810785588751483038) (lf 819750793317302316) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6778560549) (lf 950367284923760682) (lf 6778560549) (lf 6778560549))) (node (node (lf 44533509398537) (lf 3514795) (lf 7010591503803715354666) (lf 44533509398537)) (node (lf 3288703017) (lf 711652307498156056) (lf 3288703017) (lf 3288703017)) (node (lf 99135754527527676485877768) (lf 7822239238048180518958) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8523735087) (lf 8707502788712033533960) (lf 8523735087) (lf 8523735087))) (node (node (lf 12550627475) (lf 13087211536) (lf 8781713125362212110384) (lf 12550627475)) (node (lf 105015777091763) (lf 9371810764144247308312) (lf 105015777091763) (lf 105015777091763)) (node (lf 14027448521) (lf 7084387493895012302902) (lf 14027448521) (lf 14027448521)) (node (lf 17114783975) (lf 8707529813608332689422) (lf 17114783975) (lf 17114783975))) (node (node (lf 31338833174565) (lf 927847081589628992) (lf 1153051255569743932) (lf 31338833174565)) (node (lf 105015911211163) (lf 7822257243650597011486) (lf 105015911211163) (lf 105015911211163)) (node (lf 778333) (lf 9371900865823608832078) (lf 778333) (lf 778333)) (node (lf 70926620958785) (lf 9445561709443177447444) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13356032135) (lf 3244349) (lf 9445777891021384646692) (lf 13356032135)) (node (lf 61026184060943) (lf 95665565057040) (lf 61026184060943) (lf 61026184060943)) (node (lf 106115691389105) (lf 139646432870444) (lf 106115691389105) (lf 106115691389105)) (node (lf 6912794663) (lf 1004417077924724784) (lf 6912794663) (lf 6912794663))) (node (node (lf 83418980840614172431630340) (lf 3482023) (lf 7674701312056231444522) (lf 83418980840614172431630340)) (node (lf 32439284424723) (lf 756688308335345688) (lf 32439284424723) (lf 32439284424723)) (node (lf 8560226109437932765320) (lf 7600959373956556062766) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976913) (lf 747672308961034248) (lf 7449976913) (lf 7449976913))) (node (node (lf 6509813785) (lf 107212987334686) (lf 1098976173398392882) (lf 6509813785)) (node (lf 9076653869361651826838) (lf 756691602306826270) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974708232082422267924) (lf 927841586850152502) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2089211) (lf 8707628892800135020558) (lf 2089211) (lf 2089211))) (node (node (lf 57728186064937) (lf 1008922877850550356) (lf 9003056057440805912656) (lf 57728186064937)) (node (lf 1423172670715232300) (lf 9371873817837565493278) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 2056395) (lf 1062965519663857672) (lf 2056395) (lf 2056395)) (node (lf 3547567) (lf 747687702123823140) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92369178402950) (lf 3342661) (lf 9445534697741017825318) (lf 92369178402950)) (node (lf 131403519221931) (lf 100063611633680) (lf 131403519221931) (lf 131403519221931)) (node (lf 55531042054213) (lf 927847081589604396) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047028777) (lf 127557509644348) (lf 7047028777) (lf 7047028777))) (node (node (lf 10671546515) (lf 3416479) (lf 9445804915917683802154) (lf 10671546515)) (node (lf 31339638579221) (lf 7379481339386699038744) (lf 31339638579221) (lf 31339638579221)) (node (lf 129756332376260) (lf 927841584031383604) (lf 129756332376260) (lf 129756332376260)) (node (lf 7047094321) (lf 8560081958509419560968) (lf 7047094321) (lf 7047094321))) (node (node (lf 55528894308389) (lf 107214866432044) (lf 1153022668267028536) (lf 55528894308389)) (node (lf 66524279119897) (lf 954849988058644510) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827033) (lf 900822188109135930) (lf 1827033) (lf 1827033)) (node (lf 16779215084) (lf 1152999578522845198) (lf 16779215084) (lf 16779215084))) (node (node (lf 128104984289445) (lf 954846689523597328) (lf 128104984289445) (lf 128104984289445)) (node (lf 69823216705583) (lf 783718697629237288) (lf 69823216705583) (lf 69823216705583)) (node (lf 106390194929471084095537232) (lf 1004393987374891044) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3490073) (lf 9445498667844487168036) (lf 3490073) (lf 3490073)))) (node (node (node (lf 96217938911367) (lf 3391829) (lf 9445777892120896274470) (lf 96217938911367)) (node (lf 131404458745999) (lf 954873077803057168) (lf 131404458745999) (lf 131404458745999)) (node (lf 15503843527) (lf 123153356161068) (lf 15503843527) (lf 15503843527)) (node (lf 15906726059) (lf 1153029265336983620) (lf 15906726059) (lf 15906726059))) (node (node (lf 119307280490633) (lf 4496719888) (lf 1062946276330930224) (lf 119307280490633)) (node (lf 64325524299797) (lf 7084369463003828371480) (lf 64325524299797) (lf 64325524299797)) (node (lf 8781650092566125297862) (lf 1144019866924613684) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66528306159701) (lf 1098953083654209544) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 88859811120682653817520134) (lf 113262784528436) (lf 1044942872669356092) (lf 88859811120682653817520134)) (node (lf 864792845495894168) (lf 900806791724957726) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 5973385289) (lf 9371846814931498893376) (lf 5973385289) (lf 5973385289)) (node (lf 140204578824383) (lf 8707610881700160389140) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 58827831877675) (lf 1144001175226662928) (lf 58827831877675) (lf 58827831877675)) (node (lf 106115691307167) (lf 8264979106917989695528) (lf 106115691307167) (lf 106115691307167)) (node (lf 1925351) (lf 1153037514090479652) (lf 1925351) (lf 1925351)) (node (lf 3260711) (lf 8560090981101837107236) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p36640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x134c78886f3259e3c3430c816302ca48b40118f070c5a150c38752cf8de64b3c61e8eb302a636dc6dc862925a605840b2922d0c3e18548e78f071e160c9422b8543094611aa969cc3d1d66008c94544d382a6187417e816281633b0476e80b1108620243fc8c3d1d66054c18492d3063e05e431a85f10c763c0c003802b1e1e3a6c06082071d9e1a1413b821507063bdc21383ed0ec61ac2060cc3d25b23aca058cec11dba30f475980b105a20b543798f1125b230f4759861d0706054c0608ecf07323c0c77b842705fa4af40b140c190121fe410282030be2001c0be40b190123b7461e8eb302a6029405980af1d46007c05892d705a6181437c86f31e22187418081670fe21fcc46588b711661f5c96d8c3d1d661874060868f1e19030661e8eb30602007c6db8db9018214e42698f06a5b730f4759821704263b3a96bcc3d1d664b5c96cc2231ded4b5e1c18c3d1d663a8c00f8153040a3b3c1cc8f031dee48b421392bd02c102c661e8eb3015e3a8c00f88090ff23b0476e81530bda17c40bd817d000e00ac74d80b1070619d476783991e063bdc9168223084e059c95ec7f117d7232c59fc83f077119d60a98217040502c633a8c3d1d6602bc75180b101663b746dc82d30bf6180437b86f31e220c0495e81f317be2fac1098ecf0cf63c3c13f8f0307b204cc59f52d5842a3b3a95ecc3d1d660c0433a8db71b724af410a8ecf0cf63c3c35984fd0af219a425185931e0e14e464752bd987a3acc0a9867504263b3c33d82171e1e080c13f92bd1e054b4e61e8eb302a60c241908ec1033a05ea968c01105a14b3e19180b105a94b3625185790c8a19ba965c5930af14b260cd866aa58f00fc0cb52c5987a3acc77b922d05c60bf47728f1106424b0e37991cea5831bcc169411f823e005a95fc64d007247b295ec3871ded4aee0ab87f9101205f495cc007040d4ade95381f6a56b3c3c13f8e9aa53f4a7c78552b391c62332958c80d0f6648d2957c745075d4ab633d8f0ea557181435847ad8f5a003a954c26f007208442ff8198a54f189c0b952a584e24a7a951c64125014a56116929300563c0c94a817c8f5f1ebc00752a18de63c4294fc6c71e1d4a76342827704214a6e465883ea53304bc043529782aa08b40bd817d062200ac78182731d354a5631d82751e1d4a4e1168155061e05ec0bc863b00563c3c13b8e9aa5231a1c2e2528f812a3a6a946c53925171374783528988a2186c29c846689a7134c2e2528791b620823f0c38707711efe3df87e091931c2406087b78f6e2322942c27b1e054a0e323866aa5031df4358527f8c8219b293ec8b7118d49ee01c8194a4f3237440e52779dee0bc41798ea31e2222d6057924c8f731ee445a527591b61fe2939c62b02d949c63178170a477190433547b38f661ff2455c5f50f7222aa3f5c8b70fd530f661e8edd02e6189c315923b1e1549be33c8204a4db1be43af481b8ff2236c40d526b88b61712934c0e7067d499e46e880aa4cb071c12c816f0bf20842931c259041d48fe120923f1d9d498608c83aaa47f08b4127923ea4bf077c92d525d8efa1eaa3ecc67f04251ede3db87d8a4b7189c0b6525991b6202261ecc3d1e1a495e3158172a4ab1fec46e8822987b492477581730c4e18bc7858f1124aa3b3c61e82f31ded30f6788872b1dee088461e525582e6189c78591d30422097c929c6bb1e1d49462b2833ea49f166c261485b9196216a926c6f305ad492e12d820ca493076c0b546318c6205ba1cfc39f0b89491e46587f0a48b1a2410952438c5e05ca920c0af05ad48fe787923d8d0a084291dc6d31e1948e616985fb02e548de2c885e2a46b055c015824302f91f8e47187e2a467189433452318de61c3a917c31f06f548b67598ef705f63a8a915c11702320b5a914c0290c7205f2913c09d13b629c409e89f4a44b2f6c32f8c6e9773278c4e9870313bd21b66be8b2706b2341a3dec8d111a6213a339c673168a19745dc47bb91aa235c3dd87bd10da1f7c24f855701ed488e46a9221917e21b290fcec11dba08bc76746738cbe196c5a646718ce617dc338521d8ba214bc2c88578a43706a40ce8eb4a433174429084cb0a01485e08a8130a3fb174c8fe521582aa054c0ab8fb8894712bc2518578a4270e6416c86050429484634382108e9b482c35746f58af2171437a860b0e921c92262c74f0e9a182a25fc4c50ac212fa907c63102e548363bd87aaa4171a0c34085c48217166c0855209822e005a903c59b0219481644b887f91be21fa901c7bd10f148066ae840b198547fe2e984790996147c28051fd88f214128fdc74b0f0d47e63a2875ea3ef132c26f51f58baa1c843a5878b04ee0eb235bc68504291ad635b85ff0d6947ce3f4889f11d547c6391860a87530834108810f82321a1c34485c4820b043c2b28104874f0ea42e183a6a3df037c08d8138a3db09f40cc51eb8c4619a28f4c6910d26182a8f3c11d0265479615e831aa3c7034c05d80f6a3c3163c1ab8732a3bf1b1435f91928b3f167c8ee8bc502822a4a8eec145029a27f22cfcbaf1b12050c53c454d8a5215342cf853ca3b7045409951d9a3b64764698834919f9476e58e8b07068a2be28ecc359069e338a8ebcea301e23baa8eacf0f1e1a1b0476e51d38bf205ca8e8c15704920e1c10251cf815e0b528e6c15302c9) (ReplayFast.packedGroup 6 0x1504387530985de3bda982c087006e15e2981d2c31e21210645b8840a5fb02bc16852f58c821ac2966c0690486081a95dc0b11dd610cc61e8eb305de0ee2946c2450c764aea916c03f032923260a9819f049e05ea1decc3d1d66096412d8ec11e06067c94940b1a45a36e4946831f11920c8c05883bd23ce1114789837308463bdc1908ec11e060c241c1923f259a3b3c97a93071016237442283eb07da04a43b28e9b04d63c3a97acac116a204fc2f38c2aa59b4a341908ec1063e3c0c91f922d1b72232419180b1077a479c2228f13064a0e943c292f502523a6c12e92eb185e1a1496652f596a22d9412f92cd8eca3c3a916cef7119230f47598db71b7208a410e8f0d26063b3a8f6c6290eb50ef677b928d06423b0418f8f0311920b341928323061202c461e8eb31b6e36e497a92cd1d9e0e8c1d283bd04524b5478643bd987a48b477b8383077a30f47598ea3003e48b40a98db71b7247b2966cc3d1d663a8c00f922d1dee054c6db8db9043a4a7c46d87ed23db05a4966861d1e1647b478852f5a5ea4a2c97a8ef7251a0c84760831f1e0623241668309187a3acc0a9845d0c3e008c9828ecf043a4bf43f688db253f1fe4404929ea5fb3bdc61e8eb302a605a40b292cd05fa066c7858f110c424bf2983cc3d1d6608740a991d104063c3c034826b1d354c1697a88c91b6e36e4981c3a326030e9496a52f5a5ea3c3297fc5f103014bf6387866b0ce2150432284bca5eb4a34464831f06464bd477b52fb82321d141d652f5987a3acc1148f031b72479c2148a2116b204ec0a18ac918c604042f152e782520faa8f6c62323d94a3661e8eb325ea3c3494692a184523bda946d2f525ce4bdc61e8eb3251a007c751926d239d4a36973928d25423bda946cc3d1d664b9c97b8f110c3a23241c1815302d21fc4465883f251a3b3c1cc8ef71e0610a41dd528d8fda236c40492f51e1a30f475988c9070602c40a9926f045a4a34781843f05694be692c87eca5eb232497a811925e14bde37982d4a51b091c120928d1d3600e476052f5a5ce4bce37c82d4a5e336dc6dc92d4a5db224c42e52eb84ba0842950cc3d1d660bf495082d4a5c749d43f652cd987a3acc30a815302d2059496292cca5ab135c2e243bd8fe2232c41f83bca59b068c760528d845a090476081cf032147b60f492cc91934b840588c3d1d664b542118ef723da3c2c0f488c906460c949718f1105fa4a32971c6f3249a48ac972528d987a3acc0a98db71b7218741df883f11961fc40b480230ce2128c78348c9987a3acc16982d10dd61bcc05280b3015e3c44751922d0c3a007c94688c8a3db02c496a84451e264b8461e92e305a60b4437980af1e223a8c916872723d94b8e61e8eb30c2a02c496a8ef7087e3c0c970830906423b0431c81a325d61fb446d92e2a5d730f4759815302c64bac0b252e3987a3acc0a987f9101205ec94f822d25e14b569708c3d1d66054c9718309063e0c847818ec125aa4bac9768f0b0c2a18e40d181650fda236c3fc817b045a0904978c24f1d9e4bbe35b8f0ea5db4b8c1928323016236dc6dc81e925da3c44379924d0c4602bc966c70f070216549668546a5db4b5461e8eb305fa3bda975cc3d1d66007c75180af249a3bdc17e8f10a5ab4b8c1908ec1063e3c0c18492e1016230f475981531b6e36e497382d7249a1be4788861d25aa05a4011801f1e0e3a8c09092e989aa171296ac605187a3acc0a987ed11b61fe49748f0b0c72068c0bd822d04824b52974c6010bf607a433552e781664b960578122a5c74b8461e8eb302a60b4c16886f3014a02bc7888ea30c3a007c18081690fe622dc3eb80bd01d20dea970cc3d1d664b4476792df843a3bda968cef7187a3acc11492d0a5af08741148ecf25a31f6478652cf8056060294fc241070e081410185f1000e0602946cdb71b724a449468ecea523084c9229290a51b30f475981530c3a007c0b487f1119622cc61e8eb30c3a4a3478692858cf21a3a941c47d002d47b63758c3d1d66054c30e801f02d21fcc45b88c70e0d02c676e8c3d1d6602c40ce8ec103360c840da8f0b0c8e065c01e803f002236dc6dc82d50bf61bdc2bc837d0b3619ba058cedd01620c849428383253e08b49418ecf259e47b461e8eb30c0219343238f0f1e16185496f52cf870600e49678e9aa5073b740589285253e09c478791d50d8e3c2c31081d725054a7e19092d125ae06440cc81d70c9a4a7a96fcc3d1d66054c10b82350cf6081440688cb0fe2059400f91cf1d454b5e190801105a919d60348674a5a30e0c1908db90c02066401e80391d364b3c767839907464b147818139047a04a45b352cf987a3acc0a98233042e01a4101880d11961fc496b528581620c8494292cf0c024b440cc52cf86420b4a952c5ff0c0a066400882d8a50b02c419092a525a24a12952c0b10642180416952859dba02c419092dd032e075c9528ecf23db3bdc61e8eb3042e0c8496787ed11b6202494280691d3647b413c8f0f1e06474633d91d0a54b3c2c76e92a501614a1661e8eb30446054c10386750cf60e1c9428f0ea5bb08b496e8199002200e416c8e9b0c0a08cc96a52dd845a17fc32682151e1e08d476740b19dba3b04058822d243e08ec11b8f0f1e064b6e3428399042902c676e80b111b61fb496bcef7259f30f475981530446)) (q (ReplayFast.packedGroup 6 0x3b9461e8eb305c608741018ecf187a3acc98692f90fda3a6c46d827f251a3c3a101c00b1dca30f4759825b04ea3b74787863b252e1fe446d87ed25b2002c7728c3d1d66030698680b185c63bda005cc3d1d66054c0588eeb04063b740d88b3f24ee03045fb87ed11b61fe40058ec1065a0cc478183331d9e09cc94a8e9a86670cc4781832d00163b0459f927701822fdc3f688db01623bac61e8eb304063b740d8928d25f24ad2198c32d045a002c7608b3f24ee03045fb87ed11b620243fc80b11dd630f475982031dba06c40a9830f252605ec0bc8ecf0be24ae2196c0b11dd630f475982031dba06c400581ef1d46487c59f927717bd002e59f927701822fdc3f988b7118e1fb446d880904063b740588eeb187a3acc0a9800b1e060cb496e8333254a0cc410a8e9b1d9e01a498882071e1e17b42f9864d0332064c00881f905b24a8c3798f130e523c42199c00b1e062cfc93b80c117ee1fb446d8809187a3acc0a9826d04f609e49898ece866300e462781f90321002e0588eeb187a3acc1018edd03622cfc005830925ba10ac060927717ee1fbc46e881d055e0cc45ef81f9189e4a3a060c20301823b72198c2031dba2cfc005830925ba02c4775842b24ee30f475981b117ee1fb43f788db11ba202440e82af06663b3c4218e9b04fa0cc2421c203012a3b72199cb3f0406210a005c203167e002c1998ecf108709c43ec91d48667002c11680b11dd6080c76e842b167e49dc61e8eb30362085c5fb87ed0fde236c46e8809103a0abc198827d251d0cc676e8c3d1d66085c198400b84063b7459f9277187a3acc7518ecf042e2fdc3f688db1012002c198cf0f23a23bda005c0b11dd630f475982031dba3a8c76782310856085c59f927717ee1fd4449885d0fda236c421880902a636dc6dc864d23ae3c3430c86d30cf23c2c1038003001601a474d8039189e021c1988333024a0fbc3b186b10bf219a424384a308c63c1a8ebc64d04063b747518ecf046202c4775842b187a3acc10b81b1167e49dc5fb87ef11ba207441a82af06ce1fb446d88430cfa1ac43b1813b07dd3a8e59f82030d6e085433f91d497e349e43f74b3f81623bac61e8eb304063b741c18b3f1e0610ac77b82ef04464af45f848c9861e18ec4644c4f8c8e4c7a5fbc0b11dd630f475982031dba06c49864bf181623bac61e8eb304063b740d882ef26192cfe1c1839901623bac61e8eb31dee0bbc1018edd1d9e085c21881b1257a4c324aac64d0d6122ce12d839b8cfe083a101c20325c20e6c77b47e184d24ab43f0483f8df21bcc3ad47e1987a3acc0a9822d04ce081c0348e9a873702c43f0820324ee4c343f888cb107e3bac21983be84071f8410180b11dd630f475983991d9e3bdc177821d261a1fc446588b307363c3430c92848737080c1cd839d25e11f8610180b11dd630f4759819f03723b0498a8f0a877319fc108420384060ee461e8eb31b6e36e408c8ef70452087478693011d9d0ee60588eeb187a3acc98483b88d47108c97343bd845a09649838ece8773080c35183bd08460e0c78180b11dd630f47598db902323bdc1dc883f11961fc4986819f03723b047858331261e3a6c09c812916a51a8e1de82030fc2066c3514845a5361fc2351c42307061a8c98687f111962cfc77b46a381623bac61e86a31d651f863f080b11dd630f475986a317991f860588eeb187a3acc0cf81b91d823c2c323819700220b542fd866a8d470bd417b93031d450ef661e8eb31e0602c4775842d261230d2101cf0304063bdc93b819b25ae4c343f888cb107e02c47758425187a0ef40fa88451e1a1a8c3f08ece908b49dc0cd92d7261a1fc4465883f108a3b3c1c392ba908b02c461e83bd03ea3c2c931868524a51a8e33f9262877b066c0e98ec11dee48fc0588eeb061e49dc61e8eb302a64b5c98687ed11b61fe494f817b1d9e18ec94992ee8407313c78180b11dd630f47598153077a067c0dc93191d823c2c767930f1d36091c0348ef7084a4b5c1c38ac704060d4c40588dd108a4b9a1decf03077a3b3c77b92d7070e2f421dec0b11dd60ef49228c4f24ee02c461e8eb30ff623744528ab523ae02bc45a82d71e22181437586f90dee18741078955187a3acc0a98db904b2097412f8ec11e1e140c31d8bf10f1617d43518bf6989f49dc7818ef725ae313c98b8ecf26424c660588eeb187a4c647595317a5ae02c47758425187a3acc0a9838717a2067c0dc8ec11e164c3c74d824700d2080c40588dd108a4c5c18492e6a62f2f44620835518b1313e6278ef725ae02c47758f03084a03a493b819b05624c343f687ef11b623743fc8809106a0d9c98b8309061e3b3c760838723a2308478782470c9a3a6c98fc0390331313e77b92d701623bac781842524ee313c1c38ecf263e066c990d30d0fda236c3fc9316a63f02c4775842525ae313c1c38ecf187a3acc5e99319833e4c6476052d7987a4b5c759531d8c424c6e32381d30cd54c6612c820ca62f02c477583bd877a083293bc0b124ee3baa98ac32d0c8e074c13081928e531ca4383528d8cf64a32989cf0f1d364c4633d824b00d2081a987c2630c8e074c93d530d987a3acc0a9930ca5f300ac1218153261e05f42f585f102c64be4966530f82a61fe43fd88db11ba1fb440581630bda4b32986c16302c218649698f0ca617) (q (ReplayFast.packedGroup 6 0x1e8c2f251458b163c4632d87368ffb13143fe4f0f87e2111a785c11510453c1e2c285170bbd3c0e29985c48ffb10141d583ad059a1ff2775c6470cd93b963a0875a9d83175c1fa91e69d47101c8f34e9b85fa40126dcc31b1b6f234c41747dd91a61f725fbc7450eb52fc6471882b063517ce2f988e097d7175420187850b8604ca5efc5d50806476a59fc7490e8e182a37dc5330e8e1bea463c24b2201229e2ea874b081e1e2a2a4c52f0a9115162348544913b14bc2a2485d913e2272421c6410c4219b241ec6a70d52182a419c73f0f09209e1a4831a904b043401787f09047175c1fd80e50265208642a8832903f225440dc8e311c1203e2e68719079e1db2405c0cb024520262e6871907ce1db23fec20b0c151fe61eb91448fe3031400b47e988f2130a181c2bd06051f8620380e523cd1f7e06c81088e5319043c146a3913e1fa233ac89d113e235a2f9c8e3109917be06c91e68bdb174491b4165804605922f5c5930a8d10ae2348546865b09c491e42c98ff2236c3e042c58ca2193c2bc42038e96057e390878481834bdc37980150c1502c632892c6801b15e4328922c8017181405982d6801300cc0ca4005987a3acc0068edd25b2003476e815f01620b240608f031dee109c0048ec1040608b40058ee5187a3acc0a9832d000a0eec41e88db10120814162400582a617b42f98004865b003476e80b101823c0c77b842704062fac41242c981620304781800d1dba3bdc213820325790b16767826f251d0b0e44f87de8163002c7728c3d01623aca0afc00d1dba0304781842f02bd00260068edd187a3acc0ce800b1dca03047818311040608b40a9930d0fda236c3fc882102f20024161415f8406003476e80c11e0608b40058ee5187a3acc0a982c51d36057c760827d04de3c3c767867b040a202c46e881d055e066c0da842a82bf0c440ce82af103e232c0af832c858b003476e80c11e0608b40058ee5187a3acc0a982c51d820c440ce802b055e206c0bc42c585923bac2f588cb258a0b122f5c203001a3b741168c3d1d66203440f8675055e3b3c0cd81b504e210ae78591d50667191c198c6210cd50b16101800d1dba002c7728c3d1d66054c3f88825261a06d47858647058a4c340cd83bc8593003476e822d00163b9461e8eb305ba06c41578bf126190b16788861d0dda00160b480050591080e0058ee501821ca4781400d81823c0c116800b1dca30f4759815304063c44175861d0dda00341c1838b1d9e097412c825f1d363b04787802b062218ec0c087f90ff6236c46e87ed10460b1c00292d102d100360058ee504063c443768c3d1d661874175822d02a60ccc76782c51d820994131842b1e1e3a6c0348209101a232c3f88825114e0b24002800d02d217d410f86371e1a4c7478542c586663b3c0058ee504063c443768c3d1d660bac0608f03045a054c18882c5104e22dc3ff880f0bd63a6c1358f0f0cf618ec19845eb80d200ac97f82088667002c77282031e221bb461e8eb305d60304781822d02a6097412c825f1d363b047878311005618ec16292550301080e61e8eb30d46080c199415f8bde17ac0a987fd104a05ec0af82c48d470304781822d00163b9461e8eb302a617c42158ec106221a8c787825f04d63b3c74d838b005606043fd88dd10164c1c77b46a380163b940608f030e5208b461e8eb302a610ac76085f100163b940608f03062219ec767825d1d3600ac0c087fb11ba208c2f980b1058910ae12c8265255a3b3a199c0c11e06002c77283330c6a10ac188830b1d823bac13281cf1e1e18dc1de8f0a885718d40608f03045a002c7728c3d1d66054c2158f0f04be09941358ecf1d823a6c1c58639005601a478582090c46203446587fd259205e2215c6350c7618dc7608f0b03a60ef6311866a86670ef4786842b06663c3a215c0c11e0608b40058ee5187a3acc0a9825f04ca09ac7678ec11d3610ac188802b101a1ecc0c04333877a3c340608f03045a002c7728c3d1d660ccc46e87ef1016208c2158ecf0d461ca61c28ef68d4730f475992a100163b940608f0304b23b041888c3d1d6602c40a982c3000a05a2215c1530716087c93743338ff603047818c3d1d6610ac785862306663bac464931b1d810cce31183bd1e1a0304781822d00163b9461e8eb302a607a433586471d820c440c0800100563a6c12e8ecf043e0ccc77b442b877a1aec78643bda5a60304781822d00163b9461e8eb302a63bdc1c282e306660874767825d04b23a6c760802b062206043fc87fd11b6232c3f6884702ce1a8c0cd82b88667002c7728c3d1d660b8c0608f03070a08b40a981690fda236c3fc8809040a0ef47678ec104ba0c449678e9a866306040038208818330f475980c11d9e4b7c19840c1818230f4759825b04da3b740ce8ec08663030461e8eb302a60cc4465880d0fc23b740ce8ec104f609e498943318182066c1168c3d1d66054c3fe833104c2099c1348ec11d363c3c0cf802b0c763bac0c0843f06120de2198c3310fe2030461e8eb31dba06c40ce8eeb1d8209ec8ea8c3d1d66054c96992c502d10cc661e8eb304071864786861f251503060058ee5187a3acc0a982031d820984136827b04f23b747678f0f1d36085c988880d11961fc4060420384063bda196c1530fe21ff40b2800102f1080e1018ecf0016) (ReplayFast.packedGroup 6 0x232e34f83e50ee123160c1833691871a7427248bf81ce22de01a85789163038400b48a98f1e4a5a3ddc58d0f7522962c191e291470bfc97c41658c3e059244fc1552599224e0d3921a912306bc914417982aa05e2163c159058d05f60aa817c830305540c0417b82aa05ea103c157040d08160ab82048413055c104446388a2118a232c45108c9119e22884668a7f14a429f416382a6058a0b4c15302d1139e2e584e68a7b14a429e45df8b92177a3b6c5cd0ed904ae2e7812a8edf17343b7476b8b9a1daa3b9c5cd0ee513b62e584ec89d7172c27544e58b961392274c5cb09d1059e0a9816682c3054c0b045b1913e16c2431c89f10c521be44f886e801f232c007488991ba22223d7c8dd0f5d223e46e88c490b3237442c47ef91ba1fba446c8dd1161201e45f880690cb234c432480591a62012443c8d311a11bbe46f86ee9097237c44340a991be02a2414c8df105120e64718838902b238c40a47b190961ec242fc84b10bd1f5644987d48f9f224c3e747c591261f12424c8b7109120de45b88368faf22dc3eb45f591b617d223bc8db08ed1eb646d87ac8f93236c3e446ef91861bba2fac8a30be9222e45485f4911322942fa45b1912216c2443c88f0b61156e444855a910b22342ad4865910e156a431c88b0ab52186442855a88ef218423b47d590c611da3d8c86508ed02a63ea80a8801f1ec4007532b8c7205fe0aa817e9e0f172478345458b261512994c115264f036409947718b9a1dc28f0c71523c11ca62ea87288bd714bc2f551d18baa47428ebc5d123ad4a260109288a623055c98852178bae485a8fdc5d523f511ae22b846a816b14d405a45e78ba2179a2f1c5d10bc5152e297854a8a8f14bc2a345018ba614022f4c5d10bd1121622c84848a07174c28144ff8ba613fa282c5d30a09141e2e985068f1717543c547838baa1e0a3c3c5d50f0d3ace61e8eb2826f175c09b41318bae04c2099c5d702651e162ea87848f1317543c452f18b2e4bc290fc407243d2f4e1fe8bd28df71c6c37d51ef8bae47ba992c0170fe2035c08345e58ba2165c2f253238e6e1c4c3d18c66a643045498fc0e5082204e62eb8138a3b7175c8ed447b88f615e298dc01101994c6608e840b026b175c09a5317a4ee1cca989c5d526254c56300866aa627039420a91daa61b034c18e47298e3e1ca2984c73f02bd4c1e3818c34a60715dc08452ff8ba611e42bc52f985f20c0480352f18ba24bc2956c2ab0dcd21ae956886aa5e314942f152ef89964b9e29084dea5c31ef421e52df8a2e1b9a96ec5f308794b663a187410c154b5e2e1875ea5a7234c43552d18e6e2334470c8e30b9a23843b652cf857a4392964c73d0b9a0f6c38c876ca58f0d54962c7150e6d057e2eb841502bd4af643888668a7714a429d48558bae215295dc5d10bc94ae633e9262a56b11bc24f52b391a24ab646988ba8f6b003c44987b48407175410152a5820a041c06e8378a54315d4083529f8e6e1a74946d28d11a94a6e2e888558b3217923e9c8550fa521c64718870a52f1734389869f0dce1dc494ac81b11714a4e2a98551063915162978544885714bc215528f8cc2162c024846f0a1e127a946c6e7117b22fc45e51f58cba1cda8f3c72123ea229a2f7c40f0baa17ba43cc5d723cd206642a8818905f1734418882f113e234c43c88e709d216ac3b9528b91d2205e45f8816a3eb1d2c204811d243e0eb48fa923ca4f32f4439952378dfa1d6a90fc5d701ca047409c4ea38cb6127a5eec5750ae60cea5edc4cb0b892f6632d849a97af031c00b43398dca1a343af4337866e15dc19c4bd38e4220ca5e6c0cb167703742ca8108906717543d288328fc3175c3f042038812080a558c4f7011928065008b3b15622f345ec85d10b322f5c8eb8bd297af280490f4bd190fe233a5e6d28b140328047858bd3246e175c50080e5022a04cc1e0841517ba17345ed87131e162f4c3c98ea317a21cf43b688e111c623344058bd70b022f34937c35b24ab1c0c399523f872620b441dc8df107520ae471882a904b04542eb80d90b32476c90b85e5088220940914bcb8d4e498a500cbcb140217543d2873f247e2cec92a8bd923ae1664558d26f156149565e58a010f4a1cfc91f928a97ab1ccc5e7d2b3105528065e58a010f5249e45ec4a01a4f22f645e78bdb0ba22f2c8eb859915620d5c2cb8bd524aa2804033804706fa3bc293ccbdd24f24a2e59d8143140149e65ed858724f22ac40a48a00a4f32f2c08a85d70b9a49545ed8bcf0e2a036440591db1d822f5c5e683c117a20d2c381873d0e661db493bc81b1199220e47188830ab5498e38d871f0c15495692a8bd90ba21e342f285991562498c59d926f82762802931d25517b217443c685e50aca2f2c5ed8bdf0f1e2f7292ac79b17b548fe2ea8bdf080615dc3c2485390aa214a916c0b702452f2e5e98bcb243f2cec0a08a009797487c5e9922d17b248fc500814717962ac2929c8e910ef22fc43b4bcb81b2175c8ed85990bc62f3c5ed81150e2a1e8c5ee8bcb11c2238c929858110162f5a5e5c5cd07821db43b8873d0d3e2f442058bcaa4a72f3c5ed83510e2a233439b865b0a4a2f5291fd22d17b2175c5e985e50b3248de5588147140148b65e9814d1401487e5ed879d17a5479638a834b23c9475e3d485e4a3ab175c20791e6a3a3)))) (q (q (ReplayFast.packedGroup 6 0x4fac39f8421088216fc0558131280e495c8f4808b08fe1cec1e080b70686500c2e3857d2812136c27f87950d2a1934320876f03e6239447388eb008621fc3ee885d0a7a177c28e8bb9114a297aa05c71911c323842ef54099672052454b54078ec21c3c2fb862f0c4618b4045819903e6137c9afc51f26bd4fde1bb80cd022e14d41b893eb27ee1104a02d2d50eb9500e5988149151d50065828b93027629729ffcba1162604ec53553fd8f361e3c68d53fb949e2e1409d8af697074fe438a93f115ea04fc5c153f995d604fc5bc53f78bae175421053f58e261c5453053f3a7b21ccc466881b27e22ccc9648b02a7e3171c93c53ef965e350c9f6c0d323c94f5609d8bc0a7a74f549e953eb86ee046406680af27d611041f993c8a79b2be49e68b86a7d70ddc06680af02324fa63a283aaa7cf04fc59953e58e2a4f6409d8a60a7c70ac49085317a62e1db29f0cb03027e2e429efc7130e2a351a9eec13f172d4f6e33a85dea7b31c4c38a8b08a7af1c4c38a8d4aa7ab4f54556814316694f560a4813b17894f4e4f189fd027e2a4a9e8c6f7239d4f3e1d59211074d4f263a293c8a79b04ec52853cb96722f2409d8a96a7930ebc1dc875ca78f0b8c8a753c58266037c06653c3904223b29e0c3db23c94efe2e18122a77b47849ddd277259136e6964871907b636e447353b9a62e4b229dbc05d06ea03749034c6582323192470c8e111294ed65ac84eaa767191c0cc53b187f211229d7c85910694eb634f8770a7570a6c34f86e6a75318843b053a789960214283535da6ba13aa9d2c73d07be1db29d1c2df07254e86019805ea73f4e343d2873f0eba18a42ea811907ee47ec419867d0ad249ac931539d808612fa9cdc4890e694e662bb8138a6ab0f7c9aa53978f1e32029cac38904a94e4e3898732a7231994333860aa71f06140f752b9a71a1cfc3d2875d0c5220cc95c8786a71b1e9439f875aa69f18a43874c6785621122632c74b0755318613286b298bb082c1d644a190be1fda076c4a118ba1e3494d80ec98bf1c541a5873498bb03b462e80cb01da128462e85990bda13642a34c5d98c214a407684a10b324bc42f18c5d0a1214842bf8c5f0b9611bc8e88c6518ce196c389869d270621d4473934ea707221c96988650e6e127c067834327054e2e43188d6a7131c6443288e6a70f036c031538586961cca469c74b0f15128607688d3019612829c1c0430219318e32291ea986b11e427f496181ba0432250c0ed11a630d42ca8c6312c2151c2a48c6508ba1bf49c18c5d09422884952c05701b6041a250c65b0a2e1e6c2c38a012702235491084a100864a929c1c8d301da165421553818cba0d7439c537f8ac615dc083446b8c5a11aa9bec139267301fc00b53078cc24b1a510d2090245234e5108c5d18c6318428b8c650f364ce46318c611442317463288d30b8e1e6c783889925a6221c32d85170afa03b40828043093e1554983872e91a7171c3cd8f071132221c2be8343260e234a9bdc4eb01221b9a9bcc4cb0a0d4dd606c9216a6db15dc0864b5990ee226a510c0ed0b36318c63085c70afa288428e8c650f36177c99c8899110e2d64083810900ba0d0c500865d186a1c0c39c4b5981da03640a18b58a64b036c99253398afa02dc9028c34a64700cc0f8530988ba1bf444e52bd8f464c22267c5730a0d03b626780eca44714bc2e284d50a8d2b262df875e899f2b242c78c6481db4dd40768591159217b46328c3506be133a611c87711d21dc2267d2bb0f1a31949b68a2115924bc42908c5d18be011c32d846f2646488c24f40eda6ea31949b68a2115924bc462e80470cb604ec5ac80ed0f1a1e3c95d85e718ce158c2b285210e7e1e0c90b8c5f0d2a01b42378c2281db4db4630937525e231745648a21008e319432d813b16b214a42678c670b9a1c4c0768565242e01b49af93390a42317c237869d1847127c95e84ea81db2b24510804718ca178c95d852118be11bc24f88672442220c46a80ed2645133e08a85d10f46474439f8c230aba158c2e285210f0a1e0c26684cf082e1acc3ac85f726ef18043875279a4f214f29baca211592052463153738d2a1daa9b8c0d3069203da9b7c5cd01a61c6443188eb0ed54d1e9a388e8a6db1424510851d0a36318c9b38c5ca6d71394929876aa6d3020490b53678b2e178a9b2c0e5242d4d8e39084150f154d8602184c0a6bf00bc030535d90ee1f9a9add2d90b894d6632a86670cca1cbc96c9236a6af162405d9204a6ab1a7c3b753538ab21cca9a8c46b09bd4d3e272934d8b561daa611ca210f461cfc2f485630b2e1e1462e84170a36308a9a5c55b2442127a9a4c5910bd14d1e43b84e8a68b0e942e25343901249dc8f05341823a04e299fc7bf11d94cf639e87130f221db2962c35725894cee23c8500a22f11bc2734c239442308c15a829b222d4ce6510800518460ad414d8edc9163039c45852058b8e1c0c902533782ea07ca99ac4eb24a61dba2d8c5b111d54cce90188c0a66311bc751532f81be005a996c86511ce1dca97cc4cb09fd4b3608c8122a40b177c902853ca52f482c35952698e7e1e1a788c87f0a75222e3cd8f108f6b1ed444552298e7a1db246ec7a311b9486e3908784a3c71e8c10148e383060cfa46fc18924d1237639088db8e7e1e12469c65b0f361ce2468c73f0f05) (ReplayFast.packedGroup 6 0x438634e831b27861dca2cec0b706864f5c2ce86fd09664cdc2d190e10e6649e44668d6b10564fba99bc4b3165e4386870878f22972f1c6b980d523ca20b4414830319012cbe9eb8733119a20ac40d876d178e35cc6a580d523c912ce2c0858f165d129e25984a70af1167697e80b706861d6ca0380cd002a02ac2ce9405229516763a187410b6a16ec679939125b216745c1c6450c8615e2404c4f104020ffc200843f08820f041bb93eb016e0dc41a18b830dfa1d843ad873b280e033400a941d281e343468c8b851a36344c6708af70d3a4ff49eb80d5101214a42c0936f11ce11bc4438db71a0a4d6499b831ca81f0ddc100844106e202dc9f5840107fe0d0c5c186fd0ec21d6c39d940e97132bec09f8b88a83b0ddc1b880b7078210041ff834300864cfca07d40f1ff54cfe68c8b851a36344c6708af727fa4f5c06a85810eda4cfc07b5405a7a61c0c9e3514b97063a6c8a7940122960af49ff514ba2961b748744bb9a80a14025c1cbb91706346c39e8ceea837171c29e4303876a0c0aa0cc79b27e113c62788377019a00441008061282311e426591ff0a3e501613f84fe89e30ddc22080cd022e14d42e9940506ee11040669407087e0804278827903e633cc13f80150b7e1d0496c870f08fe1d8426d84fe96ff2924578813b16fd420e9e69411282e04ec84154178f1e2beaa08c78f1711501e92b875d0ec21d04823c62f0e1d13c6100843f09e2411c0f9827b27ef132c281504789e20ddc22080cd022e14d400a85d3040233cc8239404a7cb2f4429e50478b7e4b64355850289e30ddc06681170a6a00542e98201087e110482386ab09e209ec2e281f319e64b62823d04726f14f5639e9342a78f2cbc9ea8a8c9dcf1e3c6ca940315222ccc32d80471dcd4ea609d8a5ea50f168c93c51a18e264f945cb50478a120ddc06681170a6a00542e9820107fe100421f844106e24fac97e80b70ac211fc23c84ef2576171439d92d919e607cc0ba84db208d453e3cd8795224f2f2409f8b38a08f10fc22083c106861d8437e8bb9208e449c2c3914f23421e6c90251a18b0e1e6c38a8733119a20ac40d83190eda500a8a7c5870f3648149f05127a24e45365ca813f160d449e8a691271ada35d42e3857d0e321e544705127857a0ed4893514d96c604fc5695127a282439436e9138a08f411c6b88d49224e31fa823d04721d64382893c3b5057a3fdc8728225227543ae3c78d731b32320415e865b076a44e2870c78f1a95411e9eb90471a4a34dc624865b076a4662823cfff119a20ac40d8319063a1db415e80d517493ffe39991e10b022cba5dccb83170a346c68c8ce117722bda5c1cfd31ff6161c5c14ffb95f204fc5c34fd3a7fa1e5468e4845a1ba3f7c85d8229108933ce31193a897731e3c9a14635857a297223bc79127e10b1e0a1813f13a5080621f844106ee0dc49f592fd016e108c0cd80cd00220054052811701564fdc2df87410e861cfc10a8421024a04c4a03875524ae47a431a808b09c22ee482382c708ee137467982011fa63fec7e48fff14a2420e3c78a529fff02847ea84f70d963f6a7fdc61b0336008c0b387f30fd649f47fd9099210e0544376809b0e0e3b2c39381ed21653fee42282232106136c37685e727fa1c1a7e9cfd3215e422c30e8223108908060cd82011ff618747ee913521f21bb410b81630fe61fac93e81510e0e026c3938ef503da45fa7fdd01907123fea100c61b04020e247ff8fdd843a2112100c61b0c6a3f748728fe50dda008c10081669fbb18d47ee90490dba1b2c80e8641204141260ab821702c93f763f987eb04021bb40a880a1226e13dca0942018fe649f43f6861b08a2055c2fa870704021e3c64a4cf3833645340ac8cf30712440c8119185042e05943f987eb02a2028436591a099e742e484a8fdd2192088c30f884488ef33c43c78cf2858f10fc220837708460b1c87091a5224e4f1c8a742c78686066c82486ed21d639bc73591052176409410b861d02c61fb43f992870fd649f41638151029e1c24383871501a6026c2c180f71e021f6c0ea8061110641cc2438453005a11da875d0eb1fe63f7c9e3c389190e0a6c52250eb8c3a211484dc21d0446425a824d0eb2282426c80282190c3a21160b183bf908a0efa823d0471d3741249e38e9b22814f1e17382eb2049412682493c72349411ea08914d208e440c1718ff0a08f1b8436591a105c6411c27b9036a343463c27b91a0a29b43a436e86cb229619048a65411a8220b9c17e8fff9fc21b743658fff0c824002a08d41121ca1b7489c864128271b2c89e541185d63f94a08878f2826297ca0ac2bd14d9504e050901b09ee1b2c8105411a8061c0c66b829b152d500e6a382bd1add2ee61bb80cd022e0dc4220843f00224fdc2df874127d61cfc21080ab0262501c346873b016e500ca07879b0b0e0f041a18bb9282205245488a610e061c549f854118b0e2ccc9ec870327e12ee62c387130eda239c47488871b6e22f4399870328222ee4571851d0d3e0a6c37254118292296c53480d32781503e2c385d907820d0c9fe94090e261db447388870fba1ccc39b8655281a2ee4521888b01a6136c26e8a49273b4e7407b540d82922bd42e3851d11c15026529814915f5500e1bb940314a2052457c540386e20ddc21f80cd0022005408b93f70e82)) (q (ReplayFast.packedGroup 6 0x48c2f3854d8b86136c3ae44b387b24792239c217044a088c85a4201843a087c87f404586ee0dc49f583430846066c10084b308e61ea48eb844d103e15842b1857b0b2e079c0f481db039e0ac402244f189e20fa41ef8b8a89e32da41f08c96872f0e5c1ed83e716d50c0e32d88a8808b08342f384b325fa02dc0668011002a021c90c84db0d6a1d743b086530e761bf496c860d060601142788d271a9a0f7c65144f1872e32c41ec8b74872f0f8c1eb83e517490c0e2ce8303210613c42a687bf072e0af43c7865b16ee0f5c8a147bf8f1e1efa2a6c54d0f1e34a22a6c7f90a9a3b9a3fcc78f174915362e780d50e0a2b6c1f1880889e313c42a683970f1e35822a6c78f1a7513c63c78bba872f0f6406a91e5101204ec1cb430386062114278865b16fd13c68cc8fdd207d0c0e39988cf1052233440d84f10e66233c43f88290f7e0c0c58b8d6f1ac2034c2a647bf9a8e3504584430386060af43fc8c2e89e31dac34f869d193a32ac1818c26896704549e2447386860dc41bb80b727d613c41008445103e4f4c0ed81e903ce4bf4259879b08e512ce25987bf28024fec46c86fd15ea1cf41ed878f165d2bd659b8bc702762a5246cc76109b6137425f90eb1d351efe6b9878f0f7d207e9c6873f10661d74378934e89e308041bb93eb06e20d0c226878d0f4a13c440f8ffb229a23644dccb15027e2e8a46cd12707b6368240fcd191a9235c46d482bd229e36e2278c377040211343d2878d27d602dc1b8834308e61efc4db88d913724fec3818ccd1b4a0f5c96493c315e911ce1b893eb016e0ddc1a18587165a2cac40f84f127e64f742c38713027e11ca278cd290e2613c240fc5870e2a4fc440f8b0e965b2e249fc8b2d15da04fc5bd4b2d8e26161c39e83db281a0b1c4f64b2b8b0e0d0c38193df161e207ca0c8472903f2cac40f8b1096574b241ed88e7281e36dc55480d527812c3e9f38bc291b302dc4db88d91b4a1c0c68d48d9937202dc3df93d709661cf446c88e711d6221c6db86a30e6e19541ed8af5170a4cfc06a811300860c74095817500da0a040f98b03a3a6084a57ac70327dd26e66a1870319c126de3df93d709661ccc466881b136e1cf446c49b79a96346c8a583d9178d23663b692c907c211ca3dfd3d7096634945898d6b19de2e846b98703250e4d0a3dac58709651c16294854d10fa220443f88830f7e233c07b848d0e69160e6b9813f174911ce5bc8b93172211cc5cb44f199b234946918d2908e71c0c23b4397905a20a4069839708e60c0c5bf93d5149911ce53493d514c90e5e51393d51445080610083ff080210fc22083c106ee0dc49f580b7068613c42c191d70af6165c46c8045808a0e5c59c84718e322c1a1cbc045072e1c649e54397a7522e52022cb03008a34fc69c8d271a9a2e546a285cb08de1cf434e80d10a524cb2022d14f008a2f2468e8d751b4e368c6cd85cf057a14a457a404588e2011468a8d9d072e35b2238cd071abe36441cbc2bd0e7a4382022c5290b9a01146788d0f0e7a1a74054c46f2659011629485cd161e2ef46b389b9136e044c15e873d063620b44188db727aa20ec05482c30d46218c47387050e020e5c9b8812b08e211cc3b9867b00d201143da4b0f8b9a11bc44287bf10424dc418d804728292c0e5988af916722c1c58a8b2b164e14a42e6914f057a2bd62378b0f063523662ce88d910132bd44048d21161120262948b0315f62ca45578b2d0e06196c2e780d508de2022581cb0315e22c343818b338f1e4ee2587c82111092c0e3c7865b0e6e233440d92c90ee21a745874af595ea2c0c5998aa9164603546b148d98bce167428492fd11b233b469e8d471a6a1a743c7865b1a071dc493b873699db034c6ca8ced1a06356c3c7940523c933b66cf8ced0f1e196c718d3bb0e6d367e0698d638f1e196c39b88cd1056206c8f287710d3a358a6cacd171ade3654a018bc31b3e47942e7846f1062480c43185a71ca238c436584e491b302dc2f3859d2342034c99b935911b21bf426d876091b3034c2a6887f119e196c39a454d8a52153429f941d01ee1f6c3df888311b24e6aa0ec48b092e20229eac529105a20c443f82c30a9a14fc07b848b10c54d666848d610e0647944168829060631c299bc0d30bce142405b878f266e4d6434e877111ce221c3ee8db7258a03dc18e8655008605d4a0381f2a6b334046ac8bb30e064f5299bc78f0b9a14a432d87370f762334467881b110621fc3b6848b0b4614ea8d0cd411a431e3c8d088cd10361db43b8873d0d3a34828d0c7330e6e1c0c32d8cdc9a8314a46728d3b1a822e5c381846f0cb6172c06888099106233439a459d8e2a46822c1c4f104020ffc200843f08820f041bb93eb016e0dc41a188090b3a160c3cd93370e2a4f7c9ec87131a8214449ab5337a6b24cdc9f05419827e2c0a99bd3590f364cdca078b3315524b2406a88e71b6e4792a07c0d3027e47945e194059b6e239c9645337a6b235bc99b8b10a6b3161c3819418a66f1e6c2c3933711ce1db439d875b027e1bf4a0c8b9ea66f161c44387330e06207e09f8b9e8b0745346d08d671ada2c546ba869d0a221e542c185c70e321dc440f85de9b43453c15e91270e321cf46d0831aa29f03540698aac9b4336dc473914f0ed916761a1859d1a9235c46d48b351b420af439e871901a6) (q (ReplayFast.packedGroup 6 0x4302419c5210bd1160e9ff8583029204fc4f8481f8f4a1cfc3ae881f106615a42b185d509ba4b5409085469ab733cc3354d4d808a0df26a4c3d907ae2d9a6a1c79b131935069ed8736973f32440fe8cee8623416c1889106967f015c00b4b15835e3eea582c1dd02d50c165c3830517292bb668c8d71057a3522388c11309660f64388492b92560d5c1a58ad692572b641af8c84905b20b4495900305f23db2495c2f705ea3e52416d12f1f1a0c047fa4711905a20ec1c745438b224aea238c76327b211c2246cd41173e0ddc2468af90b0e350c54f837115d601141a1854307ea100c5768afb162a2ccc32d86fd0a8a2bc22a1c377091a350c54f892b161d12366a18d41173e12342a1879b170d150e2468d41173e150c3cd89848a87150c6a08711173d150e6a08b9f091a0ddc3c88543080650222a1c48d1a822e7c95c8fd2891b35045cf8d430586123402284570f7e03242a184dd0ec2005c2208b3e891b35045cf8149091916263899228891b350c0228371091a151c44e80c90dfa290c52889ed12024784466881b160a2f7c7608a5325922912246ca5106e201146a185651486164c6a08b9f0b1217241a189ed1492476c08a8bdf1d8211040918a53148a02dc96488e70e2a034c44387dd258a03dc24b848d1cfe21926a3c081002d351630186070d65350e6a08b9f06ee0b1a3f3c5a709c91f963f388770fca173c038846f10ca169c2734d41808a34fe2c891d69a7b16ac2724d39826e17042ba85069a4b1ccc93b876a8857164c2154bcb8bfe19a25cfc37706e2338468c8045173e2f2a691d2d90eb92e7e57b80d30e2a163c1a18a4f02762e145cf83f507fe04541e0840319de32440918d1b016e032439e8d25013603dc3ed882b1036348c18e4d259a362bdc527813b170a2e7c1e080d30e2a260c00b873d01c6485c03680811a1a1a943b988e711d236dc40b939506352f2e1bb8af706e233840698d190e2a163c4c1804506862f2c1e08441087e293c09d8b8508060fd41ff81151a3633bc64881230e7a02dc064801701c6485c0408d0d0d4a1dcc47387dd01ee026c9fe910497970ddc57b8b9f170a04ec5274b9f93062c3a59fc0e323b52c5e5898b05026d2c469318788961f476c5898b048e230524528459d967e05d63c28bcb0f0d01161bb859d02ea1c4457b80450f7e0b1c54f4b098e7a2382388c1750b3a01141bb87110f7e4fea554d3bf0eb52a8e2df84de95430fd408e83aa91af047409a48318aca15d4260471182ea011409f81490f7e27b2161c14913d905d646b82c315520d0c4188703017605241b8804506ee16743da81750e221e3409f8477103e1efc4ff47118e06171c05d853d10fe233c23b91e127e21c4409f8833161d235e1618aa90b8e20c438183770b3a1ed4022837106863494551878d0f4a4f6439988d710ba177c5888d39173e2c243df83e115412c4628e89d6954734940ba82c3155220c438183770b3a1ed402283710686207c3df844d05621e6c2c18d39173e13c458445839546050c4eb41759a4a10fc22083c105862aa4418870306ee16743da804506e20d0c2c18b1127b22e7c3cd87331a72233458b87e31056206c3b8876d0d2a16bc39d87bf0eba108455187d901aa04ac18e806d02ea0a1269cd3d90e061ccc466882b103612cc96487bf155d2e7e9ec8b0915fa1e4439e931696230d0c1b880450b3a0b0c41883770f6a2aa42c1840316222a840a189d4972318143874b118b8e1c0c1a18b110e2a1e6c39988d710ba177c28e89ca96230d0c0a189d70e2a1c0c259882b119a1e6c3994583878204fc2c18403029204fc4f787030b8e02ec29e887f119e1e6c8f045838e0602ec23b85c70a7a21f44158b0f01a647943df8582961f1efc5cb44778e2611da554c3770b3a20c4161804506e22e443da8b0f08062c44554814913f12c4609f814313bd2c3e58887bf161d2c469ef879108820d0c96687bf0246170c3ad86fd0e664f844668b9f10562aa42598b10972320c4161804506ee0dc496687bf17224f845878791173e2aa458880d518bd2e7e3c8813f01a62e7c62fd2c927864f025c8c7a5103d2c4e08d80df02652c160718016936f1c6418d483186ee01143df859d27a50c1615e8ba285871674022837705861efc9e942c3808a1efc2ce82c306ee4f1a161c045259a1c0c58280bb16260dc42ce83770f6a34e402281230b86045c16883050eba1f64a0080bb057a0b0c7c1430586861e343d289b685870d0c38a80bb0e06034c15e8ddb0e0a3e3c0cd838723ca2e44416883110563e1c414887f05862334182853f26e2317c30a801b209234ee25084629a730ddc2ce93fe962701143df4b0586ee16744f083770b3a1c0c6928b1306e22c1438a804506861efc55584b31a6a20ac03788cd15ca3ffc3c68b370802207a69ac3d901aa12cc08988310d4604aa692c0452599348e11d8772966f1e3c59b4d218f1e2a52676c5bf0f0d2fae7608bbb81c64cba5c9c2bd07b248fc2594b9183b610fc7b98fa117130b8c7c84b238b02162c5914b698f4e2da2599c71516652da695d85630aca2faa598d38b0e6d2cbe1ff8136965b172c237934a9657126c910855a962b1c5457d94171c612bd632d8d0891b3021409a44b381aa12ca422c7a90bcd20269ae812a8ff3045c09147bf822a048a2cec0450f52) (ReplayFast.packedGroup 6 0x4f76021828b08b6181c22c86030026018c4d68d6d056221ac04386b127b93b0e3038603002604942b185650b36018c0e882b1067e021c3588ec2a847115ca11929b1cfe5092a14c91f1222245432d886aa84f07740b754258c0e182400a86030bfa1c3c5fb82d7280e351474d898302862402a11c609002a17f4a1085430e1e03345545421a842246c09d89349ecf1a740388f66a84304fc0a188f0a83f170c3ae53df864e224a896c9370cb624c2761c975138a26344c189c727be0d2c34f8f4e962b171c4704893962a44b44498fc303663b0aa0ec45708b2166c26054199c1a1132a0bc7450eb94fce39093f2a82b116c298940f823250363a285c49cff165473f53ff8e7e17549fcc45b0a624fbe08a85c4a25b2c5476f8feb0342416a6a2d12d0f2a1e843058d430f1a269c9f793f90f7e115c22d84590026207c39f938d08021d7404393ff1a8a500e26d8500a7ff1e0c38785630a8d4fe63df89530286248a9f7c60b0f2a4fbc4e453f381ba15e29f7c45b0a62175439f93eb824217129f3c14312194f861d5913d9c1a0eba896c60b1a862712800d001225a4044171915aa25b0b7416d9020a003400489682ef2279350e3cd878f138e1e744d2881f080225d4201894f1a8601bc48d4d438f361e744d2878f138e207c1fb89970806253c5e98d431a6a260a9efc45b08b201b403a93dd8a0e26d2435c50d256a21ac37445af8afa177a1c8c183080a0cfa1c7c3910b5e0e3a9edc6410d02182a9ecc59923a14f5e2e985d127ae4f6463a850f18d94f66289851918d14f5e2e985d1145228942858a22a77704fc72ac143139d39160a489e89c33163c9dd92c49bcf0f9c1f08c409bc7379c7228e190446378a722c2191ca9379e71b8de7043a3842706c3b907e61f626fece0d1bfa088c1148e449bfb379c1138dfca7ab050c4ec53cb8ae2157c0864e4b9c0239c41118e4a9cb337c472c82231c754e569ca8df6a78f107c0c1833c9c5f38bc10e8e70a78b1a745ae53c1828604fc4f253b98286287a748ce8d09b63a42997d32f0f2a1e3c66953af997232f43c88cba9cef092c73b4d838d4a360a448c15511214ea60c28040a7374b8c0b34db18ae2157c0834dab9b5636c29cace3f04463972747c2130c0e005a72ac2171bdd38367328e37044a37ba703c5d50ba21eaa6fcce071caa37e40cf8e0c9cab06b40dc8dde9c0f381c72a81a31bd539f630f861d0c3239f426e8e8ea7170c9c9aec64703254d6631381e502dd4cfe0ec933ea6ab1f143fa4dbb83d60ae26d5cdab1b7606cc6fc4dab836a36aa9a7c0330c9a065a720c4b700c536c66f38db1037639029a5c033005e0a129a1c9ff078e29ba910d221176138ce1f08d1e9c0b4d0c7198de7033e38129a1d3431bbe06c47035343834a06746f5533f8c8e00cc0cb42078cf2081a5ccc5d71c124cfc1f483df17314cfe2ea85d717620f746ab4dab838236aa99bc64d03254cbe66b879b19a9468601c81909c1346847044dad9b5a38146d881a11bcd36b66d6819d034e36aa6d6cdad0366377a714cb7716e31a745b84e098baa175c7048cb307aa2daa704c5d50bae0f1c1e48b769b6737bc71b819d1c110c6618c8e291b6638cc0cf81b7265d38a618c819b1bce37ac0d281bd1bbe38a46d54db3833606740d881b31c0e38a46d9532f83360c647028e291b614cb601981909c5300cc32381949bab37547148ddf036a3832714c1a9033a37e26eacde71c82068c7024dc59baa37141298e289bab09241238dd4a62f4ebc1b752b9a5c6452a383c61d0dda1c1a943c3d5079e0f245c5523f87ce0f6c5cc52298baa175c6538b6d07c232f2912c02921d548861ec8d56a40719340ca51a18baa175c1e983d1078a2e928a7c02902fd45362e985d71579452e015825121d5450e12290eaa25719042e985d50cfa1aba893c0f5009943ae31d817ca1c300ac31c817c957b00bc0444a99957a2d2c54c814913cd2af655e813f0286273255ecabd0276284a86bc64d24f50c6618c8e551c6606d46f5455985e20bd48114319863239040dc8de6863306c40df8df8862f0c642ac8316a10709bc1085049803647327ffc03f007214027fec67f25d53fee0278fe790be1f1a7c6cfe71f1a0bec7fa4fe785ca0b8c7b74fdd8d4a1dba273c46f0a16139a7cdc6a10a2213a27c9c7130f1e1daa19ac5770f061e14326827b066a06627bacf751f36402c174912a9eeb3dd47c982f51ff93dd616e82df1ee93f4e2c2850b0bbd02b605680169f971cf49aa4f9181ca0fec09b4f8791d223ac43b885d09ca153c2ef4f838b0a145c4704ee78cba196c605435386a60d1c1a48abe86a72be41a98bf49a4b1c4c6924ebd84be084273fc0cb0a8d3946728900d1f8606ac75a4e519ca2067c0db8ec29ca33bb40d090629c6322f444d4ddb890e19a26dcc65b17dd2c5658a81b5035207047524b15962a06ec0d18ebc962b2c547544da79b4e42cc80e821721f9369e6d3821904463f5a6d3cfeb043a423a6d2c6930eb9368e500865d2449368628086b29b3f02bc16c4d9d9ff20e1c7e54d9ba0da3f0c10e90509b2b435c10e903e9b23068c0d48fe49adf1cfc3ae4d6d938a196c4d64d6b8026498a6b3cd671ad640a411390169ad7088c11291769acf3f9c884822921ed358e4d6850d1369357e6af838b070a42ca6afd1750712))))) (q (q (q (ReplayFast.packedGroup 6 0xbec8094f8d9f1a401c89482e91f3153461628196a99f40ec8b5819f20f9533630186090e4a5172a65c5fd0c0619a2a64cb830cd1531e0f78c4f03f153162de80dd28ba22fc3f854258c061164303845b284949e62c09278a98700bc04354c1867e0cdc38e82d6a97f04ec94354bd90361dc2a5dc7a9089d52e6389873d07c24b42a5bc7291ab552d6966949f1a9952ce2fc85ff0cd5527e3a2811907e2527ca3154b1896e19c2a57c457282a157c44e54ad8e86084aa51c65b294545868ce91210446410a7a5d16102523d2aa55c745075e0eac70684410eb94b2e23e92caa953088c82254a790365072a52c7a51add470632d91c0a9470a6c45454a1a4ee45126dcc65d1b71527e05783aaa93b0ac4223549b82321d2c1d6549989e61712a41c5650ac6520c19e549788fa016c2605495805e017a070c337067e038416b5493831a0cfaa48c7210f11523e2af85c4a91b16042c58d92a91711f426147e38fc604aaa44d48907c20fa465754899ae60f7466a5487a176425c1118fdea90b120428354838312005aa40c083002d4e7622e8539273951fe0fe9096a6474c8c0fc52518ac64942991d32300c1517ea2f90d0a8fb0f842c4547ba47e476a9c2c715270951e6223833f28ef0744a3ac03300c52f561a58bd4a8e71bf42a4c5950a9151c6381853ca8df100440f485185320f14350843d0dce22f4428546da64a0432a35c35b06c62bc2943c65b0cba2832694c3cd078e34a25cbd287172e2e92a34c2a905462802a33c0c9002d519620988dc91b71e8c46d5463819a048a848cfed04024242a30cf591e5e087479f545fa14e1cac86d545d88b214c42bc545b84ca09843c553258aca4c92a2cc25b04b20cfa4dfc9bf028a253205ac0d70169515e2ae856b02114c0e2b19302a8ab036c02053a988fa4ea2a29c5690a660b5c19e5451a1f2440c29c8f88a5431584950544fa89e10cc216843b21ed513ea2790ef086e4542a27c42f085243b2a26c47d00812e5e1e38b96a897344c0a68a4ca89300bc031529f8b36041c084805d06f145268679149071246425e0d29f028205345e0529f93f2051454652558b0249525c2d29f028205345c2529f949e05144f644ad8b3639fc06584ad020d1cc6a14873d07620af402ac8e510760e4a029c713253d0006029800100a9154639885510e714e06466881b28514a36381858105521974946938097ab1c545ea84b291c7104c39080dd06ea238a4a0c941002d511e1e383cd14a9511606d8059020d15260658548a8834aec2b19440a887102c43c54418e7e105c3c24b918bf22e42a1fc7130e7a1a749b5543d87660a8c21e543b8b2e148c2f154398aca178aa1bc5610bc548a69148a6f079e2952a1ac0e50822476aa19c9cf02822a6a150c2a1076610f2962c5cd1036220c2d4941ca47f038c0558016a4530f0c1e48a609573197432d8ab8972f0f0c1e48b9695572aac0a0814513c12aae555814d139511de2c384768e230af43884b9382262e4a445c585111548162c3920497330f3c91f48cb973248a22acc7191195037e06f813089e30be42ac4201842e08021cbc4f10ec60e5a377c58f258914b629686ee8f63114c3d847d588a61f52452c349114950a63c994288b5f171c2d753a183a24e825ccc22d173150c63208330866b00f419a4ebd8d0a3af2591c58f164505960a98164a85f0364760542d8b22151aa15c59923ad50a639e83c92839508e34e8d3d0edd5076389876c8dd33c1c28b889b117a1ba2965c52f25955036285846f09c94f7608e85d728194f2e08e8130a5cf181c30486030bfa35128b7d16f25ce0bcc17e900ea5cf45648ce82f7203d45be8b7904305de46728d5c6030bfa19aa761c45708b64b9a4b5c591113925664b2869d12d50c46a1187a92842508c3d287a90f1a115c30485fd1cfe0c444ac8143122e247c49185810b8e1c4c8d585af112a206c9e5873b1d854f2e470876b07c21a744848915237b174ca0a51ab88ae116c28484de92b3115c73f89c7138a26fc2c087130c1217f438789830ebe1c0c39d8745132e0f843b688e7110e1cbc9c086551ada256402e941c9d871c3c3af48f7a376444436091bc905b1c4c5844311905a508c3d48ec30eae115c73f87a50c0617f41bb8373088219ac1888143122e247c491890111ee2414381865d07ce46aa188c0130c06065c304801505aa246c4e289bf130625644c687030cba0aac18890e8905b508c3d487570ea6115c73f87a50f1a182492b93cb016e048c91593dd0286245c48f882d12014f7605b89c5137e260c416c703105a1564172915ca797495c22d86090a6200549e594150b8a0b5c0909429138a26fc4c18703105a4f747ce54298286245c48f8923120216042e387030e2620b493c93dd85ba3dea9e5c5d309b64f2c0a18917123e240448a85810a2248129e5c5d3123627144df8983136a1c0c28a8e889d87508c3a9845b0a621114761810502424f2c2e24ec38086508c221844505161a3422b8e7f0f4a1ea43c6845b0c0e11643018013024a3b0c0a18917123e16049ee806328520ac404394258d62141a9eec5c7123e115c22c86030bfa166c02e866b11ee12ec32e85090dd238c42d74ec38516115c22c86030bfa04944e289c7137e1c4c2c08ec327ba017433589590976197428486e91176221c39b835d1305) (ReplayFast.packedGroup 6 0x28549c3c14726ea2afa942c95b010228540a68147182e2afc2cc943b01b21fc403181068f6f05045a6453982124e1c08240bf843e4a12053c0a70a721bb405f87b70e114f5618f82d0a00b50cc0a3813d13d12e1605380bc96fb2e145be8a47028633ea7cbcaf713a605345774b1b81da051c0a58a288c6b29ac31a8a4e95572aac55293d516353df6ad48f971efa0b948024f9785f60b8c7cb55a9a04a3eb41749140aab33c0424b91869b5300440454d899b121e5c3d08da89b1355646c44bff9a6a2ffaad3c69d269956969aa81649a83161c6a046278c6205c431384c0ab4732bc2598c90ab4307e40f880330331567e309849700023f9c2314ce58e261c54672559d8a22292a33ac5870cb63c1c33a872eab3703645ef40ad821a042401780ac92f325e499c8c84ab2f565c994559999c232440bb8bf2ab2f100c9fe4b15991e321c39e8b14a4a7494c275412b822603541ec812aab2b184c448959388c621e642c87fa895b2da4617849b185216043c787a9257617942b28c250cb63b04610873d1e16476c60f83c106ae4b4224dc5ed0a861ea4076849b184a28640a0814716a22b0406c84ac8937150c3d480ed0bda14242c8852f0f1e17443899593158230741ad849b11ce50a4610874510f22d440a08a1890f3036408e8879279617143b884f30d3a309aac9c14714315646615948d16a1404e8099003227e0bbc8975013a026408c16e915ca0270b6c1719012aaa304342b5857101b6554289ec11922794fe62eb93f8a13307f41da82bd2131441e3388da30572441a9a6c87110364d32ac7c7a70a8556361b98bccab17045ca97558982ee095aac3c4ff0a0612040435585805608e40be55839fc640340d48fbcab03045409a557f8e7e1e8c3ad4aeb88462bac8ec557d8d0e083aabdc7190f322382abcc3d327594d3627584e90aaa4d32abbc77124a613b2abac0d9026d06461938190aae7125c231419184f207240c84f9daa9a146c6bd4f6f9f323e7417e8f6e90f30f041e48879184155c63448210aac31d14ab0556f8806207aa46c14314314f3e08c93cea88b020ca424d699ad20f841e38d849ad335441ea8d689a9b35341bd53a980b64ea2694c7a328812e5e6948b96a83715f4a0d4e098b0e5232465c59b2889046e70488ca81bf046c06f53838b164e0a382c58d0e094dee28a937a9f071e547c147e58a1e1f929f8c58127e11e262ec92e6899f133c3c4468b899a1a2a9b9c46d0aaa4dcc283556d8f4229e2a6aca4d1476289c14c94d4aad7557c9e4556980e201bc66455678baa505408c87450ad21c6c38f91e90eba1decab048d3881a234a374c65f0dd1559600a80ccaac7490c92b875eaac30ea41d6555f8a6a14cc16a555d8ee21554a11555b8d3a3322aacc7951b19555e3ca8b38aaab47fc1358c34a90b132ca42547180261164043850095ff161ca3847b18f622bbc1a58afeaaa715941a0526b8a6249aaa70c36129c1554690485c4aa9f144c6bb554d8a2e147453846e38cb61b8aaa5d19d2172086c881554981ba0dd49e34e918d1a135c26d8e911d161712aa3c5fd0c121c3a1c8c3750721042e02c810aaa8b130c26c84c0aa871c0c9c254718b8e51c2a7cc4cb29f2141aaa0c18528a92f6e2e98bdaaa7f4b543af553d89b6135c27f553b8ae601027fdcffb08c554e62ab84ea986b132c28f8c34aa6f10340ba4c6787f20dc46334f038c161314781553583fa0952a99c7030b5e19d4a7f55318cb61ba21cac39511c954be06d8016a9d311fc2bc51f3a3e604aa9f2c5870b8e1c0c9f294e8aa5b032c082536d8e7a4b42963c56326d92fb632e92c6872b20ec1ca4ab797da2adc1ae8aee97db0d7c1b28becaa57006c30c81668e531ca43acd4d923d61d62a94c29911514b7e32d92deaa4f1c0ca7a52d18e264b42a92d1e90ebd2ad61ad836106c62ad2a53c8cd0b46529aa91c35106b63372a90d27724a92f562c0870317a9547e13594de9a530f546944e319c621b9a6b0c3c707aa3582a8ed1d10ac6236aa8dc1a724492aee154865d29e92ace55980751575546632e82a90dcd545e3859504a6671a8499948098a1a11bc03a8808aa2b163c1ab87151661356628b85111ab1544e47388870e5d53fe1ae94fe90130f743508808aa231a8412a550f805e005a983c58b260d54361258208aa17006c0b35509890248629e3d3c70675541e01c8086aa0b20f4a6f5503855a0a644e855018232202aa7fc6610aa153f62348e7ea9f74c6c03054f98ace1712a7bd29b06f553d69708550a86f1484a1b92f8a9e714842f154f18b32178aa77c7030aa14cce373933309d54d4e9a985150a362c829a9c9db0a1a27722a9c55326a5126e32d858b110e126c2aa9144a9db02dc94f4aeb86a20d6c1b18aea9c670f9c71954eb948e0d2c52b447b8e4611eaa74c35d29c1539e390840911a550f6a1485f38be650f2570c06f15c14a2e945825495c301c4570484b898e212aa72c71302260f8439e94b9283a2394473883b110e1cbc17982e10725538e0c181f2a9c319742a853098cb61bba23cc59708f2148c25e528388b24a0a3d8c35f06ae336a39cc7b11005126e44392d30e724c2424d54df8e42104c3c554dd842e4092a6dc71506a21ccaa6cc6210cd12fc646682bb17e1535e0c281f2a9ab0edc71a52b38aa24acc37154d3a2ba)) (q (ReplayFast.packedGroup 6 0xd6c21e884d103650a4abc8a69081628ea4fcc7130f2e4bc42cc8a7f0bc6162c32d85090a422a1c34e80530dce10b4a5e88b8922f0f445488a8f0e2619d453a8797122e0d8c0a5813d151a27e49788a7f228a233440d94292af229a451d840b28f64b3252dc40b075517ce2f992c89423045496a4675951e396c33a8a6907a22a4484b942b151a1e5448b87130b0e28443df812313f2170c08b947d0ebe005c47388e90d1a232c44388bd14fe222c28b83430dc6041434a869d005e52145434a1194d2289c52683b5142227e49948f0b07fe296c97e8a3b041a4262508c73d29ca2e4c32e865b14b629fc9db8a109cb71bf433a8a69212e50ac54683d11522245c72d8115024248244fc88cb07c229fc7438a8e9cb71bf433a8a6907a22a4484b942b151a245c0918a4d0fe22a3c2c38e5b14fe47441a183731666296a72dc5850f2a196c74394e507824c9c4fc467587a22a4484b942b151a1e5448b874502322fac9668a4d2ac627e406287f11d222a3c38985871cb647e437e912b23a229fc32d86751d0e1cbc2d183c107d223341d684471476206c75e876b288a1a7454351d181b60164903512b86e64bdca554e878b0e1c4c3ca865b0cea529c3974e5b922e1d5c26e84d709b6127453f865b0a2e44ac6fa8e8705fa396a895cbdb0b8a2a1c741912b0d3a3a12748d097259a031408c874507a22a44a158a8d0f2a245ca0b84dd1d22136c28b849d14fd425e48b89df212e29a43a2811917d627e409f8a8d0ba21ea48eb94170aba4b5284bc9df212e0f44548873d23a227e409f8a8d25e21ea45478a7f1646179c3c7941d0cb6142429088e729722a1c96980f5256947461e88a910e7a425c51389171e161efc52d947b247e1c641ff9217147601b434f81fd051e4a2c3b9509787a22a448e88a6907b60f8484b51d187820f4454889170e8a04645f583ab13f20f9c52d82cb28c543be96a9416a12f27e47858a5a8f0f467c8128419843e42ea1e8ca8f23a229d43c38a3b083217548778a5b07a2425c08c84092ac20ad4a6a5097947629d4513828d14d21adc0fe9567147629d4513828d056a1e7484b55678efa0ad484443d1878a0f4453491e713f143be3c391d10832289c53a8a4d076e28ec146835107960c2415a879d220a1e8c3be8a8d21de05141bd932913f14fbe71c877d1c9147463c38a3b2ade4e7c5e989f914d2296c51381fd151e2934388c3b50e211e1e3c3946f14e91e1e3c389f9082e4ca44ef8d2902962a323c3c145151a1e8c94d813d13bd106648b93ef14ea1e1c3d18bc1122e4fbc53a84190f0e1e8c546814b082e4ca44ef47878e7e245c9f7841914ea23443c38563082e47445e053ef8e7e1e94ad586910eb91066ad4873f14ea559c9f787a308324d8c5e044198e7e56a453a956727de1e8cad6878b14d2175452d8419022a171429a853305b229341d882bd1c9956b62ea85690b8a04545e053ef8e7e175446887870ad21c849f78418ab53245c26695a92b571cfc3d28da524c62342ad4ca752ace56a453455678e7e559c3c188a70f462f02ad4c4cb150e28ec35084cd0706085453a8a3b0532289c15a81fd21254e669cc878aab4b0394099411f8e961c841d688df023d557610883f304254ac6958889ea70f13742a553718efa09fc35a52b98922118a6c5c5370e1d36266c4879d0f361e3c6c5513f8162065c01e8578914b12c44524fa3a572059a51cc09909c628e27cacd7b0a1e360260ad13f182a3e8c17e82e31f2944fe89f937120460bb47fb537185ca0bfc801513f9eda3dc41738f7a9f4730547c782eb1f55305618082fb05d244fa608cc11003e008c7d14c119ee2008480c4c0da92a00bc9948088980303f40914bfd8c3a0c0400f8166969b0074ad2804e92b718540b348d9833e059a461c5c302712296312866e893b166c941801700b212f21a9c353093a30449c39433182d0d4e1a98abf142a051c60393870f52305a3edc3ff11b1127624e955d181912761a98abf142a051c6039387182e04ec5a68b6918363c2c5fe871901a617342c6804708de127444188650fb6239c4618c15114a2fd2461c353157e28540a38c0702762d347858bfd270e305c5b48c1b12b62fac2a18c010f1a4b2224eca150a1e11bc24e8353157e051c6039387182e04ec5a68b691836169c461449d86a62afc50a8147180e4e1c60b813b169a2da460d8f0b17fa1c6406985cd10ea4b4c3ee955d181a1634023846f0a1e219424e852908ba3054a1680b726e22fd2aaec353157e28540a38c07270e305ca9cc59723ad4e1e1a98abf02922852942c7f10f7d20be40d88710d3a4d34094955c8f6f00bc0454353942a0d4c60387b7029a05046088c17169a4ca42cc93d910aa03649c383c10bc6306c3c6806d0a122fd4156869d269a2134417843d06860d140868bfd005e494ea1a808a905f2fd406c8c0712b60ec43df8c01018a1f8400b8379005e04321a9c95b2856305c0a18b4d1e164ca408a87bf01b250bc5fe83c107fe100c09880c518022f9c60d806d17ea005c39e8719057a0d4c0408c110a261a943b9882f11d20c6c43b953886a70d4c06c834317be306c38c873d26520ffc5f380d917be306c4ad8825182e485c03687bf018a285400b802f0102481c6088c0d0a261a9423792530ee51ede94287b6a86714842f35285a50a) (q (ReplayFast.packedGroup 6 0x1e44a0e88eb10ba424c2ca859b19f233d428c85aea1274ca41fd936912fa1fc408a8ce98fbe0c7c05a8016991b05345294af5a68a095c994898713062404201814d12f922360a68a5088eb053467f4257a7b253c412b84750a42344223ad2f104ae4f64a158cff29e2261c52982ad1a3a142494d878d01b2485c08a8d0915ea11bc9998c9500fe1fc40914257a9e24a6c06c9217265211d497884c90a424dc412b8d0a899304544054475a5e211d2263d2170bae004c92994cc88eb53c429095bb0b0253c4284929b0f1a4ca41e080d9242e50ac9b882571a0233dc32d9529191a50d42058cdf19d60d449b64257a85656ec38994f10a124a6c3c693d901b2485c03693292b7a239c47488ed1b6e21dc40b88bd10a61a7427584e90aae11bc23a84c7099233d4a8c8a49055a1b94373825708164f7415a8e4684af183c67a806d078233a48498c8b0836095c12a8309265607f43fd888d0d1d424e1e0943504e6099c66e952321260c6c1c4843cab7b1c4c1e0869d0ee156ee97894f10a124a6c3c680d9242e01b499483c11a0e1484687869d08de13ac43b88e90ede1dc439e871919e21f846715345a6d24a12676c3a32689133e67684ceab731c2c3a295b7a39e0eaa88bc50f222d2cbe06c8b2eab6b1e3494d55b38ae612f2ad8c4f70d6956be50b878f06a556b62bc84ab021955ce3099572ab5704743a5840f075917c693a9259246a17c444f466d8ada15842ba8567170607ac255866cab5342cc83682431ead43163c987130ee13b3e86284971d9d568e24b902e9a070f4c35287930e26340aac5c46909bd56268d190bb048a41caa7cc5d329f155d620b80850f1616fc2e185070aea04e2ab3c35b0e261e4c3819278aa93557c8e786f90b8954beaaf85c4aa2701749034293852656229b4c0db26d1542e381835f24f14ab632e92aca9ab151429354d38a2a014a693c3cd078e349aa5ec10703ce0422a5bc53305ad529e33881e903d60412a4fc0dd067e51d4086549981b204c2999c07326654fcea3480ed053e0a9450553e1882e4ca29e5c4d10e7e17129a3c35b068a297a91fc14112a144f62ea93f29f9f04544a392089cb7197c5414c2f81b622da616d4eb14f130ae08a808898531874a8540d781ae54ba613c69f0d422efa612c71324a930760969498895b30ac24dc49b158228646168147027603b42568b508937126c61648bba85603b224dca191176307c2cc92bb285603b43d18c2f06a21e342f1849b25e2309224dc2ad093630a42c085090cb6014c2908c26917730b4a1580ed25e222ec6128a19183a012450048bb8b324aec3c685e30a1230b49788521184a2864613858b0cb611bc24f92d311761e8c8eb8c2f01da1a7415686e6983b30749ec8c2e983b4edc612858b0b3228643c982ad0a36196c2f18521184e30745c9c35b00a51bde37b8a8fa3be462435d918a8def46348ca86d12335080637b84730402421a37bcfe5203e086c7e744ef89de334a2a8d15f204a067c83944ef8aa22b942778cd508062a3c51e44ef8f1e1c4c2a88ae50b1e2e4c37b86fd08860f0439988cd1036507439d873d0eba32bc89e84ef259929fe05b87be8aa315445b9840319aa0fec65083f5195e2e4c37b86fd087e25d472d8ccd0b022cca2a8c43f0aa225d432e865b17ca330c02e91d10fe204122a8c55119421c5406a8b930dee1bf4221843f078225d472d8ccd0b021cd4466882b06360aecad18a7f282d396e2ca80cb1016562c084455187fa335437b86fd17260fc4657878f0aa249dca3e4b93947a2e4c5728357247d2e4e5c9865d0cb62f9466193b71cb52e4e37b86fd17264d1c5728c91069632841fd83fd07e24edc5b98cd5195e330c3c7858b29c94d1e2c7835719420fec1fe83f116e633549a38cae97272e4c5f253478e261e3ca89947ca47f32841fd8a8ea25706dc0d58fbe9f6b41ac0cf901a9edf1cfca5b46f7887e324437b84ef22563ed4451cf6f1146534a7dad12b0dee13bc6698c91088610fc1a5835f09e20d746508ae517ca0ff49db810519aa330c0f5878f0cb63ed2895c44322551bde22186f72257495c3b046f7992210fc80986f705ce0bcc7fac2fd1fe943be1739012a12f0fd41fd82d28def324421f86f71d233a4417082f71fed3a4680382eb22511bde21f8c910dee3eac80984ef89de2a4237bc4f111464572277c44318561bdc2774b9386ba324237bc6f7195e0ed464846f78de62fda277ccd30de61bdc37c860109de2e4c65783f11cb732841a58c909727180437c86f70de613bc6698c9106960d7c1ae8ca115ca2f941fd93b707fa2dcc6618cd50e4f162c32d878f29c913be6698443087e0f0414584ef22ba1c9c8ab8b930516110c1e084ef087e07ac51e8ee90f1e023c04e8cd51e924554ab78ab10f052e4e1988760952302bc8e783f105ad2a3e09d8b72951b03649e54a878d4a01cc9a3876a94ff1d1408c93e094eb527c9664a6986e63c3a526c3f5089528ee1ab9144944f1e9c94d4055857a015496444efa2be441421f917a89db1554276448581ba55249db805705ae180429986f90af21714277848493f314242f3430385320c0a056d575015a04ca4efd34d1129101e2039328922f03948ed46758e8a046487743d187a22a445478713144e19d453a82a30f2e245c4ef89f917824ca41e08a4d076e) (ReplayFast.packedGroup 6 0x4bf42ab8d0d022a175c29d853d08ba1bf437d833910560c74acc805d12fa481c3328667272207a426686f527de1a84723433981b2095c23a84e71a0a485c99483c1016a1efc05b80cb1a26260c0629339149e324414b859b0a2611b42a7855510f6346c39f8d0d11721a8419c487b949e3244686806d0d4a4d343b8887d117223a443b84e90b4214ec22e93ab0caa1edc260481986860d34903805d17e5144e23a82570f7e260c52780d9242e031499c8c91052e02d4686806d26520f04289896d09d621ec40c825508ea095c4c180d9242e1efc0629339173e30ea4b6c25708ea036490b80b51a1a260c3df80c526721a8464845ab8d4a4cd2289c5ef0fc2346c67086a50e3213b661184ea89cf11d412b87bf01b2485c05a8d0d1306031499c846f149e143c64882972666196c68c447588ea25b427393dd19e9139e27393ff09d9139e4b687bf0196095c273944b19f1139e27385110afa1efc05b85c70b5616bc44b887f0a76117427693130a26290c4b68a4714a21c541a88d410caa25f41bc91d10fe125f62cd897c8a2713b406c92170b56139c28985af029a15f43df80b70b8e225c43f853b08ba4f8405a87b701b2481c1a184ed262625b466d859b0b561efc67e83790e2a350432a897da92e1fc2276c96d09da323467f496d8b5613b427384750f7e032c06280b7016a036490b93291e162f7c1ff8d171a12294c2be85c70b36144c2ef889710fe14ec22e8d1d19ca022c941802f23a213041a186551a8116ae27680d90b562f7c64745ab8b561e8452345ab829a33a2276c4e70f7e032c06280d9242e01b42d584ed0a2625b44be8cf926723224352879512f3277c2d7496d8f2a4ca41ff942f1e16139c27685130f7e032c1e0896d1a2a33c4671857d0b8e1cf4a05496d8a261d8c2c38ce515ea2c54439c5130d4a2a1c3b885a31f0d13b623a8a4909da1e4452844ed8b5625e42e3857d09ce4ca41e08a471e1650bc5218a450e321cf4470850909d916ae27384750f3225b4284851319ce25e42be85c709db24044bc87bf018a02dc06c921700da4ca41e09339145e1a94439845d0a7621f4438881b0ede1dc42d584ec92db1e6427387bf018a036490b806d265205344bc85af112a4d34352896d145d25e63df80cb07a125b63cc85af112a206ca1a840b12f24ce4964897a89cf02d4525896d19be02d44c38d110f7e032c68585c70afa4ca41e084e699bf02d428e8a4a930f02d45258987265121ce062849c88eb02d49948475149621cc6888987880625b2439c0b508ea1efc52585190196342c2e3858526520f040a68cf709cf3c2ca178cdf19d61c6439e88e10f22343a23ac7bf018a036490b806d26520f0427384750f323374439898712fa4ce46444987a65226061ff8c9290e7139c23a89810f1a142c23787bf016e036490b806d0d4a261c275873b10e621fc91b941a88eb139c8498a5308ea323e12b95971a39261e273850b08de036490b806d26520f043cc8cdd0d4a13ac43b88e90ee61c6467e8f0b19c5260684987bf0196036490b806d26520f0468b8cdd1a29139e849850b0f7e032c06280d9242e01b499483c1130e3f4c2d785a30b42345c4c084e7267221dc64788e91fb9261e84987bf018a036490b806d26520f0444a88711036139c2d59253130e3f746464987a652036490b87bf018a424c929806d112a21c427385a10b5611bc285881b0b0a0f044c394231929261ea1a933912f255ec4c3525380da225443884e708de142c275858507821a8492983ff12fa4ce2929c5a10b56322464a8f0b11c21c6464250938a1611bc3df80cb01b2485c036932908064f84849928519f2494c6445285a1261efc9f080cb04ae036490b806d0a1611bc0a6944b145e494e2d786a12769424e3d09329080633a63cd8cfc99cf144c5244cdd8f22161c2858af509ce21c443b889511d2177c2d1941c95eb161c38985ab0b4223824c2c65b1a8125b60a68cf6911b206443d40b584ae4da405a8983250902d657a9369016a1e4444647df9b6e4a4a05ad369099225b492980b515ea1d8c99480d9242e021426487df259a106a4b6c0b515ea1d8c06c921726d2021499487df083625f43f892cc8fbf4da43ef888d930a4a123efc7df15ea4ca41e0888d283a23ac42e93690b5e2604942488da85e2bd49b4873d19cd1f7e9b487df12024a123efc0d9242e4da404280a10fbe25b494247df8a3233a405a888d19ba166c3ef4ce9a85e4da4673c97b2509223628c850915ea036490b806d26520f0496488e9102e1f7c2b0859b25f2424c61b47df95ea02d43b180d926d2175ca669284816b22349b482572652045405a89830fe233a205ac88d19ce4ca406c9369022a175c92987df063e0ca405a945d002d494ea8c87f0911b339c57a825724a62232a8cc14d1201494e3cc87931a312236673825724a6223468c52538b36339c12b92531a0a4f760a68a48a4a7339c3f08af504ae494c39e8a45029a33ba929caf50b2a158467387e101b2485c042825700da4ca41e0941d11d223ac40b885d24a6293c52283d1145e16bc28492f914361a541469534a4a723a445e88170ac2339c3f0932915ea036490b808504ae01b41e0814d192233bc14b92530cb64eaa929c50925f230ec849c6952a69339e3f0932907f62bd412b83c119f6291c673873d19fa)))) (q (q (ReplayFast.packedGroup 6 0x28ac621c71306c6528486242318bb212b434f8763052a095c3f0820d188603b43d483fb0bce56c48d890df07be08c41208c59224a420432d930f2395310e12b8147060628aa22ec45d18ed0c0e1e98302986f170426f4827a786034c15e88268e3b1c74166833a962b1c0c38a834b27e125861b98960950f4e0c4734731879e1cc245dc26b0569095e97882568fa30364a2142578fa222ec3e894f10a124f646388c6f052a2a1c5ad80d90992485c635852100da095c634835b184a1a749a688cc950f050451147d1a5e22b2c3e880ed028e288a4fcc26b04d256024b1d2e320911f46a9c8acb144631bc4b1829502762d6c5b48f0b17d631c46218c5101a6317c61b4295991a1f4414a8a870f1a179458a47d1991a1e343e88a870bce27e42908c7893f31e3c14a47d193f2338c3e849f9991a1e344fc4ce3852a1e3c6718a871459338e09d804708de0a542c58ce310ea4b4c7514ce388de0a545438ce30f1e2d92671c78d191a4aec2b28a870bb2476c90b806d09d61a8425683ff19c603b23e8c295150e3f746754295a12632343c68855150e33a45698c8d0f1a03b47e985e50a1231bc5158047150e424c641878d191a4aec2b28ec118b21cf42ec82951e16476c90b94bb18960f041ff806d05161c64256869f01461dcc40d87d0a1272d8c5438c83191a1e5c076942b20c7339c5695057828203b23f2c7e502553f76ada8c8c9fa732343c685e6950f323454380ed28de1cfc3c692bb2b1e4e342b185e70eba234433e86290a424ddc3594f8796c6196c5ad4a87991a1e3439f85d1150e4aec08a855d0b8a13442f34a87991a1e345434eeb84ba0832722c0db0219323e1fc8008991b323c6464d41a776391454d4cdf8286286a647cc8f19be03b43cd8d090f3655bc5b14cdf8f42323e39f878d191e057c624956f01da337c62b829518760ec41a282bd22524b043ad4c8f98fe30ec66f8c8f1892315c5b08d350f3a03b4a37959100de28a2647cc7f17a6323a68dc01d2ae5337e9cf8cde9a2f04ec5b04d15a0c606d482b4d13a2563afa688d00501d9343e82c8f410486421a5cfc5350a5e16f4a3148ddaaca1efa39ac3ff161d0a5646e8a01173e0a5439a865d18fd1cd65cf8c8d0f361cd4ab78d0916c51cd639a88dd06f10a5639a88dd052a0de2685d2cd0f7e1082684c143145533e608080f90af10a5639a8b9f1a12323467c88dd14021e3440f956f087e56447b7819302ee0a5482d4d0998961e6c624419383264cdc38f88d099f32e7ca378c8c99e32b1406a8a9a99df18043374b9f8f1a1cd446e929b06f92c563c78c708e6b2e7c1b98bd3162a1cd4675c78f15a91cd65cf8bd3162a1cd43c78c3e8e6b1e345cf8bd30e6a02dc09185c30eba3234611c4db0bcd1cd65cf8bd3191a2c542c78c23173e3c2c5e988dd14020d0c3c685e70a1233ac3818cef16ca2d6c389866100961eec39a4cef8f1e336a675c78d0a861e3c63e4c23973e2f4c3c685e519192e7e6478b158f1a308c0768ceb15a64a6c58a8c7f0e7e057c5cf4ceb91ba308c074838098470dcc6118ad299cf04ec5154cdb827628b2611ca2b02763c2c5b14a87a536401246ecc2319b6339c1b880ed150e23746758793122e2d92675c91716c52a1e6118cdb19ce0dc41ba80ed150e237409e8ad4950f03b43c98a8699cf339cada8cda99cf336c3c685431a99338e3ce8ce899b7338c0768cdb19ce308c3c6873f0f0a1c8467180ed0f3e0dec9948b9e99cf338c58a80ec99c7308c40f8c8c98471e34671837713be308c646cc8d19061e5463f4c8d8f364e5a611cc2315a61e6c5684c23aade32346118c7e991b55bc3cd8c8c99c7338c3c694f701da0dd43ce80ed15a6339c674c7971905339e20a898699cb261c5694ce381da1e8466fc0ed19b71e7463f4c8f8f3a03b2646cb61027628a2611c13f16c52e7e0a28b62962b2c54641879f19012c563c9879918fd2a1e09e8ad293bf150c0224987827a2d8a4bec243005648d44b6c0770f9e2002440d587011921f62e2873f0e9921ee132920286d70c241b5432b8af20caca6847ad82ae01a401387ac90330e0c16c48178b2a22722abd44904d630d42ab4815a4ea22bc3e3914f0cc60d5c02846f5892e0074aca45ab806203ec02f455784ce30322aac1d31dd5153e42f87c700a1144e13488d0872303741c844e784c6541a250c4a102c9117623785aa8543051c05a8af685272eec2bc40b5a652036490b83c100da095c05a87bf018a11d44c18d0d2672324452782a119f63c2ca178bdf19c233bc68d87190e7a1a943b988e910ee205c1498bf3091a544c682833988de143c27542a184ae11d4150879d1a310c763cb8d1a854311d412b8a4f016a343428a847504ae139c682859b0f7e260c52780d9242e031499c8c910196344c05a8d0d016e4ca41e0851308da153c2aa887b1a3617bc9898cef19c2206419c831d0b42117442682a11875117603688710d4213a219cc0d904ae11d42738d05242e4ca41e080b50f7e02dc0658d131306031499c8a4f19220a5c2cd851308da153c2aa887b1a364c4c67088190bde33bc2ab8d0d00da21f444088151056214c18d843d0712544218ec0d904ae11d42738d05242e4ca41e080b50f7e02dc0658d131306031499c8a4f19220a5c2cd851308da153c2aa887b1a364c4c67088190bde) (ReplayFast.packedGroup 6 0x148442a498195b64b2447388870e320f04634847514762602634cadb2592239c443871907f60ffc6349145285624aa634d42b15cd316e9bd92b492e734fc56d83fb07fe100c64f897319a231a462d882515c531a63c78cce98b71c6496488e7110e28ec6674c5389922b9a56dc7a907ea0fec1ff8c97080632cc51983c10a8632b495d85290e3215742bd85990b2e2b6c6588ca901a6011c3c783570cb6146c59692d119561cec08a8bda98a33b645c9c0951d312cc6656898787fe0fd41fd8c970f7e02dc58a8c86917f22fc56c495d92ba29024bcc14915b525760a48ae8917f052451848ab88ea0524517487d88ea324242acc9d261232fa417c1550c7622aa413cead034e3efa3f2c7e51f3203d475047e581e203bc774438982ee417c82a838920e51ca60f793b303f11c16288869d12f113b61ed84758e32209c964430388ea2b0a12bc65b25a103ae18180eb0e0a1e8c11887a901da0a5412b87290b32178c28487e509da320c99484c906a20ab432d9145078231f446a8521016a1c0c45e8c7929ea1b9c1d886a118b61f4424d44ed8f5203b41e785990bc6142406c82570f4608c414a921700da20bc2908c7708de1a74276482f8f5203b405a834501b2485c1e782570b160a54156865b130e534c968849b0e7a1f440428c528fcb142406c8231052a28ac516921706a24514290806d119a569c512472984ae1ea407687a3052a1ca40a38a2b145a0f3c62186950d3a50dc51247298fca095c14a89cf15a62b542c583cf055a196c4c394d325a2126c566873d010a4c645634705860603ac38280ed0bce14848eb85650a8621543df921723b60ffc98d808a8e0b215414a8705139e28ac06982570a86179c1e885290cb6148451285cb08de5452382c8550e0a051c56985d9095a0a5c12b8423052a0ad40a38c510e522b52382d2bb0af6159412b88550fca0a5469494430e0a051c56a8ac70cb60f3c9b647e5869e0d445694705828e2b4a118c7190e2a320a075c303046203ac076829504ae312c2c58a1d028e2b149ec94f1189a142429082ad016a311432d8b9281d70c0c11887a928562da462685cd18961c4c6188c4b0a86311c12b8ac50bca0a5438180bb06be35343828f9f01d64c6c0308ef08607095c2438231052a1f94a1593d90b3203b42f1882f02822d8c5aa8b651f0e162c1a882ad29a60c0a417c509052a28ac4f48a1d145a4fd41a89145119a14844178a248fcb08c412b8295200a03b43d492bb0a86179c2bd87e5145627a44e78a1d07a21c541ab85cf01a2148432d8529166211bc51247e58f524aec2bd855d0bce095c2e8887d15a62a6c5628cf10e2a148433a8acd158e01c43f2487d8bce4aec2bd854304ae011c09d8b6316be2d5438a80d30a5214242438f87165a0c0e2908b5c846308c418193d90f461cfc0af8bd31a211ca639f84870cb61ca488e4303860603b4a158f0b15aa336c5b24303917e176418184ad052a21f45b282570fc2316c4ae94f1187e1424290835b076231e4428c65b10a12576516814715a922fe45f9313190522fe6418bd327b233940764303a86a0c0c076946516ca21f60a08a2c8607519414a87a928562b5412b953918ce368c50086710096019c78b4231860608c22a6c8bf00bd0cbe237850d0d3a34f47c9430386060a542a6832f01da1ea495d83f90bce095c569844d0af6112c290865b05160d0c4e794d315990cbe181832f024a40122a6c32f027604f407687a90a9a28aa197d43506060cbc2c8887d16ae1cf45af8b6315362d4c12b858d052a0d7c3818d250d2a1a74a1b8b5c90fb1d1408c840528c60b2c1d5432fa86a2d8c38983031536095c2e8829523ae178c0768363228a233440d942916ae1d1408c8b9f08b90c0e14a942b01da53c4a1a825706062d4c5b1835b0e26162c8a288cd103650a45ab8119259a202c05b8b5f2ace1c0c2d18d250a424f12181d42b060621f412b84871b4619c450080ed01ba1664086832f006605ac15c946920b63fac4acc19f21e121f612b84871b4650ac07683d5052a0d0c43e92cd12b2162ca5c8141143d25660768141145521f612b84870ce203f40b58a0101da0ae4a3493df220d0cbe12b848701ba1664031810c860703742cc85d106ea042408680c500ae0c0ca0a80168607166406e8375021a015c08480c5030650d4a78942b0ec61744a60945306061c8c197887d0b86558c29087632412121630386af090921f602b80c529e24a6ca1587630ba211743a987510ba211742df852109b2022443e8e8f050a36ec0ee863326b612164ae89592001117626885c4860703741ba8109018a0434a628484846308c418185d9095a0a54569942b01ba53c4076850904ae28ac1e9814116c6101c90b8c5900da148439e845c86071764256830301da1ea4a158f0b1536095c2f383e90a12528c4e743038bb212b418189cf130e095a181c5d9095a53c4284830304ad31462ec84ad04ae179c2848302930f146c181423198a208c44c382570bb212b41e982950d3e310a628c2310bb212b407687a901d2150c53a8c5119ce2d8a628c5430a9a1c4c14a8b5316be2d5c1af8c2524ee4e922a6c7130bce150c12b85cd01a204ec2a680b7143631441e8454d8a9a048a628c70306be1c12118c0e5242e176425682310a121a7c14a82570bce146c3d480ed07a6)) (q (ReplayFast.packedGroup 6 0x26f605a893e936726044a589ba9363004c2eb80d92652485ca668417011525de2cd913c917f26044d88171117e25da4d8c981136224dc9ec891f098e48fa4d8ca3b130122fe45f8a3b126d26ae95d875127f124c64d584571cfe260449894cb135e35b449a89c1027a4ffc4a749af8296053447849ab930224c44d794cb02e2181c30486030bfa26c44d58d450cb626f435787ab1366270a4dec981126226c49ff89be9363260449889af02e227244d68511136226f44a449b18f3e16bc44a881b28524ffc4d849c9926226044d7817113921e7c2858a872996149c9ff87ab23812a1e4c089bb139324c4a658d6d13824ffc2ea873f129e49ac6b181710026246c615852700e301c47b149c18c1217f430386031a8a05c44e386af0f5626ce34e91ca935f05c44bbc9c50f4214444e085af112a206c4bb89c927fe26ca4d1c0d32a2924c64c08ad9135e24c448f84c7028e24da498c1710f3a131c54383c928521a7447388e925a621dc45e8adb11e2268c4984adb8d3a1e74621814712212a1e4918147127126be56c898102e22a1c4d789c912a211bc286879712ee1a74474887709d601c448f4a8795b226040b8879d150e25244a994290d3a239c47492d310ee22f44d188f4950f2604303860315b21abca658adb027a196c0b8801301122a1c49c8f6711e12a1e32d850d08de1e742e584570b3239fc0a0892307a250a43898529150d2b6e0a0891095b326049ec8ad912624ffc09e894895b326049ff93d9002605c4044801300c2532c3d18ad911e224dc49280710f3a44b47b44ad9827a254447a80470f3a196c78b4a3b828e247a4dec143122126ee0a2814d11e926d662f89c6936705144a8498193664ffc4c0890c936724344a3813b125e050c4d293d9130126a6921896a9013044c404499d829226924c0c1710a2a269c22b89a90e7a1e3c34e8f9311d621744ce89a50b5e26024cec171134e26a43c7869d0e7a3e4c47392d311d221dc45e89a325e226724d1c5150b16196c2378c5a9303268c73f89809343039409b48c3882a057c07288c2932709f40454981829224ba35cc1710c0e180c00980a907fe01cc35286b9011606644c0498b9e1613b44c64987920a3c2c47a49819e8e3d3c1868f3692e703644b9497fa02625fc7fa8e9092ff404c1798e9092e7004c4b949798282246a1a6c34d055210f24bbc3c90edd25960a683d09297039400994350116485a499c0d327124b223b7c73d0d3a1dba48ac45708b6137a0b8c171122a26f23b6c11924d505c64bb894b119a25943b6893302e2268422b89bb06c61c4c2c787330dfa25ac4d98c2512fd252e0b889a1103625e44a5892b132650a44dd492b8e8a24aa4bcc76d126605c409e89a092ef1db449981711342052c4da496582e2268448a8797137924563b6893302e226849ff813d12951db60b889a10eda252c0a089148edb25943b689b5098f166406c84c692cb1db49ec89b48edb05c44d0876d12f226f23b6c171134225dc4dd871312ca115c73f89b302e2268499493f907821cec4bf876d06b654824bcd3ff12ef05144a5496582e21e844d0495d8b2a151a495c5d7023a49aa0b8c1710e8a4fe449549578ba2505223ac95d23b505c64bf899302e226cc23a8977131511d64dd8311129655bc4de84750f1a1e442a189b482e3005430482d7132626ec2fe85370e06551c4bb898b06960af4897804512ae05c4801815d12c925de785892a92e74ca44aed21707fe022a495c311129522fe22b8e7e88eb115c1ed84751cfe24ca455c5bb0b6a15e2445c67f210521f60388cca904b36143508cbc8f771e6c60c46ef85ee30a2070c6f325824934070801523e10fd628e8a2e81531bbc05487bb07ea0fec1ff8403078213244128ca1195e33546488ae50f1e11d2412c79b12ba24ac45f882512f228ca412c5870e7a2ccc96886fd0cb622ac2a28ade8f771bbc05483ff19a628fc0a48c528ddf02a41fd83ff08061bbc6528a4119aa334428e857d19ae1e6c2d78899110e550c64a46ef8dde1eec1ff8a3f104a0ffc1fd879510fa225440d92c9194521f628e85af199d20961ff83f519611eee37780a907fe334a377c0a907ea0fec1ff83c10f1e20943dd86ef194221f465746ef8dde21560a483d08ddf1c4c3c783fb07fe0f042e389870e7a16244708f8311ca239c284851d146e21fc44387dd1462478437780d306ae1efc32a80b7273a14ea3ddc3ff015220943c783f50f762cc465748258b0e160466647bb87821e3c2c488e7110e1c4c05483fb07fe1eec6668c9f15c62fb406c8be306ee544c66080b50696222a3ddc3c10f1e1624473888707f60ffc3dd8a312a8628ba3ddc3c10f1e1624475885d11ce221c05483fb07fe20942d787ba904b14743ddcca12a863242054d53907822b6c054840307fe331c3dd878f07f6326ca158adf08ea322a3ddc3ff015254e466240a987fe100c0548cd707fe100c05489770f76209457447bb87f60ffc20180a9194a1c5432d8a410a3625cc2bf852901a6011c1ab8b2d199614842f385e30f1a158437792190f7604b491640a987fe0fec42a878f19461c643c68adb0e7a17344b9857f0a520f04a158ae70bce034c290955b0152332242ac97315b60fec1ff83c1130228c428d857f090e50ac3d48ca315b2179c2c4865b008e239c44392d3256a) (q (ReplayFast.packedGroup 6 0x2a36311870e950f228c27882ef05e63dea51dc01b02c24d540284a3980a2146c026493d8ba6561c32085c524161dfc358439f87420e7a43dc1d110f523f603288fd127a25d629089718f46179a49ec06511fa116422d86070c061ac429084fe9253125c78648fd92ea23f44b88149028624a449e89df81524ca24b8c97511fa05344b84819903225c414d890c90330a6415688fc88cb125c23243bf877e05a21ddc36907760c2440c499389ee00e44c949c98e9654da4e1c23f1471270600e959e937f1e6c9f2498d8f3a2632453c023114d1dd613f8774937b015caa049b58f222bd24d9c61725711c1e1758706817f186405f49b18f2e55e24acc53512b124ae30f892a840f086c10346ef836e1bba4d3c44113bd266e0eb938a933309d496d494188b625024cad42500c92646761806480a71e3c029498d86c22aea4c4c78f287d25ee3ce928c92ef1c4c96249738f3654c24acc56b28a5255e3ce94e092971604aa14941a8e2019249bcab5156d24c61ea8e329257008c23349058c8e0764647933e91c30dcc22348dd831e0cfa453c61f1a76059243dc03310f5203e13e90d68f7718648e64207846601a410347758efa56c20dfc245049e427a0d2c1bf0eea560c0d281ad1fd506fe0df8d15036206e482d41bf9f7a3eec0df8fc28eeb06740d189588edf175c2e2856b02651db630c90488d6f09dc35b473b81e20d9a267c5fb2629131e3569574819f105c3568085099e55d43ba939880cb019406784c7028a25e2263c065019e0c441bed3e7134901964ab806482e3158c4684065819e0c44032898f019e050448440cf8eda4fe439f876f098e0194453892d06fa263c1b1876d27f21cec2c7817108ae11644cd87930f76159406780e513124efc1e7880f016e1a7496888e7188619543ee89c313211eee3b680650f76229c4cb876f098e24b41be898f06c6266c3c993f90e76476c1e0941d11ce221c22b858f0e261ccc37e896b132a30944bd437d8eda01943dd88a706fa265a453c92b0ed9131e3b6892b0eda1eec032899727b2131a43ac87511ce0cba3ddc76d0f7625cc45348bf8e2a034c44148a792560194496814912111eee3b680651256263c46e80650eda24ac3b7817101b24ca490b83c100da1eec4c88cdd27fe266a3ddc9050ed91ed6453857723a91db63da817111c2181c3b78d4300ca250c301876d12a61abc34e88be8f6b05c4470876f00ca250c498876d1a86253c28884571cfe25342d78899110e225440d88710b0e254c19787bb12921ed449d493180ca250c08c817111c2253c288876f1a86180c2fe892512621db44a987ab0d3a1d14a0a893707e224fc1d5835f26ae395c4a6844506420dc4a57866b127649c46ea4937a82a249408c8015002625041ab8e57088252d496695b9295d24c630380651286180c3b686ae91c301944ab89428ee31a743cb877091bb052c49648bf9d265052439c1bf03723aa2418c69d0e321daa3c4c65f25691db63a585d50ed91dbe032899912ae1dbc49b891f029227123b7c91f0ede25440a08311134d1dbe032899900262a343e8808a80cb019448f80650ede27143c48951029222fc49b476f80ca1dbc3c4895106fb004c1be478986221dba032c76f06220192242c6090bfa1c3c9c644758292253a097d0b1211a088c7ea40658ede004c097806506fb11d48eb40658ede04bc0b8801328561ea449285e51292532c32d806513be52ec47a808900c20ac40238e9d00e624f2032c7a90bca252432d942b124a004c49d806506ca012c78b8eed0f1e254c5e9837c825f05c4097894f0f1224ec3dd848512491eee288879b0b0e115c298801508b2004c73f894d0b5e226444d888725a622f45f6894111ea4ab4947869d129225dc4a94789825e1eec3c489248f7705c4097894f0a221e6c2c38457002639fc4a685af11ea022444c888725a61ed44a494cb0a4e196c95a808f1ec51ed622b8e7f129a005400993b71282550c4de4789825e253c242c14911e904be45f93ff0ede3c2c242837d025d1ae63c787ba825f1dbc78585d7126253341c180150c120b6422b93f90d72113c2238751025e22743da46b98ede115c78585d7126253342fe8603090a19ac009805f1062149c9fc845b0d7204bc225875309bd1ae61c1876f0c0e084c22b8f0b0bae24c4a6685fd0c061214335801300be20c429380150c120b640b895810d72110c3c48511229112163b78f0b1262181c30186af0706005430482d902e2115c2fe88dd113a4fe43a892e710e6113c22593e302e602a435c848511c207f435290de90e71dbc46e92e712624fe422b889d0e761d4437e8f0b0bae533406781710686123443985871296113405488e113031a94692494b80260ac421f808b2b0121ce4da898c8f6b4fe439d87b51e1605c4ac083c101521ae428888e10f2221ca35cc98d138e1ae448d48e19246052449c48738e26238457a85c710e60f42498c76f002611d62b28474917f25cc3b7c981126226cc4df876f028e22fc4a78935120b252c2cd89b0917f4bc4498476f930224c445f89b3137e05c43ce891b0b2e270447a890513620d441e188f127fe2414069858f27f21cec2cb845708b2248c3b793bf25a2239c05b86550fba270e9b080f6937f05044df49c1929623d24dfd2f1123526ce4988981136626bc2cd89b11375) (ReplayFast.packedGroup 6 0x386c0ad8e270476546c3fd87ef239a134c306870f1c55056e3be80eb0f5504ce70b8223000238542de85bb03ae28040d98daf267e0c9c1908e1b075a384c17183851865000639d8e0311b2385c0998e0f0862088c0d8815b02c21fcc3f78837103a0634157822d0582370c11e8e1b01da28044828daf01ea0002160c6471c2e383c2188c4f24f60c240ec836701ea36ba0c6ce0f031a370c04d8ae51b5d063604880991b5e38840b1c03303b239020b0c1331c1e06c470b822311b205840b1818d0c3238920adc1331c1e388c0ad86d31c49056e0998e0f0362236470b82231c4618540b187ef103a10c439d8e0302b636bc5728dc3012a0abc36386dd045a08f47138e2d1c361934596418d804606320adce230266383c70b82230686056c02181f91662125c0c6c4dd1c3d04ce46c873b1c0614cc29881331c4e193443d8daf003606dc1608423031a19f4305860d0c4218a40b38e231c561fcc395883701ea0dba0c6c2c108461cec70181331c4e21ec6d781b70036063470b88d915b605843f988370616074c19d935c86171cec70181331c4e21ec6d7801b036e0b0470b8adb11b205843f9927d108220dc211830b0a6614d471186371c3e1a64715872b0e0e0eec70946998a5e157426c87e908d518de39d8e030266389c43d8daf003623640db8e1715b605843fa92ed1c4a125c4d98e211326370c013808f169917d6047804e86171cec70181331c4e19340c685bb061610d63ae84258cfa1aca185c73b1c0604cc713887b1b5e06dc00d864d031a385c46c85bd0b7614cc29a86b50d661df433e8e1b075a2b6c21281610fe620dc3d2830b05b20cee1848434826704cc160c18d056904ce1608133024a1cec70184431c3604a42738dc2858304cc34a818d0e76380c1a185b90ace15ac2ae8e2d0bea1d9470d833b0582074c98789051b86141c6d7810d036e03d455945f585821a5439d8e030b72159c0e9930f0a0e1a6a160c7291c5904ce34a873b1c0616e42b382c10a0e4c3c71186370d2a0b04099818d0b7615a42fa878b08860ad22fac73b1c0606342b385b90a0e4c3c71181b90bea074415a8daf068616f42dd85b90ad61574221810d0ede03d455745f58b7a16ec2b491a1056e110c411878b169d0b06099818d0bea20946d781b70d3220946d781b7026617d434d8695031a1cec70185bb0ad21e2c22182c11c464d749b18b3d0d422d1a160c8251b5e06dc00d8133031a385c46c81530c2a256c3f684330581209609985f50d361a540c68e170e76380c2dd856900124cb43238e2303721a643c59363088610cc5a1469b8d2a063439d8e030b7615a471687830d3600243238e2303721cb460d469b8d2a16ec2b48783031a36bc0db869998261a845f445f58e76380c0e98e230bea18de3618e2c8beb1cec70181d31c46066c46c81d11b5e006c4ad87ed0c2a04cc34a818d1c2e0d0c0a985bd0b7616e42b4856b0aba043421980f50582110c3c5876f155d0b0631b86950b7614cc29a8569104a1e2c34d8cb712de2db434c85f5082a56ac64c82d90582329a34dc6950ad216ec3c585330a6a1a6c350899f175217d420a95ab1a5a0b646a882c18582384a21ac0f506cd04ce099818d1c2e1cec70183430ad6157415b843303a236bc08680f50d3e2b7219dc18d1c2e1cec701843506762dac32381d3001236bc0db8be10d4a300a5b5ce230e5a360c65d433b8d2a1cec70185b90ace2daa099c6950e76380c2dc85670266386c2218e2d06762dae283930f0e531b0c711433b8266386c19d869f01510cee0998e1b0ec60634613855d08864aec716879509dd04ce34a818d0b7a16ec2b583c1075a04cc19d83df16e21cec70185b90ace139c283433b8d3e2daa0c6c73b1c0616f42dd85b90ace15a42b5826528b6098c13085071b86386c09c83ad031a04a45ce87291749063639d8e0304c2098c70d8dc302521cec70185330b7a16ec13083ad0a6a385c70d83851c260b640c7818d06760ac42b582630272159c2dc82650a0e2f8c5a38b5d03722b6c1988e2297c70cec158856b0e76380c13185bd04c204e46e182651c4e15a42dd945b09c638843948b4f037206dc7118e411b5d1ca639d8e0304ca1a74713433b9c2e1cec70182611c3610942de85bb0ad6098c09c8dc30ace16e413285071c4e15a4a2d812917521a745d8430b9c3610941a185690ad6384c19d83850616347a000cdaf0036383c0d888d90686056c0fc80011c4a54ac11287f50e521f14012804c80031cec70186470036236426e86211c3e187c0b387f50f8a376c000472983620d0c0ad81610fe61fbc41b881d06ce0abc184822d0e512cc600d88d9036205843fa87c50e76380c3638ae71c4e203c6e14ae7804e02440274303829605141818b528e771cec46cc2ef1c2d1cee39d830d1c2614cc1848ae68e77385c46c87f3106e067c297853508661cec1b38dd901d20332596c67d25011cee219873a91b3067c46c861f0c32387c26e8e2491b323640b180231c3e137457acadb1c2d2ba6015824d02f12b9e29a82d495cb14c429a950e95c72b6c6fd82211bc12b6e114821d1c492b662ae948e9577452c40087cf00f12ade2fb85f90d612a1e29785c49147004c04344f98ba6159c27c85c489e3228c54384f11ee20bdc7d5497f92fe3a448094ab58022021a4bfd0ef12fd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x300e8ac8225200d2ffe28d94a285ff0bc417f939297f7141c0324851808a52722d4c14307a116362d4858c8b4f1434428458d8b4e4daa025c58d00961e2227cc03b09f2022a250c4a112552fe60d1906097e73c0481281bb23312fbe84e82431e912fa61a98be917dd1e665f9879f0f32335a5f9ccd50f26334a49bc93723b12fbe6038c050f2230225f4c79f0f2630625d0cbad2206085c85c4b9d9ed60bfc7f8412f825e2e8410e8b9c97432e8480d4be38bf633ba5f0d25717ab490c3b04bad843a088c17d8f80974b42dc11f8f3a974304bc10c8fe8973b42c410b90fa89ff521c27f94dd220913fe84d82191fe511ce22c845b09fe0192100c20108e62e7410c82271fb12e767f682211f9111ce1008473045242425cac7d9295a1d725bcc39b2afa1d725b9c61f1f452dc65b89007213a085c8764b7196e242141118fcc96e3087410c8fe296db1d04385875a908f1ecc4234b47968e52245b983df178d2dae11c904c969b000473a824b1b9d2d1ea448ba0962f4ce458b4b3f8b2a2cc20c1c0dd118a060c59ed4c1067e02bc9814b31a41e490c44e4b2d8cfa4bd2337cb830cdd2c460de900e960f07f41ef8f8495eb2e441094add8d521c7c469417182e24aea3a3d373093d1bc63a386f10f152b6e3cd8bd49567150c94d80cc8d731ae41a94aab8c024aaa51dc3a725e60eb24cfc5872709042e0858c170f2a207c60d410b903e1ae206dc0db021525be4b781b7037a3faa4b7d0f10366403249ecbf317f62ffc5a5477389fe140434a806d23e61dca482c5a31a4923661bb8b3f020922be0549326915b349c5ca83c3174521065558841115a052409d8bac915b2aac0a38840841f51bc9cf820e8a7f1c0c92a8bd10a7d0bae17588ad21d20b747f848ad85ee0b847f042eba1ea3f8c17590e290832aac420814b027a27ea420ca77104b04fc4f9477f84ee00bc27b808a8593013416492248cd718540dd91cc8c4b17542e986b4895f22b441243f584ce0fd427b808d01520ad2251c62509450fd61fa87e88947128c33443f58152099c32083f50c4a19ac04684fb0cd212bc0f58443087e23f4a3684dd173e507c49e475982762b5a21ac03725310fd642083f5086a17743ac4435886a13ec26f475987ea099c3f480a9156a10fc3ac8841086a13f42e986410cfa0cc435881df03d61dfc1fe83f7097a157496a812105a23dd43cd8c9287eb1fa422180a9087e1d6424388410bb2190413383f522d246444578ffd0662433c0ef9039043a5642457d1c5261e41ec92f94c32072021c7898229033e0bbc01280f514750fd621a84fb09be099c42087e901522ad42218759086a13f42e986410cfa0cc435881df03d61dfc1fe83f7097a157496a812105a23df41fa48ad8f361e8465d475984ce190433485f90d621dfc95187589083099c3f484430bce13ba412ccb90f3a334a3f4c267056910d6320937104ce1ad43bf84348b3b0194359859d0d5d1d96100829487173bcc765838b1dc51d263a38749107a2c42394cd490e522de239dc4f1248225fa383d17b0e0e4502394c3d907ba3212383c38b21751a868a0941321c910c60c5833e86930d24218469b878645ea34cc2bd160d198e6af91388c6f090c12590708c3b14d4a5b4611a37a0192269c52109964d42218c2bd2251109e205937c877709cc106438597f2304c1f38b4686df37b40da8e5e861b0da40d8c8370ffd06960f881a5140103ce193827923410146326827b0331000670b85bd0b7614cc29a81b1075a0ebc16a831f07e2014470780011bc2495c712836f00a2383c70a84310a5e14d46d7830b019a376407982f115dd0c2e2b5855d021906c6299853505ae06c40008de10ad215ac185833d077607360e6925a861700046f092571c4a01441858e0e836314cc29a82d71c26385c0008de10a5e06c417390471c5506c6299853505ae384c0008de124ae38940288e0f03623854185c30b0583078c92d41b1870a36bc0008de100a2383c0de81b124b60b020d8ce1700a2383c0008de124ae389411383bb039a380c18681b08777014470780011bc2495c1858e24870b014470780011bc2495c712836fa6b20c2e3698e228583388c02180011bc2159c2ae86311c3e130424b8bee83630b6c61840518002378492181b10002378471582c10336071c0ed81df1c06385471186110e56483c71186391b5e00a42b3855d1c3e130400e84970cc622b445792750f8a05fc02883491a0d0b06000816b1bc106c60008b051bc1056e2de812282671fd497692888003000470a81330582073c70181e91c460dbc6d7815b0c3a006c185838502ce1fb493a8891045a06c415a438585fa385a1b7c1b10266000470a833b83ce0ae2185c19b058306c415c8132847b03f406641b182b61bf409980011c2a16ec222875a82b738ac0ad8629031b14cc297870e82b72bd40ad41618a6614bc546415b9c5604cc0008e15052a38b42228e250c3214cc297870f0c4618b40758e2302b6387c0118e230266000470a82951c5a111407685670aba28048e681e7039e1fd46d784c11c061f1424b802918da052c028415b800238542de819b03760e046008dae8267383c0998e23036a385c111852f000238545008045086e03b2099ce1704460a5471680011c2a14cc29781331c06067450081ed008a36bc076801b084e) (ReplayFast.packedGroup 6 0xc4c0cd8ca903423c042508f5f005601a444f880d017222948c340b9804602e2250c26b005e5124720808b096247da189d25f204a3af485d821f0c3219041898f5f0be21fb43b681651e02461c0f588a48627497c8128313232212a48af84a11e0207ac50044a1803641243fa87c5094112a60f48a00894300a424ac09d224d0c4e135925f204a190426c84f7230e1acc45385f91bb5081605f806b04ca074c15940bfa34602fc189806b24be0812189c3132331122e30a84db09ba46448c38023197508168d18205233202fc189c4db0d8a4642102d025017e468c0358621263a41cc102958909b613748c8918709163c0433681eb25f208e415985510aae3d7c27185e70625122e30f8023034200a4248959321d510663ec83158e8a046496a4313981e1474507423985660ae42ab843f0511081605f81699cda39c410240b990b6491c0a984510c3e24ac00781690a6e029405c823d1f59081633a87d8817f468c8cf806b017e497c66040bfa04a10648d1919f198202fc92f806a817f467c8d1806b017e3c0410286bf232108160f594b0817f409430c91a300d6081485d80bf20e6562401481a10c76258c0be40bfa61e3d7c98888110f7202fa102c61900d639b4738820520e606848248a010fda07a493a915f244a2324116917b040f55c41cf820c840b01ac0e98259140208349ae81b722be0c9c19093ce80d708e48c8806b096a4662035c207047246448828ccf204a0814189867d1cda39c4310864100d613fc94e84d70fb20e7c3a2859d0eb647fc8f5406b80d608141899105062a41cc0ce864109ba461c453848729b10c5632086210cfa07644218009101e47fc1964313895208e626d8205998e0814103d35900d508168cf9105198a467c882806b09b2461c66490250046467c88282250caa058c839819d0f76229c25087ed0afe49d436091a3040e081485d42078a12010c7358e6f0efe3d7c11c802b2b0a32cc0bc863d093e219c4418315062645ec4cc914080d7081c92b806a865b09ec2ce4207a33e01ac88292a71991081633c86170fee1ee4347406b9e0201ac88290250366006c26d84dd2322461c04f861f0922229c23184ff10be1f1c573804f1ebe00a4445907280d744148cf8cc5220a467c8128619044a3c0400d81b30f761b048d187ef103a1fd497687ed0f92496493a8e6b1cde142426c918708c624ac2438495091614dc1028f5f0122009c10390bb065a48f4839822d04ea56140bc82af22f618f418a83cd0ab601dc03e887700d61392102d025220a089478081b31402006c3dd87ed24b249d494e84f7132642ec293907303de19e42ec8029045e011410284ad02f203b413f869a895346442549104999f1b7c8cc44b58dbe4412254c6cd23450cae2d58063095212d41954ccd833605aa665d417172933263699198998f467c8cc86d32209331636c919099831aec8cc4cbf8d76468a65ec62b284d32ee24784628aab3c048128bf3034218842aa907299731b448c84ae9861e2ba265bc30f265532c60ee81df196121b6a35886c996718fc016817c996355648cc461b8e7e186a1ebcd731a960f5c66a4caf93a201d44ee4cad93ea196c4fe400b80161712655c3c913e132a68af90250aa206dc43d8f008833505c8cf8b950831329e8fc875f295a0802652c4cd248a5574604431986320032183c15d06ba0c1a46ec72311b9328e80f82dd2275327e120908690fb01bc43e4c9d8d3e1a7465b4c9b8996562a2c6c7130d3a326c237858c99371c4c2e6865b10ea11bc9c14c9987fe1f6c0428d38814701b40514c978882110c87644318e4610c264ac70d2a2d324e38993ad24ee2fb2647d0b322ea090483648398e5643f2153c83911990a461538a3d052e0a4450947bd8702203c19f44d3956e134a3b8c3cf0ee10cbe286865b065d0d363ce8bed0f7a0d32646c35125c2536a419c29913620f4c96e46e78b22115c0328991113a1d5c419432f8d3a1b9c45c887110360cba053c141153d015639e8054804300840534c85990a53aa232c61308c905c63d181708cd7006c33549b3803a26ca0c8c03903212ac61358ab08813166cad6411f8812047a645c1192ac1310e0329208983b1e3c621461b8ba6307202ac3db00a9029e30d80a6917f163c45f497d80d225f2643c0bb2a1532161a8835b148526a690789a8977b55a45ba80731779109e5dd84268d4b1e5c54b43398d4a0ce25fdc5d30e4653a23a4c45908b62fea0bac74902e931e6156829914811296252806281cf039c0c4833c907b20f4469454d8a5e1532213c11d084d31de37d883c842b08543b24c718a020192153c2a7052e2f92637d1892036068c8354c6987a61e5c14c8559068a4b7262dc26d03dd314e29092f8989f020ca844c33810a4fda613c4112b4920e64158839184d2c5e8f782d4898f105c2638b1300ca2c5a263c417098e02142bb813698631cfc3c548c79e82231c843483d8d5a019441e4c29836e3f92613c317045e0e3a612cd591aba35642868d6487970f2c71c404b8a1a012a60dc55d17b50ce6039833891b704742e887a3081e236c8fd85630ad21c7c4199296934749d444847e7810a47fa2e5c5cb0e2a0d5c32d850d228a11bc46689a310e21f9a60cc51b10ea4b4c2c780472661304e0ce901a981316fc2e083aa8ee7044c39e83e10ee5)) (q (ReplayFast.packedGroup 6 0x27c03583fd0d020a5405f887b04ca19b457382b3007e222c0cd81d309b2009c44f8ba5003a125c68d885f0f8e17d205fc06b013e0ff4307930f0e9202fa340c2b9056a074c132860e8cdb139c78592be8c871bcc91581228c1f06548c986bd23290ff604f83fd0566066c0358295199607943ae87430e821d846b787b90c86227c3078639198e1b0c36784d9203e42d48cd8ba5156e56c4011888b246a1fec42c8d8b08cd190e04f83fd05661d743a185b50b76332c3a0941f0ec235bc3dc806b052a07ac6798ae70d06331c36a868123d6532c63186430526159433681228dab222c30c808f199d1a0e3208cd28d03147c332806525b119b698594c887fb1ee404f82b100d60a5466581e507fa227c36186cf203e466c0d1826902150ff604f806b0f7235bc3ae8743198e0ac42da85bb19960a546798d5b0ce246aca58923b0c8655542538ae719762eec3b6866d1991065636186cf233500fe65c86d5261e074c341864d101e4cdc0ca83fd0e4200fc3c285bf0d02368266bcfb522a9335698d805e99a735bc3ae86810d611a0e32086b50d622adc341933b24fd334684e9159043e401a5f9cbf31ded333e51f879b14793326047888a998f32e436a86411ab60ac43584cc5a0d642c4122918c85270a4c9824cc185ee463a65eccbd1a26418265eccbd034244ac8034cbd9d5a067c7744cbb99621af480f906f03423bea658d0712042068477e46d599621b5436d9192997332e48c686bd231532e636486d523351ee63dc806a9963462c36791889953132c7ff485b9d96216c77e48a78bae2102413c827114e455c0cf901c98c3131c4204bf3a03606848354befa042087c85b4bdf8072022a5d2c479230129365d2917f09323bd2123c24714992e9624784911df12e4e5f7906096d73d5c0d18f268c1f183c30a901e913f227c8c94b43a312406c0dd8ef6848f091c79982411e75091e126824720992b9e7568efb043e3b2a16fcab11fee0b7c7b84ab185ba0bd47c74a4d9ea2419c12190ac914f229c4134215842a462a50aca15203a3ab40e19006942b28540db81b91df128568ab81bb1dd1266e8ca90b304963d5a4ccc08f012e00124b1d0ad202e087c8bb48a7835a068c80348a58ac656ca0f2c1e520dd227e80e821f2165222e7ac88799e4e087c79d485b848a3afa124c85b049241c412090b690b742b48bc824520cd210e2cd8840904f41b47df81b920c10926127824920991d962ee84ee8c6f41ac75f80931e65186630c9071209a092c79946198c3218dc1228f5a8c3342dc1288f3a88f3406410f90ae842b42c410f901a83cb3efc10f904c82d309d40ba409f88f201ac0b4809f0c32027c3ae87410ec235bc87f81e50d9e43f204fc7b90eca027c10a45eb83423b622a5c5eb23d6152a36bc09d1db10856a0b82148cd7024c7a042158eca1a1410a447982d201ac33586190ec235bc3ae87410cd61b5c0f2c62f0d0219040f181e527b61abc8f5845708f2113c6c4466b8cd633cc36b466ba82e1d943ae8681042a09d43a08d6f0ec2113433541a9904e06740d4901c904f3efc0da906c8f331e649d74815a26e406c1748fa48daf1b5c36e9192902335a45d442938bae0a4a406cbbb242d04e65dd81388feb30140a18b42845f1fd479d822f1e651fde13f844c8feb08cc5b5409f84ea113204cc09f1dee026474c47c983e21934ad047bb8ad216ec3c147b99ade36223bfc413292116ae2d5844e8edb285450b879114251a6e7b78d888d1f4a6c2f280668cd719ac387466d806e0222335c5431b1118f604d8b928c3349c43b04235974a08d41198f5a8be31fc4510459d844a464a195c033065515fe2bf8ead038240722bfc1b503663be22adc26d1335155641381b3033a3afa2a8c0a1231512d60ea844e895308ec875448b8f06193c0cc444984de541a04fc09f01223d5205fc647017d0c4e26294ac840b44ec1748fa882d301ac0b490ff0d7a44020b4c6d70d96466a05fccf31a4502e61fd844880d702e405f862b00d6066c0b7406b80d602e405f8cbd1e02137492f9273230e46640e381db1962184c00e8d1b20e6457c42b92ed10be00a431c8814817f02fc03580b9204a05a40cd82051e0221ec83981a328624662102d0250cfa010c0d08bf30aaa41cc320930f23fe31820b4c0b9017e01ac1898f01040a05a485d887b20e6409426b84a91ebe12d48cc8639091621e491a44b58cfa188432081eb057219b4159946f0a021aba254d02509ba461c30f80231cda39c413594c311760acc785811503d6079c3df92d523322934225848b08064bb455587f51b3e059c3aa8e9a8627409405c831320e608148c88029003613748c3861f0922118c42f87c7013a013a0b4c16901710c4e812801b017e02e433e806b04ca193421286b1099608147ff81950332074c0e782032332457c24592ed0fea256c37782f505ba46947d688b52281081626d80b9817e01ac8cf80b9233208148128313160a3c02189c205204a0c4c8398cb91d7a42ec26c91870dea090c7af84a184d613dc55895b1056a022c0718bde862709940e382b2840b3af485d821f040a3c0443d9073034621ec83986391d7a42ec10f867925623d7c135802f011613dc65c42058cd61fd49768d1b230e1b4426c9190817302fc035820520e619048cf925f204a3af485d8679043e) (q (ReplayFast.packedGroup 6 0x3d5c11990b2827312bc096c3b90469040e32686ad06590306060820f007e49cc46340c1841e04e409688bb007e04e4081820f025a136c39f85d50cfa03040f584dd056a09a43c285630aee15a42b984bb0eb618a496a8d6b024252f403040c1807e04e4081820f025a136c75e873f0cfa137415a822d0d5a1aa413483f50f0a158c2b987210472130c3ad862901820e9c0d48c250db6198a096c1390c3204b43208248825b040c39f85d5007e495c14a84ef0772141496a812d03e613f408a94c2825b040c2ea873f007e0a5409c867d041e495c27783b90a0a4b5435984fd29b212bc1fa829b20b2421c12090f70f0210d4096884325fd13be01f82950d2604e4081873f24ae175435681690a0a4b542ed81f309de00bc61544ef807e04e4107810324ae176c349816909de0a022edc03f0206175439f8295027219f492b869302d2141496a86ad0bb609fc3c28d6b1855176e081803f0272083c34981690502105c42094d907ea017404c41698d5a01940b444fd841e22da277c1f103e61ab420b884100ae03f46218122884b045c2e243f587ea1e6cab643f594ee1e74549420f841e13f4159820f007e040c40f939f116610fcab784fd0d1a15541fa81f52986136c4a08425172656a439693d300ae17c2212c43f03ea333c27781490bb6050c02e8a9c87eb083c14a803f0206207c9cf88b302721e0421f956f09fa17540f58641084a536426d91ff010e0fd421a91d125964c6c2c187e527a607f43cd8ecb216202744f045db8516333c27781430bb62dd44b98b6e841f083c30c803f0c4a04e2107c619020600fc09c867d0e7e55bc9cf8bd3041e0a543ad8555025e113c1bb848d2582160c2ee94010dc24b3a312d4310491186626d803e89fb51bc081409989b60262081c103007e04e433e8d890c32192c3408625165a1ad435884fd0c0619242278377008a495c29781f3005e01842c982928d03192c30c8d890fee04e2325c6190c9600fc26d82488c97192c30c8d890d02040a325c6190c6f18f425c46199b12040c09c82b1156e05cc09c81031b120ac401f86b50cfa1ac432586190c062aac55b863703ce00bca6180170f7e02bca33870f12fe1a869fe8d1d0f2a346231bc13902063624158803f165a1ad4997867d0d62192c30c95b11ffa07d421f8c8f0db641ac858824122e518662659402850b462477b849722f9092612486e10db643f2124d0fb0dba46220d4c4dd09b645f477b82850c6d040e01f813928621ae408192730351040e35c943109720acc13592730206025c26d8c6e845f04c4420422b88b2116c6384139827200fc1179269045609cc1dc422b827200fc3a48248827304e430c8555007e08bc6c4822b05620ee2115c03f0272136c35c84ab18dd04e601f9257007e08bc09c94191b1104e66c486a1007e08bc7fe8749007e0a547fe828b03f61a343ec8e0d0456204c08c8805027207ac14580430caa1ae42258343038a4b340ae80fd27fa4f32350cd890d921a8401f46c9807e08bc6c483b909b60ac457b86b88d43506411746198c32440436190fc8c331b2c36e91948aab495c01f4473966e2cd2117c03f24ae08bc01f84db08e6092646886910d26498a117c22f04924cbc445829b09732e945b5422f9b12092414183ff07e608bc63384b9008a0ddc2468b6d05a64f4c2c186a10f1e1e6c15e8d4a897336242278249849200fc15a86190972135c26d956f110112e6124803f056a186426d84dd24d208bc0cd843f0aaa12e230cc249007e186426d932f08e633142ee8b6b013a216c3db94c3005e30d43df87f100c118661248619265d155630c87648973186490a906b203642c48c68f5522fa455431d867b229600ac03484510046187c3fd8fa324ce22243d782dd04121bac052913707060b5a124c24904ce49a411782b11b1112ae36d86c923290a1637a918884930a2411782b11b12105c1588d89007e23442bb85630e7e1eec2ea82b125aa0484a5e8840847307ac25e94d8845f12ac11c88c7007e0a1425c822f0492222c25c85550806021c046803b2a79155614d876c8a0b37b471a821700010a16463823909560a0c142806d045a02a420083f907e61db41a9893d02861e445a744b997ca1e6c5f344ab8472231c085c10b0d7108e611c83fd0352231c01f85ab095606a41fe8db3066252c425c86450aaa2b946e58e351cce14144e144aba696390425544b9866219c425c8b828ecb1d942254bd58f36555a5d2c7950f362a5a11cc03f0566231ca3782b309b62bdc11c855719ae17745b580971e663c9c0cf8f4896d734845494af797e61b2465844ab850a0a0c1ff934b2892525404484ab17721704600844e918f02fc15c869b035122de11784ae9117416484382452201155687d8c1320d506a60d490591b2243f21fec3fd0aaa4162081cb6b1e6502fe05f879d0f42305a07dc03301f60dcc08194d0846b08d446347b980661ee402f457f8afe3f9476c81bb21f919ae0eb844e813302643358ed88f730dcc99646d58e42064a35ec5772a751a0e23492328d0307b4227466d9a320d5c57b463d8c7a3142335c66b21f518f631e808f1e8117d604e918a8bd700c445b422f845e343a1fec5550bd63f92085c10b08020aca05fcc050f36301a04fd4850a4d00fe5ea806b013e0ff401f82591d7a0acc0e9860e807f) (ReplayFast.packedGroup 6 0x2e0c2a48b3f018e1d143a88b950402368c14a8a01207e44740ce907e818f14bc2ca80dd0e4615e42418603002e031c2a384d5084922ce297859501ba1c8c2bc84830c06228e26e8bd70a8d22362da8e070eb91a6e34d911122321afc88d469b8d361b44362911e8d371a6c88946d991ee1b3436c91c68dbf1b1c36f91c291170884790418387f2060a438c28f0d3e07f47e583df2515014e288805290db09741594869aae20e8c56c485b841a0802421d5712422171241fcc0321d91a9e100820d042652b435394de906751d419e481381ba2cf419b474f927e005a382c757102d19b63368ce085a74b0477282d2865f3e34178c32f05e20b6c7b645dd8e821cea239c473097204ec382874e87cb0f942ee46318c6249c440b45db8b1e176a407c51f19350b9e17390e2900b18445f547f98d6a3d0a3fbc5990efe1fc23f2c11907591f7e054947a8f9325fc97e84f08f77016ca45477f80ae39121f2c7bb13d60f943bf45dd94c227fc1f18a4087af0f5c1ed83df1941003671d8e3900190d561aa81770ab20f942ee87df11cd10262048670868f0d1c18b47bb87ce1dfa3dccb1507a11ed696b927318291e6e15e87190f351ec697e87f905a11ebe6b8878f1ae51e6ea02831a846b1e6c11a479989d646622d5c78f0b551e2627591408f0b050c5c34781899e2a32239cbd508e51dfe51883e913dd18ce26c86328edb405c17491328ecb1bf4743474f978a1e3c5e3474991462652396cdb917ea197c68347058f2a1e6c5e446e18022018a359c2ab0d651b2604186c88dbb325c8af46d580921e22364c48113791ae63ca8cfe8d673c1c28b865f1c611aa69438e5a8d371aec88a468186ae299a335c7950f3635d2331cb9509fd193e2978bda846b145c4c24187881e1ed411a95aa81e71e3c07940c1830e03021cac35f07290cae0ea832a8c9b108c436464b8f364b7a31bc79710650d5e3ca870483530d5c0d4428595d60a12212c53508490cbe1778ab085db1e3c197402185da00820c1c375030514fe2c0853e8c4b021403293388c331d3c62e45dd87ca324a004c009220913ae3c6800884ab095444684ea8b5b16b488b40ad81b202b22edc36523e916ae32e8e188b434ee45ab457f882a4ca22bbc415134115560a389f48a0b051c57c44fd828e2c9a277c147154d139690f8b1689872c743ce8797167112be433886910e221fc25744b59afe1e3c6be44af895e13920e5cb97039512be2d0853c88cb119403044ab80463e8a245c0dd06ea0422232c031006a487221ac4350026018221ac061005e20321cac58f0e26321c381890486df238c52b427d84fa276219aca35286a295a196c5cd12650a163d891d884fb291c1af8a7884f704ec5d742798bf22f2a130ca5709da291a12bc73d0729072e0e592211a6509260608a7a847329e41e88703148d030606089f2839724c40e54235a53a235a101c58b04ad072e5cc8b8c83531c54986418787aa32aa0afc51b008e001415a8edc8273051c57d412d828e2a1205fc13d017d042e09e814713e1040e08189ed028e2a7a081c13d0282274a07dc94b07a103ce1e4943c81830f8453140bf828e27fa05cd43923b5026604c814702822ab204cc9e3027a27f2035c499244d0146004806a807f06c41b340098182014401f800904c60ad201fc00900a2030413182b30012014406082630072073c01f808707f6112a01fc0510182002401f826300724afc0cc86512a7a2f7a028c0c10132002440780510492362422780f308990266060800900a202640ea844f0072362439f80b92985026602880c1001200e404380991b121cfc05cc15f017d02660608051001200e42aa808701720dc40cc8651011600fcab780992a7902e605c94c6817f4afc24540b1949a0a1204cc67d12a9014600480c104fa09e413d80c1001209e422640098182014400481d101620aca004c0c100a202c401f80990012193412480bf0f72113a05fc12d0f310266058803f013204e402884b50181026602880c103aa072c0ec80b1007e19f432687c90d622f4c10188c307ea12bc1dc80bf052a0a6c5b88f41210e1cb403781fd17450146058805105660262028c0b1018200fc04c81d300a21d2426d80fb11a2193c27740fb877208e4997405180a20ad204cc09901f618f41fa4099816200fc1dc82350132333a07dc0b1007e0304028c67d0c9a1acc3588bd3103e014426d8ca8817f06a487e40b1817e0cb406080bf04ca1d2413084350562040c06094752742166c01f84dd09b612ec2b3856d0ca202c407d91e9107e2f72081c0bf056203041328435007e49cc08584db066902fe0818187007e362493980be830f040c21a80c1007e51bc35c84ab006649cc02f84c328ea16ac2cd818701f64ec4a68418786de38d2081c0c1030e00fc2328d8902061d2446884ef8e3647a2081cd890e7e19f48f6810288cb030425a803f08ca51bc31b44c39cc238dc0da8dee895749cc2bf4435886a00fc19980c0886b10d406081d903a600fc232c09907e910d606081d30cd50cd62558b42865b0304132826104f749a46c440bf8baa0304a37873f066a09ec3dd877f11a202fc34d85630afe00cca68427b8e7e51bc060803f0cfa09ec081878519e602fc390934f0afd092636a88d08473266c25586c3231908ce6bf87911af9083e00e84648353)))) (q (q (ReplayFast.packedGroup 6 0x15f42e3829516b627a428e85df112e21fc19e8f0b16c63c2c037837301ba166c08480b715fe2d4a040c12b010201bc14a80eb02860aaa075c327031e2264443812b052a03ac5b1433d82922a6a193c8050101063e14a806f0b5e04ac040818f00de0a54155d2cd143602dc58a8a2a831f1474037412b943a0204037812b158a50bc155412b864e2872051c73d0e320354089884b0ee50206037857d0b8e0a540408c41143a14740a185df16aa225408a881b1f96307c054818e810302044af806f0afa171c14a8a1f0a3a177c44a881b0ab2050c5ab87df0f7d020638c804900de15f42e3829507b62c2428e8511052a4b2447586a311f2289451191ff00da04ac4f487bf01021fc44e784ed1435012619e8a010146012403785c7052a3c1c44a881b0a6e0e442ac92c91842287c42880a9068d0e460378295143a31040a18fcb16aa307c0548850867b028c024806f0b8e0a54783889b117a226496985170afa197c19e8a1d27561acc36a8143183e1a546228c9916a90cf603785c7052a3c1c44c8887112a206c2be8bed25923162155c14316a9063eac087db00da0d5c62240a3809201bc2e382951e0e226c45e889710fe225440d85170afa4b3405b853b0a7a118422f86fd23f21a3405183f3031e156434f86e31895028e08c806f0dfa47e426d92cd0e8a145c21183ab09ae558caa48df71cba0bf41df404980de171c14a8f07112e21fc2be853701460fc402492cd14ea0cf405b837301ba14f437e82b30e3a18443a288dd2a49012602480a300de171c14a8f07113622f429b80451e1e0a2c158948d00de1a7c3258d088093028c03785c7052a3c1c785889b117a145c243853713d2012450080451e1e0ac45a88f872755028e785806f0b8e0a5478388950a6e0e441de8b5107f201244288a00809327a403785c7052a3c1c45087d311324b4c28b857d0556197c36a86b300922d7434a849f08da132c0518506877b01bc2e382951e0e225440d83bd028651f451543bda77201ba1c8c81b00de0a547e585a0868f050c5ab433d94d229d2193c14900dd0a6e6a0806e81d7252c5a9406f81d601ba118c6ab18a5060e58986252b0102162768a1e80df28a461d806f030602141938b1b15a24f84256829b26263124076823118ae0a541d88345087a2134427882b110e31fc14a91e51296154ca398176864f01bc076823118ae0f0c6248183262602120c1c06f064e03b2042c06f01da0c9c08a8231030601bc4b48b1b15a24dd406c932700da106c03f80850fe231d463f8c3b190208c462b82950306312496488e910ee01bc076929f0e6216b463641838462315c03780ed19020f2414a818316c204546138c7f095a50a419e829b11da214c21e83b11875060e82b806f80de2b440c18f0b1a2d060e61d8c4900de2b441188c57052a13b4640956f1a2d01be1188c57052a01bc5b084c91e16566c61d81771892320496488e7110e252c63f406f852a08c463f8c3b18ae01bc624958d17a605dc64083e10b121c4c473888724aa0d7450093b7030631b45ff84ac80df08c462b829501aa34d462f806f190251bc2564231868e2b441c8942f16c20ef4624823107820fcc1fb84ad190201bc61d8719285e2d8406a950102ee0a549668c7f016e1c0c1a5894b24f223342d287e2846350bc5b0950102ee30ec06a8119052a4e7c3a28c7f046232041d5834b12960f9c5f843bd868e2b441c8942f16c229a41f8837301ba30ec38e843111ba0ac450083f1023225a43a2952518fe0eb41de835d0cba09747a5443187e20dcc534811912d21d141d683ab056621a43bf85f0872303b419380ed068e2b444b48295080e4dd43e88c490bde12b46408c7f06a24b342648c3b016e03140bb95671a8e160438185a3130231d21a3cb1b12d22fac68b433d86b630ea193c14116c10c660cf906c84af0f8412b8588858b17b426c942c82ef05dc0758c7a82ef0b140bb85a916be50bc42a8ace82ef31541e8817702922b3a0bbc177058b259407641778b522d7c99483c101b20a5478589df2b36311c63e8c3925920af447388e91b6e21dc1628c6b063228040bb834686330114a8942c592ce16a45af83d12b3631f44ef8339268a31ca0dac4b3179e267a0d2c28b0dbe1b620c7c0a9093656420c5c227043642cc85c872b2139046e3c3811b208a08847ef411b843a08a486e40c79e923d5c3958f5c801b53f408d80c70572003208dc0c70e46180406e859506e6062c08d883312c1062e1b980c70b2a1c8ca4f411b952214e2063c7230c0203741ba818b08620cf40638a911675031e1ba872301ba062c19e86010b2a031c1c892410915031e15a800d8e4617fc06e85950a5e2cfc00680c7067e0cf408d8b830af20694241818f0732084a0c7c6030b2a228c100411b8e4603742978595018e0cf419f8bfb0ba21754702811b052a28040d2866527ae149c746958d0f55046e6fe8de307321f62063c723058a063c0c58319140237f41dc8de2801b2cfc39180dd0b2a14bc1b98375018e0b140c78647064e0c842da85b70756046c6f8800d1cb239cc0da8a00818f0dd41b98b3f0b2a031c446847b0e0a36b46ea80fd0962151a382cb3f06e60dd406385d50ba228045f487ab1c9511ee2ea85d1167e11ec5008be91c961374382447b8ce23752063c8b306ea14bc2ca80dd08f6) (ReplayFast.packedGroup 6 0xb1c1618a9e860706dc76942ff9bea37dc2e242f18f260ec41ad92dd28510bae56c85e285bf0cbc16f42018402012216cc4eb0e0d0666009819900722032153c013161d08ae009801683ef22d4936924083df36548cc411184022bd465340ed83ee4a9c0f74065836a405436e821d2155015696488e510760f6c0da83b5057a00541c7811103fa22ba00ac3b500a9004e00982d90bb203b422b822a80270b6415380ed08ae39fc009833d125d004e9ff80ed08ae39fc308838900ca181c00a84590c0617f400981b5010a3c2c747817303320ebc35880610cd254f4100811b088a07d415942d9854e03b422b8e7f0c220e2416c93ff05d6271c49a89971306262c4d242d9854e0b644a7831113490b6637380ec854f0b641538147027a23d448d82eb81da115c2c889ab12d50b6615380ed08ae39fc3738934854f03b422b8e7f135d08ae73f831682df1cac89040ed81da08ac0b78065054e243409d892f05571484a7842a781da08ac0a080650a4204f4a7888f081db05bc30880ed07220e2400a801312a2251c4a6894312a650a42c088e7110e03ac3a7422b82de03b4178816f06fa03b4153416f8c2203b41c885fd0e9208ac4c889150a120b640b7885107820c440768391071225444a6894312a6253c2e382aa85b301941c4839101da004c00a86111d1e08ac48a851f0a1226440da820106060c444a8894d129e24ec4a49533127d08ae07683910e9208ac07683910712004c00a86110e9201940da85d308b61824298845909b62ee416c86630ea61d5c2e2812110a20b5c3da83110e9d0b66032845b01da0e443a4845909b62ee4428927281db0e441c480ed07a2247c49186111212049416c858911ce221c2c08713075e244432d872f0e06240216cc3c907b6261c486419387a65072076d3f900ca03b44c885210ea6179a076c5fd0c0601941c883af0cd2004c00a86111d1e01241c4845901da265c4e38d6d135a0a9428d81930f56269417f911d07924e9c13491ac8327271c4cb89c5022a019478587db11fa0f5c45440ed8722019400980150c223a3c02481150712181c22c860303261f6c35880ed2a7a0ce416c8149077a24b216cd3f90ea2182400a86111e160b642fe9329016a05cc221844105d50ef64ca806d11fa21c449c4339a80e046a0c9c391002600543088e8f07121eac0a6898f0672064c17fc04905fe23f415a947e875f01943038603186a1f9c35843918e7e01942e9853108b617149ff8391090a004c153837d1f9d0e46aa3957e8713180c30485fd0c0e3514032878d28650d1e1a38437087645621a3d0ff086643ca19ec14912190ce6486899d125d0c9e1148ff2862f508447a8475124908ae032845909b654f4135822a86070ac43a442f191ea0bc44a342ff854a0a8c48642a7854e23d4178c14d129d0a9e4dd8978852b10e42754193802a18949ba417782ee438c21b912882ef10ec21990e481db23f440c828f036901be26d85e8809301bc0da80ed029a28ac03781b501da05340c98049145a0bfc99484171432105450e840f143e0f0408a85d705e20a542c3873f053605dc065859524450a6e1a282bd07621c0c4a582a7191906d60c982f1009201bc14a8f0b036a28b4626814915aa13240bb8c8314fe2c520dad56f032701240378193028a050c0768a2d036a4e7c50f41b580de064c0a18a2b009228b40a280ed05e20a549c68bd30dfa06d450e419385360bc4024806f0bb20a544f48b6516c60534076830316aa0d2c18b8b57057a1e94a378b7905a6564489883771402064c1c4431780de27a40a680ed00924e7c5b2430380de27a40a680ed00922f4c5b242f194360bc40768049187e01bc0a1814916a6566c56142f1860601ba0c7c74b0232175463283af081a0ea20acc8cb0be104ae0aa8159062d021608a87db00ca1cd2024c06f0092052409f818f01da0a544f488f9143604544118beb010a2872024c12b00de395402442ab8b0e20b2024c12b1536273c095818f01da04544118ac5052a249c024817717d62b1c96488e7110e2b0c03782ab1596151437e899f15a50aae0248177031e03b4095811510462b1414a892717d62b1c96487bf019223a443b873515820ce45668d47101904ae0c780ed009205dc03782950b2a39fc06584c92b1a540422b812b02862d545ab92c911ce221ca7e82ab06ee1dfc51042ab96b60a54500930716c504ae0248177031e03b4ac68a1d031e03b402481772a0256340958de701aa287c0898295143e4b244738db70e3201240bb80cb0a922cfc9608a1b057a0154178831a831f01bc0a5814d028a273c095c9e9009213240bb404980de012407682ab031e04ac02480ed00de171c19392cd016e2d4cab38b62864f063c02480ed00de171c19392cd016e559c05a418f831e0c9e515804901da0534037418f831e0124076806f0afa0a54a14814d11ce221c0758a1a85ff03b403782ab829605344e7418f809203b4037814d143d04ae02480ed028a01ba075c71324dd020620288dd0ff9012604080eb009201bc0a18a22810304ac04083730b36037408480b7276e2804075806f19be01bc4df8d08825703ac037813f025603ac040806f0a6e0a54561818f14ea2b1a0c7c7130afa1cf408983e128fa2394473883b10fe221c57f925505fe4e8a095d06301d70204785804900de)) (q (ReplayFast.packedGroup 6 0x23f622288f9a3a216b22a9d477032e1114082830b09ae1d4c36a855f0aa5194632884db09ba12ea2b8c30b021a4b1c4b08571227d065e3d488f881c73e4409b80e3032d23e647c82590886012497d82c691f3098c221958091ef110c40f48f5a14a455c10e92732019227e86c919b043a410243ec75906be2a72039c87d177e01cc5bb43bf877e227a478cf23011e3aa2476c6710b2e475c15c47858f0a346246cc1b91f8a08847dc4729993e43da1f1c3e30442087481443e39fa208a4861439b8eb21ca45bd83e319b10df61cd837c91af48443ae48d18e8a54bc9f448c799f61dce2ec877316f90a86527842305422df2182c28d076607f41824773816a17643b98f968eb328bc3ac8b67016a1efc56b8507015223423acc8c7028232243d48759118d22be10b9257115d231e6488149118d1d6694d875891a3051c64448c7918e2b5c05a8c89028a2d9a463c8c716ce02a415348c7828628ba3b8c7190ee1126e2fc849a81d71e4c07546a983361aa2101c78f0405116e5708cae841f083c02443c9835a32da0c9c79303250bc61e482f086ab1e3c1aa4325864a4f42166c40508b60eac30c82cd08ad230e3798456916f117c2e2403980724a6a2c6c78f0b1922ce65380488b4b1cfc2d244ef89de27d223dc47b0eb901d65de8a8913fa01d451f48b1828e2bca457c001115e08641108e42915f38d410d8e6291530b2c1bd484b90963b6a186c30d02f51cd674c82211d2d0e9e020822a81db10140768735074d228e10992450bf24d42450d06522d61bd48b2489b9dde0884764489599a222547e68229214d225610e8221201d223643f8de51bf6089c6f6487f90fe088c1148e4290ff398c1128e3490d32b8c0008e63043e37b20fcd4e306f607e242dc85b222506be72883bd10d20f5c0d781c31f7921a61eb8e511d5606b4752485590d221fc42a8ea890ff08941138eac90d33b8475b82231df5216e1148fe890af04f44f3485584523b62429c2232061212e1118eb09073088c81742b783d60ada419c67b00d25432416c5632aa505663208158904707840b548198e8a54fa406c27d06b6278a337c6230cdd1ff61bc837b01fa07ca3f8c96f0fe206ec7f147f788ea30bc2ce43418e420d02141c6410c8e0a0a3f8c1c112dd1f9e8d9902d06023ec23f1c6250b511f7e0a589da8fb7118446947d38fa6360428a8a768fa714742888a728f6b2f041e88bab0286361a3d7c25d04b65602051c71901aa239405188e68f0f51cc1e8477382960524523474f94a6291c1ea89ec8e931a1410946ab8e921aac884821921851aae11386aa8e9345dc856821b21ed1cd6165822a8db3047420593e88d370124107844e834b1a6c0d286d30db1126e2ff84cd09351cc632984568e47483c26f471d89d639b2383cc1b29e511b61b98813056606242d640a390ca11b4051407f822a4c9c9ba87bf00fe106a0dac1b5172a136c19c47058826486a373c3cf136d0c16106908681db1014a4940158226005201cd37526523c2ca1784c90882110c05a85ad005e00e4076816b060a1f2203fc07f08e91b8e06582c4875b04649668745075a4fa41dc92c323f11a6626481150bae53c434c86df89a2503a34cd55f255e0ee48fc8b91042118d65d383b31735085e00086350432085c6f646359c6a08746f243058eae0c12088d4f100924b3416284db02210c1657a8200846f419c77991710dea45d2107c1db03c607840e48377008a12341b8920f247214dc4d48be108821b8c10782a71662474c2c98213046e2bb418286df027e1a6211bc237057a160a11bc6e7046e04ec09f8634846f2bf411b8b008dcf2e2c5c782378cb6357a107d0e5226644d4771905d2272083c11b89a310ad1b8e1bb8045091a2f8422082a7076a26a42c146df9ae20a9c4dc46dd85ca3f8236ac12125a91ace8ac872b23251aae11090888c231aac30891188d57086411390d082df05bc35582212a9620e487646aba12a4214395908e8d470acc223466ba352430411091748c230884847460b83564892304c4eb233d181e8c5901b044a43ea12bc11304ad056634284568027004c0ac408180260202301c0130fed109e00984268bfb004ca4045f1802654922f4c0131a8d02b600980ac8527004c14945ad802617c2189c013062516a6009880c8b4b004c64a45a1802623620bac01302e91676009946c8b23004c5dd40d78026035a2c4c0131391047e009811e8aa7004caa8449d8026127229ec0132a0914ee0098f028a63004ca414507802651ea262c013264912b60099466893f004c458449b80264d6a245c013272112160098a2088f7004c96c447580261fc2230c01324c5117e009920888b7004c2624459802647a222bc0130c1510e61a1828b297510c655c8b270cbe2afa1fbc21928bd05be88c816f21e50f6e7538fb903563f321ebc22907ae3bbc0cf8ec487af06dc0d0906487a719ac3d743bf877e40ec10e90d0877f08a41108fd6877b0ef40dc8bf8877b3efc0d690068633455c18c901c875f0ebc80e859d21f90ebe1d78223045244621d7d03b044e3faa1c8c22121150e3e8119043044e3fc21c4cb9d1fc90df642d81b485df0bbc660901a85df0bbc1799036802f004c01b8016867b55347ce8a76862f15a42b792d48623371470e8e771ba1002e30e800a858f160c1da82c3a7f6) (q (ReplayFast.packedGroup 6 0xfe187803f0791038e8b180f51e09031e07a82f31e2a3b14395830f0c720c32038c02123a60842010c443054e1ea401082b1088a01c454c88f9077a145c28d8a1280e3038c01080c70562110c222804901fe1e940b68071035a533c338819f035e0a220b6c86d02d90a2628491fd05120b4604b8129043d067e83a9029033e458a144cf4d1e5e067c79a421f93ee14444fd41ad80e21afc0cb81ad035e3f1c81e902b035619c475c855711f23cc49e9809702520d944e541af84be0efc32086712966555435741ad843e08a40cf907104be41320cbc895032e097c114915a832f225412f901082db155c19940718da201c412f86511129020e24080830a010426084850d0a2e3432084cd050a22340207fc16d0042031c22184450eae1d4c08488f91bf203fc082818186161b5207fc50901ae16b426b88271bf20ac402486e10aae00d428080ff26064b342789479184a1f64168872d11ea366c6af819f1b3903fe26b80ff02421b5418b8533293e473c468897f184a1f643968d5f1c9d042622288f9021105b60b681090042142406382b10886111402495550eae1d4c19894310a8a19140c08cbd058e046426b84dd15b212f20c0c2b1157a0a243ec8cd5259905b601080c70562111402488271bf214249e9865d1ca2019c3ab82c70232206426e855d0ace12ea031c673297e10c2010c18100920ac4031927302da00840638443088a1ea497d818327a62a642c1865d11ea366c18c819f204e0e1c7eb41818562018c0b680210f5e1ea43a993d315321f6426d865d03024b320b6c063056218840b681970562018c3d48021088611143ab92fb099e1cec15382c2832f018c08482b10042110c3ab87530a8a133c3ec8119259a29d4adb4109856219c2010c063018e110c22287570ea6137406b82b124e603a40cb930328ae4b34091810909e20cfc2db859b0f62102426d872d228e3ecc8da8021237d065e1589273032e25fc09088f909ae136c18b8ad905de527c7299548832f0ac447c84db0ce21cb40c0ce811d061b52031c0e300c501c60d6900f03464192031c1970f52097412f82b108861114145878d009256040c081af00860c0c3388063288a027c1a983bd096e01c433986f70ae340cc11491ba80e3050c6078ee700e112de2c58a0f250e1bdc435822920650ef66058a0d02862d12181c8f9153106be0c0819704ba110cac087a9018e0ac422281af018e065c12e83a70f52111415884432b020604181845f090a0ef41edd40f07af52b42e243a78ad6159c29a83a6877b3294057822b035f06bc020c5610aca0102181c55f035f167454c4181832e097412f80c7056208b42218445030206bc1de83192962335a0d7c445088608b415880c7032e097c12e8181009206bc181822922ce4194a5881a3299d0c0e8059011201e52c435d8302835f1114221822d0562031c0cb825f04ba060402481af045206e40cf94cf296241e20d7c44508860ac4063819704be09743d49581035a06bc9e9835d058506be2d6944523a2149c33890328303012465e81af07ae52cc10981811bd6402c6f486de83030e0c21181811f8237746ef86de830306ac7578eb91d2a04a4187863b0056060442383ea8607533c18c8229201906b60d681b91f8a1aec7e341978f52012410a80c70562110c22283db0606065c44a833300ce12dc1df83bd035a2362181c049088a110c063821507b6154c1f18129112a0ac459785fd0b0a08841148fb9061e15c418181ad0dd119460d681b91f8916160248445018e225410a85fd0f1a0ac426c844307b6154c1f18129165e0a2c14486950dca230442e86510606010c43788b91036134473f85ad23a2149c3568585176e197c374d4b1077d16162d78bc3176a1ba42c2865f0b461d1a328cb4b1cfe16bc5a445fd888a110c06383db165e01242a983e3025222541588651203e17f48374651818e0ac422184450ca23efc1878571197a0ef4a5883188ca3012410f904d0bfb067c187857196824bec40943e387c6258a2a9d46110f208a432843db80920ac42ab833307b6041406284c50bfa481c2934333866622521edc2a715310cce65e830387ae222c1ed81ab04423f1210ac215060608841148fd48607433410e9034818f031c071c2b102d5031e063826304b20ac422184450092225419983e301c60efc2a9865102520c0c480888a8607070c18145538092096413182b1043a08a40dc8f3f02522404769830381ea023c4e68b2f13cd038e12c8443018e012419983e3088a22543d482630562191c2a980e327422a642b8821d04520c0a2b8c6510252222c07a857091173a9c1108eb68ca3222ca304333888a09640638049112a1ea413182b108860ccc1df864701c6154c9d08a9915ce06dc07a90171e4e04a42b8c08f1395154e32382590092031c43482b1088a154c96385710abe15942044333888a031c3d4826304ca0ac42218655066616b48e8809f0ded0cce9d08a15032f560454c40c7856249cc0cb826304ca111414584db09ba4fdc19988fd0f4a1d5c06393a128ee166c32840c7942a12fc1a980c71332285c50782ed141923f61998263056249cc0cb8443088a038c47e8a1512121ea454c490991fa11141588571020a0c2c2af89058ea61b5247ed3a111fa51da199c2b1066524069d08553806616b20cbc1970aa6) (ReplayFast.packedGroup 6 0x23cc2e787a92856211469f8bd30bca23bc2848b231242243c06887130cb62caa01cc91908a214ac229891d1a7e0f442c0803912422da451387a711e623bc2f285e70b9e22fc487850910ce2f6201cc919123a34fc1e885810e2a14ac22985cd0f1e00e447980d511062334978942b121e4c244774039923a1e3c69f83d10b0214ac22988050072241c19688ee835b178c420415b8f7608aa066d20f02b614bc29a85670ad6157406681ad00ba544c0f184c0835b14bc29a80cd0ace1574313805908e9067e6ff8e010b89062627f812f0db6369a0bdc3d3076a1a820b6c6d50e8a0b1a093d2cd0fb103fe6ff82231c91036e22380d78042112a063c28f045a0ad484380c70232298c1da8a46818f0004147822d056a384409180c714c61d1436a95630401031e147822d056a291c1da9086810f495c3914071838621ca01bc0370eae021c0388049006e008410b8de300e6045c22f812101ae168406d84f1260610243968da6810f1ea4010804900e200dc10b8de3120a05ea039c75325a901c63d48021009200dc6f1821700e20114482938680e3008401b84d709ba136c024844100e2369c10b8de30ea64bec21286d500e60dcc24e87b1182a1cb2039d3d30cba2a62038c2171bc60cc426786710506151426d84dd09ae322c3a98425093a033416b8c15058500de10080218886207c063816d01fe01cc2e987a900e2008422184450092067c0d68127010e530c2738037090207d426592f90c822cb4358889507c621a426f920b168e128c09092c70311049e0d784cb27ee19f409341af87c608542a98129012e27fc4f583df13e106b601082b2833f110c15340c780e6110c0cf81ad022a031c3b741ad91ee067c0248021056605b407f80730f5201c4221844509b622541f18869168e2f6c09081170b4206262c18189035a052407889ff160e27aa0d6caaf07be2a720cfc4430b86048c2838049004205b407f87a900e2110c22287530ea21d041f1873b058611b41cd418987c24f020b6c0ff08864bea093c5010a0611fc35840ff804208344028021242201cc2e99571041a04645438ebd088a53e455a94c307520c2c06692cc80e723dc2228443004205b402480ff2b021ea403880730246049c2dc85b30b7e117436a821507c60b442a9407388861114010816d25f6012407f95810d461ea40388121022e117c2d0819f112a0f8c2a9807327a60b1c0948189048e21f20cfc75702f713c4161412788861114010816d25f6012407f95810d6a01c4091812725fa01cc3ab819f0f921d641cd8b4c80e70f8c2a9839700e60f92093c12308861114010816d25f6012407f95810d6a1a8c3d4807108da2e7c0bd833703a6067c1df812705861aec800419f8ea61d5c36a897f06221d620bdc12303ee22d4057875328c62b6426e889c82db1a8cab8820d04220ee490883ad02324f3c8fc82cb172208ac543856f11bd04d628a8d0c824f0f8c2a9889f0252094c714411f8a4250dc2f684d281ff0a9c04640e3897a07ac25d40c78b8213cc09a4071888a0124038816b03ba495c07180c711363ba2063c049004201c40b581dd088a110c92b816d01c6071c0cf80c71da63b3476580ff0eb21b4435d824d187a3b54250873481ff0bcc9218ed6818f05b402481dd038e067c31c81df0336031c77d8ef3061e09040bd87ff106e03fc0b992430bf63bfc17c82e11d423b8c35d9241015e0b5477e811f156d031e024819f0c72108c1108f05061e09041c3817b0ffe21241f5812502523a7c04684cb241e0c3c1c382410c7205ec3ff884907d604a474f812707da1d8c40188370ff621649338dbd1b823c2426f84510c2656c478c867b105e1d9c3b482090006118c32d849309120db41b48861018e0b6c296419f9d8a3afc1108eba81c71114221807102d6495c0b681c703ba077c0cd8021009206b40d782210512038c07a920f20ee27040d8808f004a06fc79a40e380920884014920f01c609040cf86f505e6490c8dc40e381c606c48d3419f8846067a144c22120ca458c120920f114106be0d68445088601c40b5925702da071c0d7915922a2418412086f522a613643689154835f495c0388445088605ac0b681c70336008407a81af241e41a44e081b1011e009479981bf854e021a0d7c0f5005206c4907842322e20c3c1e487ff248620dc8c2872b06d906b6222844300e205ac92b816d038e06b484e904d215a00a41e487fb241e216468d90ae835b495c0388445088605ac0b681c7035a429c82581af0da2428a0d7d09f09b2428437a81bf049a42a42508f38835b495c0388445088605ac0b6819b01ea06bc01481ad21861b4485f84d9217a06c624b8d1b003a153a0d7d25700e203d4222844302d605b40e3819b0846483c921904f20a6346c179872b262d06b6211863900520c3c8a7803f0ff60bcc42c920f1a36490c864416d838e07740ef819b0092108c33581ad035e43448599051214a03d418781b102da0d9c126824f106a3cf486988590942432c4d9920f218d06c6179924321a906be21181af22ae41b407a830f005209040bc816d0ff61ffc42c8837241e05cc921836d22fe18348cb801d0e06119a0d7c049084608848b5907d048205b41799243239106b678a8ef904423b420cfc24102db00a407a830f06ce06c40bc40ff88460da439592431dfd))))) (q (q (q (ReplayFast.packedGroup 6 0x802051c13d00a7014c4f280a3019a1e8c42080d780a62794051804901ae0ad44e889d90546175408983b313ae479cad5840f13aa0f2c1d441138146276402989e50092035c15a89d10546175471a83a9210e56ac0fe89d681af028c02989e5019a1e8c4208053098e2792066c9d313c6028c4ec805313ca1cfc024880d076e0334382837b0f3a457a066c0a313b201241db89e313a20a3415a879d2209028e4f1804900a627949cf89d728de27440fe956f13962f4c4ea871113a5014e08989d90092028c4eb89e3019a273414f865d01ae0fcc06d813f13c6161c08c8745022627641a194b50c9e014c4ee40d7809203344e6829f0226276405189d713c604643a280d713961d8c4e882b30d3e0d540da89d50c9e29d2066c13f0226276405189d713c61c4c96681190e8a035c4e5804b0ec601240d789d107d21a7c9d6828f11d222f432589db019a0084a0b8bf727921a4426b84db0de602bc2458ad902b503360da8bdb186a033491e8216836b023422d87f8835f1d142ec804907e60ac4428844727d214bc32783712586558c4ee94d5103214449ca40a3827e044c4ec80d71396012c024838303ee278c2c381fb04820ac40518247035e06fc4ee81b513b5091e34d86628483012c1f0933d11d222f44e888710d3e01b422d864b23fe276a0fdc0d71396012c4e6865d29ca274a0fbc9e300920a7c4e6828f13a20a2c06b89cb027e044c4ec80a3035e27740df89db282206d422641bf81ae272c39389d2836b15143ab880e835f04fc02580d713960f8499e88e910ee0e0c2ec811313b20124288869d136a50344ed854524860b1c331803703f6095a051c3e1267a23ac42e8587009617341e888510a52171c2d783f90a1214444ea80a313b904fe08989d901ae272c02589e10ba21ea469f88450bca4aec4f189db16461574290867513ba275c32d82ed087252e2089c0d71396051408940d781ae275c40289d900921f844ea92cd0a0e102c4e889d3076e31a206bc04b0706035c4f0813f13b234fc3d481b51089035e024804b01ae276415380a910e201b42d44177a6262102089c13f13960f543b1804b13c2108c4f192f113b6196c2c5817713ae044ca3e873d297223941a1835106c220ec4ea89cd035e2774a7985630aca4f1c15d8433072506be21d82ec82ef278497889db13c604643a280490e0e0a8c17689dc827f012c4f087bf027e141c4ea89e308e20d440bb89d7081627442ac88e7110e451497889da82ef04fc4ea89e306a203ce0798048827f50d43f0950313ae278c17889d281af045409185070782175c21189e30b0e035c1e8852f0192274c406813f0816503c4e885a9095a01b42f4802f13ba337468189db0caa135426884be827f274c4f1842313ae0bc41458049051a2744a1a89d506f61ec415e817681af278c08a8123016e171cab389d281ab00bc11540c78bd6117a03ad38101d501560fe80c68097012c3cb878f14f1012e02a80490f1a1d8c25c85d10bca4aec422855d0aca14243c7867513c629b4541852115121a74237804b147e07f41ef828f04aa01b490b807480971e3425c85e5150621142908a890ba24aec2ae86751a7e0f4426d846f108a142495d857b0ec2507c37e8123172a02dc92184af0402012c158835280ab1e343b1929b097100e648e81bf121606bc490813f00aa00e42e4852b08aa1e440fb83d10b8e03541b98241120e0fc406b8f0e8483044c39e85b128f9035601c81f707a206bc49087910b0e0154229890301aa0f9c4bb88cd129623fa0fbc1af12421c4c01c87910b0e06fc485813f00aa172429584532b1a240c06a886311d654049648906837f01540a28038835f015401c81af028a242a0d7c049273e241c5e987a528de2de448188fb11fe1ec484c413f80aa00e409f88ee80ab015448580390f4201544858039035e06fc48980390a2207dc479845526ea4f84264806d11f60f447cd8b590b5d07de02a890b007206bc01c88f326ea01b449081bf122613241ab83d080ab23cc48e80390b0e55bc490879100a906fe479891d03ee24840df956f121506fe08a80cf11f606fc47785ef2626241c481803926520f043cf858709920f4414d88fe83ef247401c87910b0e23cc02a890b037e23bc9b4847503ee4b3448341f7a852239c44380390b0e13241e880eb11fd015629584531e16240c02a88ef065a201448340559e16240ca1788ff00aa241a0e1d36908ea1efa0dfc14b007106be0a588ee8073247401c890b1232114c22a81af12060d4438a81bf12420f3c0e188ef0dc653c41e8850903ee241c39e89890406244c291890e83ef242c490879308a24b3447f80b70a7d070e01c890b037e24843c985cd035e240c38a83510a56114c069858f065a221443289071042239c37389b1057623ec09e86d911e506fe0d78039121624649ec957f0f4623bc6b78629037e162446d813d11e506fe48389190072242c9ec88ef0f46240c47f837b05a60ec41a441af8072242c48c81af12424af49ec88f3027a23ba0d7c0391216246422887930e2606bc47786e307a223fc2c080eb06b614fc46680b710364b34a148906835f246401c890b0e261e4c229845506c604f447987e1286a245c0728115120e23ec1e081310e7a1a7c03682032aee243ca1d891280732464228852b08a600e44818f0b123a) (ReplayFast.packedGroup 6 0x159c2998730806b037429780cb1cfe2f342ca913d06ea041c01a84a484f70deca8f931e84e34d1c11a423d83d20ae20fcc359101907b663b8302826313e409841d597b6149a0e0d4ef17a22bfa0b4cfa520362054180924d231d01c603887f082c3174445340f982d21e0a03fc07f06f651940bb407f82c203e40ed873f06ea01fc06592c3172205d419a825b030b498410941758c521d5c0ba84610a2503e60b0873f07020de407c872129be104ca2d825f068202bc19941618e7e17540b0927107020de407e80f90202519438287210b4a537c20987570f02080414082712642224c1a083a7116a0e8c057913d00924a0c1d7885508ba0ef424c827c82c309ec3ab8161248608020b0c73f030a0584139827729be1bc41bd80cb0e1e411c31187fc82c3061439f85d50382188c0b081ed03aa0dec07c810108ea5134a6441d5882614f424f86f3068107060c281c106f61694209924303e608f424f80af068107060c280fd248607ca0c2c1d703aa07040c2847503f10a061398277186109ee39f870506f617546b780cb0c521c3c29986d4801b1c34385800d08ad0726017803305021d2414341c1839249c2088cd8902221e340e0929b098507066c481110f1a03a41778d8d0bca12d4025804704f617942e885e7257610d402484db0aba19d45ca81c10ec10bbe08881470d4906c62f292ef0a424d242354111809206c46c4879d0f1e1e342f284b52536044458f8a7b1996011c09d8bb1086a0706921832c83631e346c48c230ec104466c4878d1845031e024807f018e4a6ca7880e90ba21b8c0888123018a08f417784db194e21543a8845d09b216b40b0887f004a0ebc6f28df3038206c2177c0c70222048c07c80c50dc608f4024807f0b324f6492191d324ae05acab1817323f2084c1ba87410bee1c9445582f926ea072c20e86aa8223048408880c70b320de4129d2a50b59044603f80c706ea05ac090811080ff0e6c15c80c727b20dd40ed82f300fe094c024826704ba0bba129c2f3018e0dd403f859929e6023203fd3d904a61a6403f42f9a9e24a8401d84f5018a022c312808885e7031c0ed81e706ea0bcc02492a10ace4dd494d94f127b2174409082f90ea21172179c0c7039e079ca2a85ac818f031c1a182b8818f031c1d6929b0eae04843a894f10ba2012422e887f2486180c9f98de485cf0a94151805485c30b9c17982e121c90b9e17390ec875b031c1cd8049194e180c0b5439b89b653c21a1c603018f16642e8812328ae4c0c0638104866b0cd415382670b510cd602482b1108203145be85ad0d92015c196859f066a149c10a809d067a0d6c44a81e9077e1264656814515010cd62d6805711f2166c94181e92a890c668148f61235e469c5b9907484fb181c42d8227044640d2130ca570a2a34b2124c5150a3635da11cca47046b0154124823502320e6c9664235846a27cc52b8a79049209846168a6314f212cc41588cd14ee161c38a83f515b61e1c399423594f2295c124826114ee1c5461684c901b20f4411c85c707ea08d493c94ed14e10926120805594f229ec124805507920d0c2d683ad0f7e232c1e889f307a629c2124c31914f6014c13092f114e2196c13e89f3022a01242d4859100da09245318e1910e20cd2124d2f114e20c6453d87e10e8a510c52b8707193a172c539405594f229ec1e48a770f5601542d68343259a232c55482490eca29c21a1ca7b14f20f2453b8319016e032c523823907a2481423b833d068623e21e4d4f10a120f2202ac40700a909f618c8a7b25e229c453c871307c2162c1ef865b07a2221c39b86e304f90f8697883e114e10f7e2e8831914f6239c43a947d14e60f7c53143e18cb6160453d87130ba214dc18c8a4704721c9c3978a63110e21d453983df899653cc2ae940e87a729ec523872714c604941e5d50110810f262cc94f325e229cc2c68a7084831e8c120426184c20e5c53d426187ea29dc02987630f560f24531826100aa2092130c3f504c10f260298bf70dfa21043f08a5723c2233440d8559146a102c15343ad94f2295c18c8a7b075a298c96488e7110e252c52343ad94f229ec52b8719063214dc96680b7148e08e46168b15129649e453b88cd0b460aac40d883114e50e6e1fa8a79016e29dc1cb880b07360f4452389bf14150e6e53b880b07a2291c58a920514ae4edc19e405594c650d451a805500910e5e4208049022a048c00b8a63098e28d402ac20d00a9005e00b80ab23a9005e20791d5002e56021c9c13d17010e1e67e82ed19fd0db63d18d6e86cb26844204355881a526a14dc89f053608841148fda818303049a182488667493418f92fa86631d14a56432d95ce222c114821d1da50c660258a7a8623051c540430da58604841d5430b9eae3ccc39a86f51ea50c0e10587da85f347e43af81cb083a1d0c10983e285df0f8c97d81ca85bf4fa412d92ae85b7284c165c14513cd0aee0a0814d16950a6e5f7889e851345448b1822920110a0e5c681431a5d095e7ca85192a9d09560a5805284a74ca41339374848f008415a41f783ee22b45d783d91a6109062f384db1add056e367815a83f7464c37a9180826740748bf91971f4e04cc5fe41f7915a35520dfd55d089906d6a5281af89b621120adc6c3113d04fe16f8f8c822743e476c90fd0dea4162066c6850cfa)) (q (ReplayFast.packedGroup 6 0x53c00f8c11007e017c875817d0c72465202fc7fb0ffe1fbc3f58837109201f4078805f200e256c8ab40f1a02e256c8ba405f885a017a03ecf5712b63c9a01fd06f20da1aec838401f807e007c7e280fd1f8d007e114801f20ca3cd47bf8429025203c4552403f845a01f4114803f21d61fec3ff87ef0fd620dc424801f085205448b5916502c3008c4ad401f9f5e007c18c4151861e017c1b380f11e3d00fe8e391af22da00fc7db407d845a054403e8197207a3de401f902a82a340a47bb903b007e403a0a7c2f9027d03f635d8fc280fb43ac3ff87eb106e212403e8f291e363cb4792803f885203c401f407d80fa1aec806407d8866017c35d902680bf04a4187814f02a22e9c5d4836918320fba022c12302321f643df88a3058a2102018c015008a017c15380311c0e136c20c855d035900c600a804500be0a9c42081210ba24bc40189245295a2a1ca7d4031a5e201840188045002a0ad4090805f057207ac0f381dd03a23af403e833125e2174422e85ed29f501f6105855d0ad216ec2f19459020e0c34319405f84b60ad2022c121002a011402f816100fa223403d806304e6491426884cb0b52103413e884125e24d4c042813d028e02fc1518099019b27d417689f6810b092402a407da4860054022805f024201f497889a929f501f600a807d0ad62b94117407d9592018e1cf83d680bf048426b84db0fb20ee41cc83a114b6018a022c015054e01f402f804500c101f61dc821123a601ee6fe8073911a0ea202fc2a700be136c26b8121002a1d4c031cad90359017e03182a7005e0724019828700be016c10580151082313c03986af0bee18043248ca708ca1c3a039c015054e21040178033050e017c02d877908ca4c6a031c2a7002a21044d4931a80bf00540338045a5e2210200ac049004201cc00a8063008a06641778dfd111a32941d4807b00fa017ca0781c880fb111c07e85ad259a072203dc02100e6018c0248015033222346fe83a9010a0bbc65280450882557434385c527d6117c09f807b11960a0203dc06725e20b0a003c07b000e01f2022c049002a01cc0108063019a078422082ef00e237f4022852f0752503ca5681c9084a08aa093c0570b59033600a81270042111c00a8073009237f44468207002a008422380732aba1a243438063009222346fe826d03e203342ff93eb172247ac258854a819b008400a844704da07c41ff80732aba1a2434385ff0bf201244468dfd05de25fc9f585c5022e168419182c280c700540398021033201244468dfd05de018c0908ca507b5018e031801500e600840cc8049111a37f4066848507524b349c794d7042601142ff8682819b4b34066806300e600840cc82ef002a08340c28c15091a316c22341858092008410985ff0e921ea45c8854712ba15842c982c70a961bdc0f9852708924de2066c01500420332031c02100c60054066c19905de02141be92111541018e00a833100c501c6604924480c7018c0cc807100e600840248441194e008400a807305de49843a4821329662e4473f84d9034901c63d48a9900e60664010804910aa01c400a819900c61104177818480e30a7c06694b3075e06ec7f686bb1fdd018e00a8073004206640248855088e55743438689064206aca5983af00e20d4c9788062835700840398199002a111caae86870d120c840248855153206f40db8229044e3f8c07a81ab00a63eec14788f0864301244468dfd020a4b1c0908ad90fed06de0db81b3162106de87981b71fd906660b5819900e6083c170d24323f10a3e1dd83f12551066600a81278042111c8e9955c810f36fc1138db4802b021c0108343088e00541fd83ff00e6080409392b702d5049e10081990bee05ca043c015022a021ca4c802f0b59021e00a843500e600841008343088e00541ff85a90f6e132c28f8086802b00840398201248600841a184470f5201cc024878d024e47e43d292d70ebe1d040918a9102de0c84528801505c20fe41478a3e86430a941708784802b297c54b8a6d13fa005452841278642049a0b7c20124864a9c0b74343804201cc10083430232083c0b54343804201cc1008441024604840b5804506e2083c0648a3a864b08647694323a5e219a20c5d0ff23261b1c8cd416f82de0c840c583f70d65049eaa5812722410c86aa582270432436a093c221212901ce093802100920c842eb8115115e01ca190c12724ae00da093c1270042383422387d906420484a554321a4ae0bbe010804905de0d0c3ab888d1bfa190c1d48085015e22d4961812104560e945348f0f06460c8498d845d064a0dc42a085ed2596153454c866f11250d0e1778037100a22d43df42ef8042012417783431bc600dc10b811525aa0a9c37c909686870bbc1a083590686518c177834125c90d66177852f06b200dc1a084dd113a157c1c2d3010fb10d662eb81151e16135caa4938686870bbc1a187a90042012426e84db102e0d6470687d907724c9c1d2838f25aa2f6c2ea8e59272a23842d68123088e214400891cf01fa12745f18dab077a0e14285850f14250e3e01088e12abd0d661a180210092378c10b807286870d0408a803686830e8c3ec42f385e64582199c3011f110c0e3a594ac85f34914005821285e70e3c114822522050bbe01088b285031cb433883ae837b20fc0de8c28820f) (q (ReplayFast.packedGroup 6 0x41bc01480270572076c0ef9159232603d415a822d04ba096c3058f5922ee200404781c90f8a000c026402fa16a00bc0f0406382d6001a017c007005e3bec0ef81c720de091426c81fa805f001c007c1dd001d009e6668006801f079c15c4007a03e001c007802700c63bec017819b1cc639947209193034606e40b1906e80c706ec0d981a100c5009e0248007004e080487f800f203e398c73284d92302008c03c826f04e641bc0448efb0136069c07786cb1f52467c268801503620b9a044c02f01aa2c4c2d6935f011101e61008e631cca0ea2013c02703b20ad2013d01f004e3bec00d800f000e054c116826304ba099c83790b50c76489433d87fb0fde13648c084510c3e22240b386eb03b201e48b782b922b207d465182f50c463ea48e788b52456127c46e82cc80f308b40138efb000e098c837800f09b2076403c919f0d8608f48c94079804208f40fd4027800e00bc0078027232607ac7204027800e01e48ac80270d2a0654007901f05721fa40e8917720de23243fd84d90fde05848c040798d2a065419d4063a1fe464c987906e801f003c77d869500c6464c03c800f1df6001c8c58695012202ee36690fe8123065412e82b680f308040ca8dba80c71b148c54027a03e328c17a8fa9015e0352007d18b00f243fc54780271cca001c12e8e631dd61a540074027a03e001c987906f0342006c85a802701ea45640f481e0804f091491288010f8a00a451c400faae2220408e8842800f001c87f80791eb2001c87f800f1df6024480f81b30036009c1008e631cca018c07481a7009a41bc3e187ef09b206748c091590c3e1b1c37781672326467465182f50c8e188c7d481ad0626042a031cf59000e43fc0078efb0122407c0d9801b004e080434a8e631cca014c0b284d92302187c07a9159033a41bc2548fa30ff6216405d807b024213440318286817746047d480bb1255067600390ff0d8e464c0eb86cb27e600548cf4165a1fe02440d98027047e1a540b287ed0fde49d440e84a9055e41bc0c590ff068e10bc2ad917682c70cac8ac4117937a007a007c00721fe003c03cc6cd2315003e003869500f206dc03c819b000e080487f8f59203e1a547318e6520de00ac25487fb0fde059426c807b09a2460414380230c3e018c1cf8fa3001e048408b93d5040901e600390ff1eb2407c03c906f0056067425487fb0fde058c0b2c16503e5058e80f800721fe41bc0ce8f59005612a43fd885904021a547318e6527e6136403d84d123020a1c011861f00c6118c22f84870066027a03cc0070d2a058c0c540078d2a001c77d8195057201e40f586f6832b00840f3919f03d6065203cc0071df6407c6dd82b90676464c0e88615001f066c7ac906f22961fec42c9159203e398c73284d909a24604011846312563e8c243853722de0bd46518fa9015e1bcc16b92f727d653ec115839d24a21dfa003c0431eb2076477d808f203e3d6410382b90336003c03c82b5045a096c12c9177000e41ba03cc01b004e01e2007c19b203e006c7ac8027216a003c03cc4e109c6462c26c85272302121c30f8ffa801f092c034819b0072407c00d802702a606fc03c906f0f9a1f2c0e981cf248e003c933919322b2256c0528833194645bc1c1924c840f0ae40638053056a066c00d80270d2a08b407a915903d2073c8c986f720de224440087c5009e125c0f9c4d9230106560ca919283cf0084347860883c30ae40ecc021006618220e4c027049a04a44b68890837f00ac1288aba800f452c09488010f9e001a0dec6c7232506de0ec818a83630c0c9f541ad8c46230a0d3c1a7005208ec16441ab832a1b6c35a8521231506963aa8757248618a434884db0242179c0cb8213077216240df819904ea09cc1cc840b29f22df41738009076e1f4c7f482e321cd06662839261079648c20cbcde3042e1b520c2c0c728c505f66ff821d1cd905e609082ea82e715b4212928282b740e48c8821d219d054692b924302d64a9c0b9920f0336465c8c985f90bf618348bf815103b62c140e391571df241b4014801d08a203d40ad8f57011e013402987c1020a49d492c914b232a3af485995a90cf201a43d6817904120afc184838325fa44e20adc01d01ea00a40ad918902fa217c22892eb094242cc8ca928908ce19e41228fa7105e489438086ed0dfe1ffc89c883706d6473a0bec02910061f1c026808f1eae4bac25090b3228646520adc01d13663f9c24a4151a54e495c8c990fd043642cc1708b02829f188c18988c3075504d61b982d482171a249f540fd8a5e4dfc9508db10b2a13142bc40f18bae4b5457285a8814f108c3b982a080fb0a8467d406780be147409a405fab3a293a022cf8b1f1208a47b5403f80a6029c5774033802a06bc3b080150a8600cc387860108f500ce00a80330c5e18ac3b040338d2617e42fb81b5009200542a18761282e33cc1098339077e06c4357815a8063568c759401f802a00c424281230f7e16f42db81190fb2084c2ff8605003e00cc42092f1058a228c2f085eb0ef60ca439240338062048c08c8015003e492c10987bf10824bc4033827916064c8a012c0250766042a012c055027618d45d88baf18322ea200fc123023216dc2de83a9090a1d24a22822d0fb2170c0178033004a1efc0e482b903ba079c0cd81eb00b6011426c85270bb2) (ReplayFast.packedGroup 6 0x31c4584065a5e200f4024803705ce01941c380c700ce294c1768a5080cf04e4176850480cb33d452480c7028e2bc202fc037007a012403287611846019c27f84db056a056c03e851d0a2e2924aaa805e80cb00dc01e806300ca019e03387a10d71019e18e8cfa80cb012401b8063023613fc3aa84db09ae056c0488425056a08ac041806680c700dc01e80490222308c08d40378066018c02482010042046c01b8745007a02b2031c0370e8a00cc01e80490ea6018c056866280c700dc3a287550e82018c39d84db05161d4c019803d0092036c0468f0b0b5202d4054806d015a056c032866d281214744388a44811b00dc3a287550e82018c39d8033058600dc3a0806301b6170c0918a910e8a1d5439d84db08b21d4c2df85b50b7600cc01e80490b5a031447c8483015a056c08480832a7a140421082b30c9214c41494063806e170c3a284dd09b61d4c3aa87410b7e16d42dd8033007a012421f8123054e4904031858302da0b62031c03306ee16b4062849d056602b4041815b1d36042201bc037040200843ae4037806600f402484d700c6175c2db80370eb6023405680918b6e38bc0cf408d8fca4abc1f983f12586342a031c4d700c60084048808d0fca0464a0783f307e255aa048c425022a0a9c2c880f1150e2b64a31843f0219023603180210eb6135c212924d09ba136c3498033007a0124048818d015a1b547be82c300260234a53872d03dd0246048818d27d50246926822b087e00840198091012a02b47be81ef091a1cb2056c17b09d50256215801308fa12fc25d8d4d274220b2048c1e90f0210ac338406389ae136c0198049042e065ca0787bf002a113c02882c706ee004c3388188807b012439f803d0f4a06d4a52939f103e100c6d2869108c21e0c031805109b6113c163837728620622031c03d103e1004159843f17a61e949cf82d3294a1cfc2ea84d7084a02345cf80630daa04fa046c5a1024e0602031c03d103e100c0da82c2807b012401e82010e7e065c046806309b604bc26e84d7042e1754a07842512e21ec44208b7d182a12743ab833d052a198a046c063009200f410084db025e137426b85d50e7e065c212897110822df401a849d0b3e1ed419e8703052a0edc27f87571742408a031c03d0402012410b85d50e7e284201ec2410122025419d80ad0572073c0f482b5011a1cfc2ea8b7d06aa16b43d880b300c61a443498175182a1bec2f88c770202041c01e40638b5a1b2439f875f066a004c07e81230a4e018a059c71b0e3e4dfc22c8334815b131c15a4095856a0244120808d0e7e02540598417015a036409b856311761e2a059c59f16fa32141ad834b0505025602482b50482023444a869102ea131c5be83550f9102461208c610569023639f82b50572104ca8f946511c60d92045c08b0eda3e82006c00d06f1022e0458f7305ca3fe2045c2fb1711022646e833f12b20cdca608573016648643a6407984d21ad2031c46b186d00f62418579007a194a026c01101be022c017c0df04ce2c4a00ec3410709006607f871c801f1ca482c4007800e466c00c804d04ea09a410090ff003a00bc007836d00c6467c3d482e70091018e1b6878d00960444a0b8a17041e52ea026c04d000e466c35a801d2876047a026c36d0039006600e836d003a003c8bb80190066015200cc423003100be024819b003a003c14f90ff057200842f286710d52464a00ec609002a1824003919b003a006492e9176804f052c5274019885e43fc15a842f21fe001c8cd826b1eb204a400c401d8c12003c003919b1cc6399402a877d0eee45dc013932913e604a47ac875f0b3e00bc135827700560074024837902dd00be4f98a35011a0f7427d940f14c500ae135827711c649c41004027872e015200ec125004e00ac00e88e32936511a015c36f00a9009e1ec83e7079a298c1aa8a7a8033001c8cd88bb1eb20ad412f90b500d20994837802b045a0ae40cd800f12fa01dc31c87cd23261ecc11e8018803b4bec060401995d24562007c00f21fe006400e800f21fe001c8cd84f7004e1efc283809b04fe1edc77d4027803a001c8cd84f7001e43fc55e809b1df50076007855121fd006604a8f58801f001c8cd800f004218248cf85e7036a00647ac808f1df6079c0f582b10356464a00cc26b2b61003e003919b1d7a42d4007906f02aa0a2c02482b9033600647ac8097011e090c77d8dbb0676077415a919322b2407c13486390c2a45dc91a8129085a0c3c3fd87ff10920fac1f781ff071a1d8c0c1894511121c5c00e878d0dca4a543b5401d8222467a00cc0071176466a007c007233621ec77d800f1326023c7ac400f800e466c43d85f51df5001e007918b0176018c003800f2316077c8ef400f809a00bc77d800f21fe1424013800701360224275809100f2282c509842f028a052c8bb89e700a64dd4264819107a241bc2be85c70b5e069c44b8019003a3c4203cc509001e00bc026808900f202462758efb21fe026c8ac834701ea29dc02981052a5a02dc52383d1240a29e2044c02f1df6003c87f809b009a02248ac80f5018e014a044c00f000e1a54160818a80f3001c34a81e3031501360178efb001e43fc0138015013618248cf844d089e06d402589a7142d00be003800f21fe4d640de400f800e00bc0078efa805f0764003802f24ca)))) (q (q (ReplayFast.packedGroup 6 0x3ac06fc0cf01bd03ae00a80c7002e03ac5788147149103ae00a80c7054e102c00b80eb15be038463440eb802a0a9c20580c70e32005c32680eb0c6e051c51b40eb802e03861db804881bf2a9c06dc0170282014a033c01502321d143b182a30d3a0ad435a8e4722024b541d48433255e48bc03340cf802e155409e8016819b053400b40b9829a00f2056c015002e031c27e4017802a005c01e80ad174e050c53840ad802a005c01e80ad1af2132458c814914e102b600a8a71002a005c01e80ad046635fc6be8149163202e40e182568173005499483c1002e00f42e387130b0e2c242ef8d4f1132101c4438cf5129634aa056c0151afa005c01e93131a5629c40a48b19099235e401980ad1132221c4a58cf4802f00540638b19002e2e9c09d8a7080bf0db439f805e802f00543df82a7018e2e7c00b878d022251042f38ab30b52186c6d44017802a031c58c8d7d19ea005c6bf80b91a9e13b4695943501ca32d490b806d10e2012205cc01519ea031c58c82a7173e04542e88745081632d434f83951af202ce22e85ec802f00540638b191afa33d41af87bf2626005c695837b1a9e1ec415e87a3226102b600a8033007a35e419e85ae812302b401e8145029a27d49ba84c900da0f440e18357012102b601e814d0fbd00f600a8d7b007a0c44592403d802a35ec01e80b3176d00f600a8d7b1b2e00f46ae84c926521efc2f78d931c12480468280b71b3203acab388cd0b46206c0c9403d802a00f45db80b31af500f600a8a810172366439f8d7b022a34141d88d9706b600f466193e1019e0ab40488527015a455413d90fa807b00546828d7b017236646cb835b076213ac540873f07060f1414b843d109a213c4158887019a34dc07284150e4215dc2bf936322a21adc01e90f703b61ef2066c0151af60ec427593ed12962c942648d92817700541c182b5060902e65408d97002a02e46bd80bb02822eda05dc0151af613246c98e0900ea02d205cc0151af6051c59240b382822a02056c5110a2a2a02054c14d13e902560a68a64812735740a58b0c812300540488d8f018e2c846bb814714f9024600a8d77029a29f2046c0150ad6223415a825d2751021610982008107332c100406b8b0201d2019c0150f1a362439f875b0066490c0004033802a1e346c4873f1b4a1d74348846101f20ee2010c841002b00540198b95282e0ee4a378033004201243a29417259a2fdc40283f30416498434981a5015e1bcc0d784d71d7a063497584db27ee04d4a0784731d1a39e41688dd68067020c000402180d600cc010406b8106000470680da806f02140358037204901ae03594a8810b0024035912280df3cac1148f648043505c0104065800e32fc8cc4037844a001a010c02100ca00043ec806f000100860108be10042012401b94a50eba1d0c10980ad023500de3ec8036810700545f0407d80fa0c94770407d8442089c763406f802a332a033c06704420864879406b844e0c9a033d085044e429a032c16b002a1a6a031c14514d5017e3df84db09ae05e2026c053013202fc09e80cc800300dc01e811100c60134032875d00be00dc01e804909ae0244033940f02fa0002031c04d00c5019601b804900ca0ae4026805f007a1d143a082b500d61794088811b0eaa116403784dd09b61cec74d85610b32056c19d81e906f6490418f8231010a07bc3df87e7076e55640608d610a2a2eca035c745009a017c01b803d0092019e02883b7076a01546a98d570a3a1e540ad84db023501960268037007a012408884fe809b017c01b803d0092019c3ab8753009a065c173838917422eb4199404d80d6019c3a98757009a017c01b803d00920ae415a833b047a066c26b84dd097e1eac2e8807d06ea05e4212943504563054041831f25f602349a98085076e0194099408d804a05a203ed4f106f501ae02480670eae1d4c02f84f112fe00dc0cb82b51c0e01aa03cc96b0f5501ae36a856b0ad21874076955e80cf017c01b80490402019c1df823d00d61d7c8fc85dc80d7012410080370572019c1df81eb065a08f40e9804d042a017c01e87510c461eac44a8201056a0ae4063828500d6024c2a987e911761f94462868b01c101ae0fc805480cf0804026805f006e00f402482b500d6019c10a82010d8a1b4414d800700f20edc05c87d280d708040248037056a013410a805f007a01acaaa82010d8a1b4414d800700f20edc1f180550a2a4bec408406b8402012401b82b5009a085402f803d00fa132c041808d00c201ac196408d8da2001c1db82ab067901f604283b70da2001a032c085027a051c656404d80be00dc01e804900ca17442f085210a4a01f426d886909a2136402680c7281e00940038095077e023435d829a811b0ad411685d100f222ec13283e3011a072c196849f0676022204ac869047a2254142849f299217ec311873a804b0edc1da80251615023600381e50dea11e2026c03700fa0ad40328521009a1f8a03ec4db0401019601b803d0f55017e02f80a700be00dc463405f8092174402f8037007a0194100821709b61d4c96a812f018e04549788b7f0206146c02a4065807a00dc15a80650a42023402a94f100fa040a046c049006e019401e82b52aaa313c29082e70556018403e810319ea057c577407d8a42019e4fc8c3280cb00dc0328a4b19ee) (q (ReplayFast.packedGroup 6 0x19c063805306c603ca016c00300aa29541d88a428007031c02980670222034c0168091000627c462f89ec80070c24016809100aa10dc91480670222031c02980390f7e02dc027822d0092000c1db8a44809f02e415340038e2a034c1b1858f285216ac62f873d1c322ccc47388e90406196432b87dd1b6e21dc45e801701ee04ac0d4831b0b2e00a444886ed0bc61fec4008509111e22243e287cf0e121a5c027852926de1b9400187d50cee01dc274409180aa29bc1d88a52805b015418480c700a600b405f8a6f054e1efc05c87e3015e294c0488348805b0154063805300ce163c1849229069a1c540698363022218dc02482a3087a2134427882b103625dc44381a90ee218fc0168cb326121ce2028c0cb0b2a094a015c02b00a2008404a880a8147165406594fd0a7102562e180210a9239fc31680cb0e160434318922b0a7a0414197405180560154070810c805700ac04a80510dfa00842a483d10e06043204ac02b0dfa55fc063805300a201541b1809513ce197415480db22ae23b4876409581460152028c2a700a2014c2088417081602545038a17141256bc2768a04812b104420b93f500aa014409783c100a61e7415492e10bb5014601584c907a21c0c05a402b80560144056898d07820a9a028c0ad0056014406e80d1012a0aa408090ec81a3014401580c701a229740a289ee81a3031c056802b01be03444fd83cd13190346056802b0b0e05144ff865d069a0f041e180d113e1037e1e7898c815b00ac05689e7028a04f450980c700a502b60568a1700a2281c01580dd01be031c3e88a131412161c59940df80a2281c01580ad142e0f3c3ce80dd00a602549de915108162822056c02b00a2037c4f380ad27c2095450940df940e03740a283cd1426031c02f809522a101460158051018e50d40298857005650d406f898d12ae030446781191052048c05b8127060e012206fd46500a300ac06f80eb00a21c8461880f5022a03949f0811d263d03d601580df131a00ac06f810d01d601443908c310d5a1a5409b803507a200ac07c83c701ea29ac32e80d081f3087c4bd40f5828a00aa028c0cf00a103ae1e0898c81bf284c0159435059503761b08351140d0366a1a8020805704d402a872101ea19742ea80d706ba00ac734915d232e036c33880dd018e166c97f84a7025a463a015c0f501ae0d7402a84130e42197406c917522ae036c99480c701f230c43cc8757025200ac7ab40d98b4a1e02068c11915ba01241aa81010c320a7c87e814f220502b602f82a68147031c051405f80be104c06c813480bf017c3d180c700a6036407c80ad01a2037c07d80fd12ea03aa07ec8090bca005a06fd1e302690366063805300ce0d8c1b6868d2afe1bf402f87a30f3a04f40b885e50bce32b434a85092565019e02480d9018e014c07e8067152e037c536813d13fa0a9c20b8a3f01fe0c1206fc0d9018e019c54b80fd030e0262033c0d9018e014c2e880fd0096012408480df14be0d3c09e89fd054e04542f98a6d08161d1438380671511037e02480fd02620a9c3f0943526ca049453683bb01be28fa098c0d901fa031c04c410981fa0f041ea82a713f9036607e8a9323ba04ec0a580530bde29b49f080d92626297c08a93270baa1cfc05a87bf02621ec40a382bd07621e247269129021233e209dca9301fa2a5c8ee814b022a014ca4c880b038601b41e883571511037e1d981fd051a421a054c5970975009606f813b0151005600a802482a7005419d400d802a00320a6c0150331052600a838680f3005403c4147802a09c201fc015007d050e00a81f6828300543fa407f802a01fa063c015018d04fe00a8234818300540604055802a015209cc01504c104de00a8176822300540884135802a08e2099c015115104be00a8936825b00543e94127802a1d3a092c0150fd1047e00a8284823b00543de410d802a2df2085c0151c0d042600a920c820b00541bc4101802a0ae207fc015056903f600a8a7881f7005453140f9802a27ca07ac015141503c600a8cf681df00546c240ed802a2ea2075c01514e5037e00a8b1c81b700541c040d7802a291a067c0150f55033600a841e8173005420d40ad802a28d2054c015175d025600a837e812700540c24091802a0dea01ec0150b3d005e0668091002e024c9ec803d015202449ec803d015a4ca42078095002d024e06680cf002e02b404881870126017c04840ad812202b401e805f017102b605c8017012202b415680eb27c21f7a056c017017202b405a814d002e052c06b40ad802e1e8405c80ad07860d141d8843d029a213c541814b01ae221c26480fa8173005c06689f501be02e2067c0cf154d02b60568a5901e202b4048801727b203b2066c017028a024406d803c812300540488017019a00f4063812d1651033604880cd150902b604880ad150a03bc078c0cd007903be00a8091015a031c594812d002d03ae00b82ad053228da056c0ad257a4f6400b84ef01b7005c09e93d901b502b69898017007a05340a289f481230054048803d01d6005c0568a65018e051c58640ad81de005400b82ad012200f40a380ad05e2031c57840ad812202b401e40ef802e2a0c524835b01e5024600b85d9012103ae00b8091002a005c06380eb01be1f84076cb01028e296206fc015018e037a075c015018e) (ReplayFast.packedGroup 6 0x3c009802700be136c003800f00a6000a00dc60f00c9004e000800f001204040cd81e903a6004c77a8ead1dfa3ba475f80230c3e03fc12e8e991f460bd417b82dd1d423bfc7718623258622d4090849f0101004e00480030002003c07f825d00aa03fc12e80030026023c79340138202066c0f481d301fe08b412e801309b6001c0018047244a1fec3f7952b011e372c6e68f4900360bdc16e8f5d1e8a22d42688cec808f023c799401b80363d4c7998f491e3a187c91282f52735004e00980028073023c001402989b6009a007c00901fe1364001800f04ba0134009c09d011e3d52007d20f09b2000c26e832d013a0852004c0030096136c001863d0026003c0148009039a001c03a8993007100ee15280028053000c71a809b010d003e00182a51c6d00260098003000e00ec039863d01364a9c82c908700ea136400180510052005c00782450a4a44043ba80088077004c03a84d1007500a615281128027000c42a809b111a37f4100801300d6000a009c07504021364009801700a2215482c83fd1bfa2234014812106621172014c003002e011c7f28201111a3e2401482e90602439417986f300c648aca168ccb0ea20752014cf8900523f9400d8201000e54ac3f687f324ea1f5c0618b85017a514487280a50c461bcc0ac91010c7648940bf822d049e0c249098d6680c7188c7f282e924624392009c075040237f444684d10a4a002419893eb0026018a03ac04b000501ce76c821b1d9501b6198875e8077503c01d929080d70ea4137863c80bf08b407f405380da014a020c06b00e6017c75e804080bf01cc26d800700be01d2020d249009203fc11680770b861d143a88741008208ac39f85b509b6001c26c830b0006014c04785a9090a16b402f8eff1dd202ac01082690e56022403f404189b2136c00380ff045a040492480030d7a0104a4b80170b52048c029924100be196c073826900ff050c11b407789b600b202fc05f000501d6029800280e701ac02480ff045a09ac26d84d9000e0544036c6bb1dfa41c437a918280d70124001863d00060a9426d84d9000e00e40898775253a003a01cc03922021b4c8ca40519db2014487e4067819e1cfc3af404d9dee025c74c404b80960132031c10b0042033c08a93ca80bf1aec77e8055811e3d6a029cef9011e3d5a028c49721f1013e15d8140809b1b5c87d404b8142026c77b403b82322c0a01cc6c10d7643f201ad0f90722443a013c4bf0162005a006c14901e1000e02480030232048c3a28035001a03fc16f80af2586101497d822b04be539c01380cf1b4a0532013c5d1018e4c6c5cf80b2801b000c08c8123006a490c3a281a51bfa22342e2845d099609f40068055004e04b2006c0030232048c01a81a5248637f43a2888d08ba505c100800d007202bc1cc822b289e01fc06780c70bda4c6a01cc003006a046409181a5248622340c78745001a1b646fe85c50996505c06780c725e20a8c0264035800647e45fb811902461d1408586d50ad214cc01c80cf0d2620f41dc80ff006900e60018119024647e43a28bf702161b542978535012500d692b8216801b37f403982008007000c01c80530096003439f80d7027e00d401d404b8e7e014401dc02b007500b6921875e80571f641098b910ebd00360068049000605ac08080010fb21a9a006c03900a600b4033800d01ba012c08288f9002e19c4330802b22ad012e01c8053005a003400182db27c2012405d8a028073000c01c873f054e16a41dd803baac6000201cc0e9004200b6013800280570ec4053400d801a014c07d80030072009e02f951c801b03ec00180c714d6009c52a857f0019009e07d80c714d6019c3cf814513e202d43df84c9016e1ee2006c14513e1000e0338003004e00b402a800d028a27c4264937503860f440368680801b015412a80268007009c006802d000601540a580530b0e029c028807507a1009e0018a6b001a00b402a802700a601441e8806b014d009e0018a4f000603a4016805514d60d8c17880630516036451e830500910036016800300aa019c006802b07a213240298363004e00ec535806305e20364148403b801a00ac1e884c904aa0152013c00d00560f4426480530006009c02a402b801a0454033800300aa048c05b80a70b0200b4389804b0006015403a835b0e064fc4535400d80060154027802d00ce015400683d10b0201d401d400d8182019c00180210056202c2a480cb014618c406685b70b82170c086800d0016022a031c055245200b4025800314ba29ac069879a809f018c4f8403b8006029c02a4039829629aa016c00300aa2a5412a802d13fe000c0198a9500aa132405a93750f7e070c1e880b7018a2a2c06a822b0076019c1ad9205038214242858655249e005a016c003152a051402a400380aa031c029813d018e014c02a806702220d8c001802d14c202fc53782a70f7e4d94a1a83c118f200e4a1d85e9002e294c064865b0762549c1e84039a86a2904063805300aa019c1b1811115164bc402480170766169a016c003018e014c02a806706c600b40798a54805b031c029805500ce0d8c389802d0c6e00e4a1a80f3146500e6063805300aa019c1b180c113e21cf4101804e805b0154214802d007227c41d889ec8073019c0638053286a00e4519869f183a013e97880168073))) (q (ReplayFast.packedGroup 5 0x56198956280131d743b087430e8a490c0424005897e005c0038005002a00242488edf04463ad2004c8532219001625f8017000e001400d84991072002200dc84b000d001624784970009005681982232221004e00180990049003e00783310202004c26884db1996091c12c825d0216109400a822b0ace045c1d34015801e004c26d8ccb048e0974268833104b6096403684d902023af4a0788b727d6084c2fc8605002a50b43874015813e016c35e878b019d004e00783310046004c6658b950232179c0198e8b1d1a4b52009c00f01fe097412d82590202066c1988ebd0046004c33f869309ba135c3ec87570232498418b925705fe005400e810703d60e9a00ace891ba6397473d8e0b1d0a39f417e84aa8027003c0369243001e03fc12e81010006008c00981eb002a001a009c00f01fe096c12e95810662008c00d8021002613540bc92f1259a17b44514013803e004c003401b81fe096c0638ebd020203fc067825d0f1615cc4de85ac802b0014047806e801f005401181010002077c0ee801b002e495c013920f001e001a00ac4db09b2000400a80298e7e00b200ac029002a14940674015a48600a403c91f925ae04040ee800701fe0a2c06780c728c600bc290800d802e0054081800c80531d840149243023500a66b78110804f432c8dd82212311008e01180170a36000a011c5090202006c0008ebd0662008c0138029097e016c22f802b015212ec2af856307524b549488ccb11a6033a015c509003600040808023005212fc02d845f00ba054c0138ebd186a0cc400185750ae615b41d492d52522096c12e945911a64d0408f82890dee00ac09c851501da0f9c077402b876e000c01f8515072500a60808027003600041988ebd03d6199c33288a501fe096c3c58029097a05cc94184cd248a01c416784568053157c2cb80cf0cea2e52013c55d0ace038a011c5090036000408084dd004614d4046822a8047142400d800109ba332c26a84690662042ca07802a8037483c08081dd03be12fa007cecf0442003a009c4bf002e15c400782290061003e49491b68013442c24b9110800f008c00380090026003c92f80270202071c020801a80470024007801324be00a2003c00f0012004c92f802709b60024007801324be009c07f8269045a128475e8101038e066c003830b00463bd47658ebf1df2114430b81570cf201a431c90e10ff6499c42c888904121bac1c1838b2486490477f92891d41008e0048013001e497c0138101038e128407f822d1d7a001c01c830a802700240098ebd0001004e00480010046004c12e80fe8047002400082590772091c46b40138012) (q (ReplayFast.packedGroup 4 0x1394606806104de122c0f8400380020024002806d0dfa001c3c680430006007c06385ad007a043402b8059009e005c14e835d02ba53fc33088d5100e0712006c0150011002e00085b500590026000800f040200a4000800f040200144118007019e00240638013000a031c978843480130004007816e800f003c0048001800a000c00780010fb2136c26b803b000e503c5728e3d012e371a003c4db0006453471f80971b91000692b8000800b002c00285d10036001c001800f0002136c26b87d9001a005ca07851b1c7a088c6fa400d8016136c9b380048017002c00d800f194e1d4442a888d000a1e8c2e880070006031c978809b013a09f4268845d0a42503c08a800c8017006c00780831846001600d800f0066001427f8b95006e00647258314800b006c00580050eae1a44000869309ae0ee406785d515ba07b41a0853a800b002c00d800f111a08046fe810f0036003c1008dfd111a002c8fc874507520074a07811925d21344002401d9bfa223410083a9019e2b7420681ad18c9002e00d800f00161d0c3a980848017006c007801d000e000c44682011bfa2154042924527d64a44005809b022a011408682fb0db9007600d87d90001006e00a8be1000e000c0079257254e483c921807d0c221d7c55180670a4a005c24b809b0069) (ReplayFast.packedGroup 1 0x2480030002003c0058dfc800700241988005001e0004006888d00f6000c08a8bdb09364a4421386d908161f440088133059e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36640 : (runProg 6 (evenMask 217) (s36640,get4 s36640 0) p36640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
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
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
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
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 53] [40] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 24] [40] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6529 := (m.poolC false [24, 63] [40] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h56 h70 h78 h81 h90 h94 h102 h120 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u78 (R u70 Z282 70) 78) 102)
  have u72 := (R u102 (R u78 (R u70 Z288 70) 78) 102)
  have u66 := (R u102 (R u78 (R u70 Z291 70) 78) 102)
  have u86 := (R u102 (R u78 (R u70 Z293 70) 78) 102)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s36640 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,Z7441,(R u1 Z3 1)⟩,⟨Z1057,(R (R Z4784 u72 72) u86 86),Z1057,Z1057⟩,⟨Z1607,(R Z5370 u124 124),Z1607,Z1607⟩,⟨(R u113 Z2512 113),Z6348,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z344,Z3715,Z7565,Z344⟩,⟨Z1195,(R Z4871 u72 72),Z1195,Z1195⟩,⟨(R u107 Z1828 107),(R Z5502 u86 86),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2718 113),Z6654,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z607,(R (R Z4000 u72 72) u90 90),(R Z7657 u94 94),Z607⟩,⟨Z1327,Z4993,Z1327,Z1327⟩,⟨Z2044,(R Z5618 u90 90),Z2044,Z2044⟩,⟨Z2956,(R Z6855 u94 94),Z2956,Z2956⟩⟩,⟨⟨Z962,(R Z4448 u90 90),(R Z7778 u94 94),Z962⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5240 u90 90),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2245 43),Z5769,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3255,Z7215,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3553,(R Z7458 u94 94),(R u1 Z44 1)⟩,⟨Z1104,(R (R Z4803 u72 72) u86 86),Z1104,Z1104⟩,⟨Z1624,(R Z5420 u86 86),Z1624,Z1624⟩,⟨(R u113 Z2549 113),Z6426,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3764,Z7590,(R u16 Z373 16)⟩,⟨Z1215,Z4925,Z1215,Z1215⟩,⟨Z1863,Z5527,Z1863,Z1863⟩,⟨(R u56 Z2797 56),(R Z6755 u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4047 u72 72),Z7683,(R u78 (R u70 Z702 70) 78)⟩,⟨Z1388,Z5022,Z1388,Z1388⟩,⟨(R u102 Z2077 102),Z5656,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u107 Z3044 107),Z7069,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z992,Z4564,(R Z7794 u94 94),Z992⟩,⟨Z1507,Z5263,Z1507,Z1507⟩,⟨(R u45 Z2299 45),(R Z5844 u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u56 Z3284 56),(R Z7257 u94 94),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨Z139,Z3602,Z7483,Z139⟩,⟨Z1159,(R Z4825 u72 72),Z1159,Z1159⟩,⟨Z1658,(R Z5443 u86 86),Z1658,Z1658⟩,⟨(R u113 Z2602 113),Z6476,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z484 u14 14),Z3831,Z7607,(R Z484 u14 14)⟩,⟨Z1267,(R Z4952 u86 86),Z1267,Z1267⟩,⟨Z1887,Z5553,Z1887,Z1887⟩,⟨(R u56 Z2844 56),Z6800,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u16 Z785 16),Z4208,(R Z7704 u94 94),(R u16 Z785 16)⟩,⟨Z1412,Z5196,Z1412,Z1412⟩,⟨Z2197,Z5692,Z2197,Z2197⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7109 u94 94),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z1008,(R Z4684 u124 124),Z7836,Z1008⟩,⟨Z1572,Z5298,Z1572,Z1572⟩,⟨(R u109 Z2326 109),Z6015,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3351,Z7405,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z3642,(R Z7522 u94 94),(R (R Z189 u66 66) u72 72)⟩,⟨Z1179,(R Z4848 u72 72),Z1179,Z1179⟩,⟨Z1746,(R Z5467 u86 86),Z1746,Z1746⟩,⟨Z2648,(R Z6584 u94 94),Z2648,Z2648⟩⟩,⟨⟨(R u107 Z554 107),Z3880,Z7632,(R u107 Z554 107)⟩,⟨Z1311,Z4972,Z1311,Z1311⟩,⟨Z1996,(R Z5593 u90 90),Z1996,Z1996⟩,⟨(R u56 Z2860 56),Z6825,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z904,(R Z4332 u86 86),Z7743,Z904⟩,⟨Z1431,(R Z5217 u86 86),Z1431,Z1431⟩,⟨(R u107 Z2228 107),Z5724,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7148,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1029,(R Z4746 u72 72),Z1029,Z1029⟩,⟨Z1588,Z5330,Z1588,Z1588⟩,⟨Z2478,Z6298,Z2478,Z2478⟩,⟨Z3439,Z7423,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3517,Z7445,(R u1 Z9 1)⟩,⟨Z1068,(R Z4788 u72 72),Z1068,Z1068⟩,⟨Z1611,Z5381,Z1611,Z1611⟩,⟨(R u113 Z2518 113),(R Z6368 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3721,Z7570,(R (R Z348 u69 69) u72 72)⟩,⟨Z1200,(R (R Z4886 u72 72) u124 124),Z1200,Z1200⟩,⟨Z1840,(R Z5511 u90 90),Z1840,Z1840⟩,⟨(R u113 Z2726 113),Z6668,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4008 u72 72),Z7663,(R Z614 u80 80)⟩,⟨Z1360,Z5001,Z1360,Z1360⟩,⟨Z2049,(R Z5624 u90 90),Z2049,Z2049⟩,⟨(R Z2971 u62 62),Z6865,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z970,Z4472,(R Z7782 u94 94),Z970⟩,⟨Z1471,(R Z5246 u90 90),Z1471,Z1471⟩,⟨(R u43 Z2249 43),(R Z5780 u124 124),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3262,(R Z7229 u94 94),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3564,Z7464,(R u1 Z91 1)⟩,⟨Z1113,(R (R Z4808 u72 72) u86 86),Z1113,Z1113⟩,⟨(R u16 Z1628 16),(R Z5425 u86 86),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2553 113),Z6440,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z429,Z3773,Z7594,Z429⟩,⟨(R u56 Z1219 56),Z4931,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1870,Z5533,Z1870,Z1870⟩,⟨Z2831,Z6781,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z732 16),Z4068,(R Z7688 u94 94),(R u16 Z732 16)⟩,⟨Z1393,Z5028,Z1393,Z1393⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5662,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3065,Z7074,Z3065,Z3065⟩⟩,⟨⟨Z996,Z4588,Z7808,Z996⟩,⟨(R Z1514 u94 94),Z5270,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2307 45),(R Z5867 u124 124),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u126 Z3306 126),(R Z7261 u94 94),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨Z160,Z3610,Z7488,Z160⟩,⟨Z1163,(R (R Z4829 u72 72) u90 90),Z1163,Z1163⟩,⟨(R Z1673 u94 94),(R Z5449 u86 86),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2612 113),Z6490,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3848,Z7616,(R u78 Z492 78)⟩,⟨Z1279,(R Z4956 u86 86),Z1279,Z1279⟩,⟨(R u45 Z1904 45),(R Z5569 u124 124),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u56 Z2848 56),Z6808,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R u16 Z795 16),Z4220,Z7722,(R u16 Z795 16)⟩,⟨Z1416,Z5202,Z1416,Z1416⟩,⟨(R Z2204 u110 110),(R Z5699 u124 124),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u109 Z3145 109),(R Z7128 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1017,(R Z4728 u124 124),Z7844,Z1017⟩,⟨Z1576,(R Z5311 u124 124),Z1576,Z1576⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6124,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3382,Z7411,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3653,(R Z7532 u94 94),(R u1 Z206 1)⟩,⟨Z1183,(R Z4853 u72 72),Z1183,Z1183⟩,⟨(R u102 Z1768 102),(R Z5474 u86 86),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6594 u94 94),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z565,Z3884,Z7641,Z565⟩,⟨Z1315,Z4978,Z1315,Z1315⟩,⟨Z2020,(R Z5599 u90 90),Z2020,Z2020⟩,⟨(R u56 Z2866 56),(R Z6839 u94 94),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z908,(R Z4352 u86 86),Z7758,Z908⟩,⟨Z1435,Z5223,Z1435,Z1435⟩,⟨(R u107 Z2233 107),Z5737,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3229,Z7166,Z3229,Z3229⟩⟩,⟨⟨Z1033,(R (R Z4769 u72 72) u86 86),Z1033,Z1033⟩,⟨Z1592,Z5339,Z1592,Z1592⟩,⟨(R Z2486 u80 80),Z6310,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3465,Z7428,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3525,Z7450,(R u65 Z25 65)⟩,⟨(R (R (R Z1091 u69 69) u81 81) u86 86),(R Z4793 u72 72),(R (R (R Z1091 u69 69) u81 81) u86 86),(R (R (R Z1091 u69 69) u81 81) u86 86)⟩,⟨Z1615,(R Z5400 u124 124),Z1615,Z1615⟩,⟨(R u49 Z2524 49),Z6404,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z359,Z3739,Z7574,Z359⟩,⟨Z1206,(R Z4893 u72 72),Z1206,Z1206⟩,⟨Z1850,(R Z5516 u90 90),Z1850,Z1850⟩,⟨(R u126 (R u102 Z2768 102) 126),Z6700,(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨Z618,(R Z4016 u72 72),Z7673,Z618⟩,⟨Z1371,Z5006,Z1371,Z1371⟩,⟨(R u56 Z2057 56),(R Z5637 u90 90),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2999,Z6872,Z2999,Z2999⟩⟩,⟨⟨(R Z983 u81 81),Z4520,(R Z7786 u94 94),(R Z983 u81 81)⟩,⟨Z1488,Z5252,Z1488,Z1488⟩,⟨(R u107 Z2269 107),(R Z5799 u124 124),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3270,Z7240,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3578,Z7469,(R u65 Z116 65)⟩,⟨Z1150,(R Z4814 u72 72),Z1150,Z1150⟩,⟨Z1636,(R (R Z5431 u86 86) u90 90),Z1636,Z1636⟩,⟨(R u113 Z2558 113),Z6449,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3811,(R Z7599 u94 94),(R u65 Z446 65)⟩,⟨Z1232,(R Z4937 u86 86),Z1232,Z1232⟩,⟨Z1879,(R Z5539 u124 124),Z1879,Z1879⟩,⟨(R Z2835 u120 120),Z6786,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z772 u80 80),Z4088,Z7696,(R Z772 u80 80)⟩,⟨Z1400,(R Z5044 u124 124),Z1400,Z1400⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5669 u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3074,Z7079,Z3074,Z3074⟩⟩,⟨⟨Z1000,Z4620,Z7816,Z1000⟩,⟨Z1520,Z5276,Z1520,Z1520⟩,⟨(R u45 Z2312 45),Z5984,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3321,Z7271,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z165,Z3617,Z7496,Z165⟩,⟨Z1167,(R (R (R Z4835 u72 72) u90 90) u124 124),Z1167,Z1167⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5455 u86 86),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2617 113),Z6529,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3860,Z7623,(R u43 Z519 43)⟩,⟨(R (R Z1301 u81 81) u90 90),(R Z4961 u86 86),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨(R u102 (R u70 Z1973 70) 102),Z5576,(R u102 (R u70 Z1973 70) 102),(R u102 (R u70 Z1973 70) 102)⟩,⟨(R u56 Z2852 56),Z6813,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u16 (R Z801 u14 14) 16),(R Z4244 u124 124),(R Z7733 u94 94),(R u16 (R Z801 u14 14) 16)⟩,⟨Z1420,(R Z5208 u86 86),Z1420,Z1420⟩,⟨(R u43 Z2213 43),Z5710,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 Z3185 126),(R Z7137 u94 94),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z1021,(R Z4737 u72 72),Z1021,Z1021⟩,⟨Z1580,(R Z5316 u86 86),Z1580,Z1580⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6140,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3392,Z7415,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z309,Z3680,(R Z7536 u94 94),Z309⟩,⟨Z1187,(R Z4859 u72 72),Z1187,Z1187⟩,⟨(R u43 Z1792 43),(R Z5480 u86 86),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z6600 u94 94),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z577 16),(R Z3976 u72 72),Z7647,(R u16 Z577 16)⟩,⟨Z1319,(R Z4982 u90 90),Z1319,Z1319⟩,⟨Z2025,(R (R Z5605 u90 90) u124 124),Z2025,Z2025⟩,⟨(R u113 Z2921 113),Z6847,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u90 90),Z4384,(R Z7769 u94 94),(R (R (R Z933 u66 66) u81 81) u90 90)⟩,⟨Z1444,Z5228,Z1444,Z1444⟩,⟨(R u107 Z2237 107),(R Z5744 u124 124),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3236,(R Z7193 u94 94),Z3236,Z3236⟩⟩,⟨⟨Z1037,(R Z4773 u72 72),Z1037,Z1037⟩,⟨Z1599,(R Z5345 u90 90),Z1599,Z1599⟩,⟨(R u49 Z2495 49),Z6320,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3491,Z7432,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3543,(R Z7454 u94 94),(R u1 Z37 1)⟩,⟨Z1097,(R (R Z4799 u72 72) u86 86),Z1097,Z1097⟩,⟨Z1619,Z5411,Z1619,Z1619⟩,⟨(R u49 Z2529 49),(R Z6416 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z363,Z3760,(R Z7579 u94 94),Z363⟩,⟨(R u56 Z1210 56),Z4921,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1856,Z5522,Z1856,Z1856⟩,⟨(R u56 Z2790 56),(R Z6739 u94 94),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4031 u72 72),Z7678,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1382,Z5012,Z1382,Z1382⟩,⟨Z2067,(R (R Z5644 u90 90) u124 124),Z2067,Z2067⟩,⟨(R u43 Z3018 43),Z6878,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z988 u81 81),(R Z4544 u124 124),(R Z7790 u94 94),(R Z988 u81 81)⟩,⟨Z1503,Z5258,Z1503,Z1503⟩,⟨(R u107 Z2275 107),Z5810,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3274,(R Z7248 u94 94),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,Z7478,(R u65 Z126 65)⟩,⟨Z1154,(R Z4819 u72 72),Z1154,Z1154⟩,⟨(R u16 Z1641 16),(R (R Z5437 u86 86) u90 90),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2579 49),Z6462,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z469,Z3826,(R Z7603 u94 94),Z469⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),Z4943,(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨Z1883,Z5546,Z1883,Z1883⟩,⟨Z2839,Z6790,Z2839,Z2839⟩⟩,⟨⟨Z776,Z4120,(R Z7700 u94 94),Z776⟩,⟨Z1408,(R Z5055 u124 124),Z1408,Z1408⟩,⟨Z2175,(R Z5677 u124 124),Z2175,Z2175⟩,⟨Z3078,Z7097,Z3078,Z3078⟩⟩,⟨⟨Z1004,(R Z4663 u124 124),Z7828,Z1004⟩,⟨(R Z1540 u14 14),(R Z5282 u124 124),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u109 Z2322 109),Z6008,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3328,Z7398,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z176,Z3633,(R Z7503 u94 94),Z176⟩,⟨Z1175,(R Z4840 u72 72),Z1175,Z1175⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5461 u86 86) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u56 Z2639 56),(R Z6572 u94 94),(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨(R u107 Z545 107),Z3864,Z7627,(R u107 Z545 107)⟩,⟨(R Z1306 u81 81),Z4967,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u102 (R u70 Z1982 70) 102),(R Z5587 u90 90),(R u102 (R u70 Z1982 70) 102),(R u102 (R u70 Z1982 70) 102)⟩,⟨(R u56 Z2856 56),(R Z6820 u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4296,(R Z7737 u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1425,(R Z5212 u86 86),Z1425,Z1425⟩,⟨(R u43 Z2224 43),Z5718,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R Z7141 u94 94),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨Z1025,(R Z4741 u72 72),Z1025,Z1025⟩,⟨Z1584,(R Z5322 u86 86),Z1584,Z1584⟩,⟨Z2435,Z6182,Z2435,Z2435⟩,⟨Z3418,Z7419,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z323,Z3686,Z7553,Z323⟩,⟨Z1191,(R (R Z4865 u72 72) u124 124),Z1191,Z1191⟩,⟨(R u107 Z1815 107),(R Z5493 u86 86),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2688 49),Z6628,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z594,(R (R Z3992 u72 72) u86 86),(R Z7653 u94 94),Z594⟩,⟨Z1323,(R (R Z4988 u90 90) u124 124),Z1323,Z1323⟩,⟨Z2035,(R Z5611 u90 90),Z2035,Z2035⟩,⟨(R u113 Z2937 113),(R Z6851 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z957,(R Z4424 u90 90),(R Z7773 u94 94),Z957⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5235 u90 90),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2241 107),Z5755,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3242,Z7199,Z3242,Z3242⟩⟩,⟨⟨Z1041,(R Z4778 u72 72),Z1041,Z1041⟩,⟨Z1603,Z5356,Z1603,Z1603⟩,⟨(R u113 Z2507 113),Z6332,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3498,Z7436,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,Z7442,(R u1 Z4 1)⟩,⟨Z1063,(R Z4785 u72 72),Z1063,Z1063⟩,⟨Z1608,Z5375,Z1608,Z1608⟩,⟨(R u113 Z2513 113),Z6350,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z345,Z3716,Z7567,Z345⟩,⟨Z1196,(R (R Z4873 u72 72) u124 124),Z1196,Z1196⟩,⟨(R u107 Z1830 107),(R (R Z5507 u86 86) u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2719 113),Z6656,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z611,(R Z4003 u72 72),(R Z7658 u94 94),Z611⟩,⟨Z1330,Z4996,Z1330,Z1330⟩,⟨Z2046,(R Z5619 u90 90),Z2046,Z2046⟩,⟨Z2962,Z6857,Z2962,Z2962⟩⟩,⟨⟨Z967,(R Z4452 u90 90),(R Z7779 u94 94),Z967⟩,⟨Z1466,(R Z5241 u90 90),Z1466,Z1466⟩,⟨(R u43 Z2246 43),(R Z5771 u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3258,Z7216,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3555,(R Z7459 u94 94),(R u1 Z45 1)⟩,⟨Z1106,(R (R Z4804 u72 72) u86 86),Z1106,Z1106⟩,⟨Z1625,(R Z5421 u86 86),Z1625,Z1625⟩,⟨(R u113 Z2550 113),Z6430,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z376 u6 6),Z3765,Z7591,(R Z376 u6 6)⟩,⟨(R u56 Z1216 56),Z4926,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1866,(R Z5529 u124 124),Z1866,Z1866⟩,⟨Z2801,Z6758,Z2801,Z2801⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R Z4048 u72 72),Z7684,(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1389,Z5023,Z1389,Z1389⟩,⟨Z2080,Z5657,Z2080,Z2080⟩,⟨(R u107 Z3045 107),Z7070,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z993,Z4568,(R Z7795 u94 94),Z993⟩,⟨Z1509,(R Z5265 u124 124),Z1509,Z1509⟩,⟨(R u45 Z2300 45),(R Z5851 u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 Z3293 126),(R Z7258 u94 94),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨Z141,Z3606,Z7484,Z141⟩,⟨Z1160,(R (R Z4826 u72 72) u90 90),Z1160,Z1160⟩,⟨Z1660,(R Z5445 u86 86),Z1660,Z1660⟩,⟨(R u113 Z2603 113),Z6478,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z485 u14 14),Z3835,Z7608,(R Z485 u14 14)⟩,⟨Z1275,(R (R Z4953 u86 86) u90 90),Z1275,Z1275⟩,⟨Z1888,Z5554,Z1888,Z1888⟩,⟨(R u56 Z2845 56),Z6801,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R u16 Z786 16),Z4212,Z7707,(R u16 Z786 16)⟩,⟨Z1413,Z5198,Z1413,Z1413⟩,⟨Z2201,Z5693,Z2201,Z2201⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7115,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z1009,Z4692,Z7837,Z1009⟩,⟨Z1573,Z5302,Z1573,Z1573⟩,⟨(R u109 Z2327 109),Z6118,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3352,Z7406,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z3649,Z7526,(R (R Z190 u66 66) u72 72)⟩,⟨Z1180,(R Z4849 u72 72),Z1180,Z1180⟩,⟨(R Z1754 u38 38),(R Z5468 u86 86),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2652,(R Z6586 u94 94),Z2652,Z2652⟩⟩,⟨⟨(R u107 Z556 107),Z3881,Z7633,(R u107 Z556 107)⟩,⟨Z1312,Z4973,Z1312,Z1312⟩,⟨Z2006,(R (R Z5595 u90 90) u124 124),Z2006,Z2006⟩,⟨(R u56 Z2861 56),(R Z6830 u94 94),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z905,(R Z4336 u86 86),Z7744,Z905⟩,⟨Z1432,(R (R Z5219 u86 86) u124 124),Z1432,Z1432⟩,⟨(R u107 Z2229 107),Z5732,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3211,Z7158,Z3211,Z3211⟩⟩,⟨⟨Z1030,(R (R Z4748 u72 72) u124 124),Z1030,Z1030⟩,⟨Z1589,Z5334,Z1589,Z1589⟩,⟨(R (R Z2483 u80 80) u110 110),Z6300,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3460,Z7424,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3519,Z7447,(R u1 Z14 1)⟩,⟨Z1083,(R Z4789 u72 72),Z1083,Z1083⟩,⟨Z1612,Z5385,Z1612,Z1612⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6380,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3722,Z7571,(R (R Z349 u69 69) u72 72)⟩,⟨Z1201,(R Z4888 u72 72),Z1201,Z1201⟩,⟨Z1841,(R Z5512 u90 90),Z1841,Z1841⟩,⟨Z2731,Z6670,Z2731,Z2731⟩⟩,⟨⟨Z615,(R Z4011 u72 72),Z7667,Z615⟩,⟨Z1361,Z5002,Z1361,Z1361⟩,⟨Z2054,(R Z5632 u90 90),Z2054,Z2054⟩,⟨(R u126 Z2978 126),Z6869,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z971,Z4488,(R Z7783 u94 94),Z971⟩,⟨Z1477,Z5247,Z1477,Z1477⟩,⟨(R u43 Z2250 43),Z5782,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3263,Z7234,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3572,Z7465,(R u1 Z100 1)⟩,⟨(R Z1119 u6 6),(R (R (R Z4810 u72 72) u86 86) u124 124),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1630,(R Z5426 u86 86),Z1630,Z1630⟩,⟨(R u113 Z2555 113),Z6442,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3774,Z7596,(R u65 Z434 65)⟩,⟨(R u56 Z1220 56),Z4932,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1873,Z5535,Z1873,Z1873⟩,⟨Z2832,Z6783,Z2832,Z2832⟩⟩,⟨⟨Z750,(R Z4072 u90 90),Z7691,Z750⟩,⟨Z1395,(R Z5039 u124 124),Z1395,Z1395⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5663,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z3067,Z7076,Z3067,Z3067⟩⟩,⟨⟨Z997,Z4600,Z7810,Z997⟩,⟨(R Z1515 u94 94),Z5271,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2309 45),Z5972,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3315 u120 120) u124 124),(R Z7263 u94 94),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Z161,Z3613,Z7491,Z161⟩,⟨Z1164,(R (R Z4831 u72 72) u90 90),Z1164,Z1164⟩,⟨(R (R Z1674 u80 80) u94 94),(R (R Z5451 u86 86) u124 124),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2613 113),Z6492,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3854,Z7618,(R u78 Z498 78)⟩,⟨Z1292,(R Z4957 u86 86),Z1292,Z1292⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5571,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u56 Z2849 56),(R Z6809 u94 94),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R u16 Z796 16),Z4228,Z7725,(R u16 Z796 16)⟩,⟨Z1417,Z5203,Z1417,Z1417⟩,⟨(R Z2206 u110 110),Z5701,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u109 Z3147 109),Z7132,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1018,(R Z4734 u72 72),Z7847,Z1018⟩,⟨Z1577,(R Z5313 u86 86),Z1577,Z1577⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6134 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3384,Z7412,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3654,(R Z7533 u94 94),(R u1 Z207 1)⟩,⟨Z1184,(R Z4854 u72 72),Z1184,Z1184⟩,⟨(R Z1781 u66 66),(R Z5475 u86 86),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6597 u94 94),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z570 16),Z3885,Z7642,(R u16 Z570 16)⟩,⟨Z1316,(R Z4979 u90 90),Z1316,Z1316⟩,⟨Z2021,(R Z5601 u90 90),Z2021,Z2021⟩,⟨Z2893,Z6842,Z2893,Z2893⟩⟩,⟨⟨(R (R (R (R Z930 u66 66) u81 81) u86 86) u90 90),(R Z4368 u86 86),Z7759,(R (R (R (R Z930 u66 66) u81 81) u86 86) u90 90)⟩,⟨Z1437,Z5224,Z1437,Z1437⟩,⟨(R u107 Z2234 107),Z5738,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3232,Z7190,Z3232,Z3232⟩⟩,⟨⟨Z1034,(R Z4770 u72 72),Z1034,Z1034⟩,⟨Z1593,(R Z5341 u90 90),Z1593,Z1593⟩,⟨(R u49 Z2490 49),Z6312,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3472,Z7429,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3530,Z7451,(R u65 Z27 65)⟩,⟨(R (R (R Z1093 u69 69) u81 81) u86 86),(R Z4794 u72 72),(R (R (R Z1093 u69 69) u81 81) u86 86),(R (R (R Z1093 u69 69) u81 81) u86 86)⟩,⟨Z1616,Z5402,Z1616,Z1616⟩,⟨(R u49 Z2525 49),Z6406,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z360,Z3756,Z7575,Z360⟩,⟨Z1207,(R (R Z4895 u72 72) u124 124),Z1207,Z1207⟩,⟨Z1851,(R (R Z5518 u90 90) u124 124),Z1851,Z1851⟩,⟨(R u126 (R u102 Z2777 102) 126),Z6708,(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4023 u72 72),Z7674,(R u45 Z634 45)⟩,⟨Z1374,Z5007,Z1374,Z1374⟩,⟨Z2058,(R Z5638 u90 90),Z2058,Z2058⟩,⟨(R u43 Z3005 43),Z6873,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z984 u81 81),Z4528,(R Z7787 u94 94),(R Z984 u81 81)⟩,⟨Z1489,Z5253,Z1489,Z1489⟩,⟨(R u107 Z2270 107),Z5802,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3271,Z7242,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3579,Z7474,(R u65 Z117 65)⟩,⟨Z1151,(R Z4815 u72 72),Z1151,Z1151⟩,⟨(R u16 Z1637 16),(R (R Z5432 u86 86) u90 90),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2574,Z6456,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z449 65),Z3813,(R Z7600 u94 94),(R u65 Z449 65)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),Z4938,(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120)⟩,⟨Z1880,Z5541,Z1880,Z1880⟩,⟨(R Z2836 u120 120),Z6787,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R Z773 u80 80),Z4096,(R Z7697 u94 94),(R Z773 u80 80)⟩,⟨Z1401,Z5046,Z1401,Z1401⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5671,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3075,(R Z7086 u94 94),Z3075,Z3075⟩⟩,⟨⟨Z1001,Z4652,Z7817,Z1001⟩,⟨Z1521,Z5278,Z1521,Z1521⟩,⟨(R u109 Z2319 109),Z5992,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3322,Z7278,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z166,Z3619,Z7499,Z166⟩,⟨Z1168,(R (R Z4837 u72 72) u90 90),Z1168,Z1168⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5457 u86 86),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2626,Z6548,Z2626,Z2626⟩⟩,⟨⟨(R u43 Z522 43),Z3861,Z7624,(R u43 Z522 43)⟩,⟨(R (R Z1302 u81 81) u90 90),(R (R Z4963 u86 86) u124 124),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R u102 Z1975 102),(R Z5578 u124 124),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u56 Z2853 56),Z6814,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4252,(R Z7734 u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1421,(R (R Z5209 u86 86) u90 90),Z1421,Z1421⟩,⟨(R u43 Z2214 43),Z5712,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z3186 126),(R Z7138 u94 94),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z1022,(R (R Z4738 u72 72) u90 90),Z1022,Z1022⟩,⟨Z1581,(R Z5317 u86 86),Z1581,Z1581⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6148,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3399,Z7416,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z310,Z3682,(R Z7538 u94 94),Z310⟩,⟨Z1188,(R Z4861 u72 72),Z1188,Z1188⟩,⟨(R u43 Z1793 43),(R Z5488 u86 86),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R (R Z2680 u120 120) u124 124),Z6612,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z579,(R Z3983 u72 72),Z7648,Z579⟩,⟨Z1320,(R Z4984 u90 90),Z1320,Z1320⟩,⟨Z2026,(R Z5607 u90 90),Z2026,Z2026⟩,⟨(R u113 Z2928 113),(R Z6848 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R (R Z934 u66 66) u81 81) u86 86) u90 90),Z4400,(R Z7770 u94 94),(R (R (R (R Z934 u66 66) u81 81) u86 86) u90 90)⟩,⟨Z1445,Z5230,Z1445,Z1445⟩,⟨(R u107 Z2238 107),Z5746,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3237,Z7194,Z3237,Z3237⟩⟩,⟨⟨Z1038,(R Z4774 u72 72),Z1038,Z1038⟩,⟨Z1600,(R Z5347 u90 90),Z1600,Z1600⟩,⟨(R u49 Z2499 49),Z6322,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3493,Z7433,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3545,(R Z7455 u94 94),(R u1 Z38 1)⟩,⟨Z1099,(R (R (R Z4800 u72 72) u86 86) u90 90),Z1099,Z1099⟩,⟨Z1620,(R Z5416 u124 124),Z1620,Z1620⟩,⟨(R u49 Z2530 49),Z6418,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u16 Z370 16),Z3761,Z7587,(R u16 Z370 16)⟩,⟨(R u56 Z1211 56),(R Z4922 u86 86),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1858,Z5523,Z1858,Z1858⟩,⟨(R u56 Z2791 56),Z6742,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4032 u72 72),Z7679,(R u109 Z657 109)⟩,⟨Z1383,Z5016,Z1383,Z1383⟩,⟨(R u56 Z2068 56),(R Z5646 u90 90),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u107 Z3037 107),Z7038,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z989,Z4552,(R Z7791 u94 94),Z989⟩,⟨Z1504,Z5259,Z1504,Z1504⟩,⟨(R u107 Z2277 107),(R Z5815 u124 124),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u56 Z3281 56),Z7251,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,Z7479,(R u65 Z127 65)⟩,⟨Z1155,(R Z4820 u72 72),Z1155,Z1155⟩,⟨(R u16 Z1642 16),(R (R Z5438 u86 86) u90 90),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2588 49),Z6464,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z475,Z3828,(R Z7604 u94 94),Z475⟩,⟨Z1254,Z4945,Z1254,Z1254⟩,⟨Z1884,(R Z5548 u124 124),Z1884,Z1884⟩,⟨(R u56 Z2841 56),Z6793,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u16 Z782 16),Z4192,(R Z7701 u94 94),(R u16 Z782 16)⟩,⟨Z1409,(R Z5193 u86 86),Z1409,Z1409⟩,⟨Z2177,Z5679,Z2177,Z2177⟩,⟨Z3105,(R Z7098 u94 94),Z3105,Z3105⟩⟩,⟨⟨Z1005,(R Z4664 u124 124),Z7833,Z1005⟩,⟨(R Z1541 u62 62),Z5284,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u109 Z2323 109),Z6012,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3335,Z7399,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z177,Z3635,Z7507,Z177⟩,⟨Z1176,(R Z4843 u72 72),Z1176,Z1176⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5463 u86 86),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u56 Z2645 56),(R Z6578 u94 94),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u107 Z547 107),Z3866,Z7628,(R u107 Z547 107)⟩,⟨Z1308,Z4968,Z1308,Z1308⟩,⟨(R u102 (R u70 Z1985 70) 102),(R Z5588 u90 90),(R u102 (R u70 Z1985 70) 102),(R u102 (R u70 Z1985 70) 102)⟩,⟨(R u56 Z2857 56),Z6822,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z883,(R Z4304 u124 124),(R Z7738 u94 94),Z883⟩,⟨Z1426,(R Z5213 u86 86),Z1426,Z1426⟩,⟨(R u43 Z2225 43),Z5719,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R Z7142 u94 94),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1026,(R Z4742 u72 72),Z1026,Z1026⟩,⟨Z1585,(R (R Z5324 u86 86) u124 124),Z1585,Z1585⟩,⟨(R u16 Z2451 16),Z6191,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3432,Z7420,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z324,Z3688,Z7556,Z324⟩,⟨Z1192,(R Z4867 u72 72),Z1192,Z1192⟩,⟨(R u107 Z1818 107),(R Z5494 u86 86),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2694 49),Z6632,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z599,(R Z3995 u72 72),(R Z7654 u94 94),Z599⟩,⟨Z1324,(R Z4990 u90 90),Z1324,Z1324⟩,⟨Z2038,(R Z5612 u90 90),Z2038,Z2038⟩,⟨Z2942,(R Z6852 u94 94),Z2942,Z2942⟩⟩,⟨⟨Z958,(R Z4428 u90 90),(R Z7775 u94 94),Z958⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5236 u90 90),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨Z2242,Z5756,Z2242,Z2242⟩,⟨Z3244,Z7200,Z3244,Z3244⟩⟩,⟨⟨Z1042,(R Z4779 u72 72),Z1042,Z1042⟩,⟨Z1604,Z5358,Z1604,Z1604⟩,⟨(R u113 Z2508 113),Z6334,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3500,Z7437,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3510,Z7443,(R u1 Z5 1)⟩,⟨Z1064,(R (R Z4786 u72 72) u90 90),Z1064,Z1064⟩,⟨Z1609,Z5377,Z1609,Z1609⟩,⟨(R u113 Z2515 113),Z6356,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z346,Z3718,Z7568,Z346⟩,⟨Z1197,(R Z4875 u72 72),Z1197,Z1197⟩,⟨Z1833,(R Z5509 u90 90),Z1833,Z1833⟩,⟨(R u113 Z2720 113),Z6664,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4004 u72 72),(R Z7659 u94 94),(R Z612 u80 80)⟩,⟨Z1331,Z4997,Z1331,Z1331⟩,⟨Z2047,(R Z5620 u90 90),Z2047,Z2047⟩,⟨Z2966,Z6859,Z2966,Z2966⟩⟩,⟨⟨Z968,(R (R Z4460 u90 90) u124 124),(R Z7780 u94 94),Z968⟩,⟨Z1467,(R Z5242 u90 90),Z1467,Z1467⟩,⟨(R u43 Z2247 43),Z5773,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3260,Z7219,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z88,Z3557,(R Z7460 u94 94),Z88⟩,⟨Z1108,(R (R Z4806 u72 72) u86 86),Z1108,Z1108⟩,⟨Z1626,(R Z5422 u86 86),Z1626,Z1626⟩,⟨(R u113 Z2551 113),Z6434,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z406,Z3767,Z7592,Z406⟩,⟨(R u56 Z1217 56),Z4927,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1867,Z5531,Z1867,Z1867⟩,⟨Z2807,Z6779,Z2807,Z2807⟩⟩,⟨⟨Z724,Z4056,Z7686,Z724⟩,⟨Z1390,Z5024,Z1390,Z1390⟩,⟨(R u102 Z2086 102),Z5658,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R Z3047 u124 124),Z7072,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z994,Z4572,(R Z7796 u94 94),Z994⟩,⟨Z1510,Z5267,Z1510,Z1510⟩,⟨(R u45 Z2301 45),Z5856,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 Z3294 126),(R Z7259 u94 94),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨Z156,Z3608,Z7485,Z156⟩,⟨Z1161,(R (R Z4827 u72 72) u90 90),Z1161,Z1161⟩,⟨Z1669,(R Z5447 u86 86),Z1669,Z1669⟩,⟨(R u113 Z2604 113),Z6480,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3843,Z7612,(R u78 Z486 78)⟩,⟨Z1276,(R Z4954 u86 86),Z1276,Z1276⟩,⟨Z1889,(R Z5556 u124 124),Z1889,Z1889⟩,⟨(R u56 Z2846 56),Z6802,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u16 Z787 16),Z4215,Z7711,(R u16 Z787 16)⟩,⟨Z1414,Z5199,Z1414,Z1414⟩,⟨(R Z2202 u110 110),(R Z5695 u124 124),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7119 u94 94),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z1015,(R Z4700 u124 124),Z7839,Z1015⟩,⟨Z1574,(R Z5304 u124 124),Z1574,Z1574⟩,⟨(R (R u109 Z2328 109) u110 110),Z6120,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3357,Z7407,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3651,Z7527,(R Z191 u66 66)⟩,⟨Z1181,(R Z4850 u72 72),Z1181,Z1181⟩,⟨Z1755,(R (R Z5470 u86 86) u124 124),Z1755,Z1755⟩,⟨Z2664,(R Z6588 u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u107 Z557 107),Z3882,(R Z7634 u94 94),(R u107 Z557 107)⟩,⟨Z1313,Z4974,Z1313,Z1313⟩,⟨Z2017,(R Z5597 u90 90),Z2017,Z2017⟩,⟨(R u56 Z2864 56),Z6833,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z906,(R Z4344 u86 86),Z7750,Z906⟩,⟨Z1433,(R Z5221 u86 86),Z1433,Z1433⟩,⟨(R u107 Z2230 107),Z5733,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3220,Z7159,Z3220,Z3220⟩⟩,⟨⟨Z1031,(R Z4750 u72 72),Z1031,Z1031⟩,⟨Z1590,Z5335,Z1590,Z1590⟩,⟨(R (R Z2484 u80 80) u110 110),Z6302,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3463,(R Z7425 u94 94),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3521,Z7448,(R u1 Z16 1)⟩,⟨(R (R (R Z1089 u69 69) u81 81) u86 86),(R Z4790 u72 72),(R (R (R Z1089 u69 69) u81 81) u86 86),(R (R (R Z1089 u69 69) u81 81) u86 86)⟩,⟨Z1613,(R Z5387 u124 124),Z1613,Z1613⟩,⟨Z2522,Z6384,Z2522,Z2522⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3724,Z7572,(R (R Z350 u69 69) u72 72)⟩,⟨Z1203,(R Z4889 u72 72),Z1203,Z1203⟩,⟨Z1847,(R Z5514 u90 90),Z1847,Z1847⟩,⟨Z2734,Z6672,Z2734,Z2734⟩⟩,⟨⟨(R Z616 u80 80),(R Z4012 u72 72),Z7668,(R Z616 u80 80)⟩,⟨Z1362,Z5003,Z1362,Z1362⟩,⟨(R u56 Z2055 56),(R Z5633 u90 90),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u126 Z2989 126),Z6870,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z979,Z4496,(R Z7784 u94 94),Z979⟩,⟨Z1481,Z5248,Z1481,Z1481⟩,⟨(R u43 Z2251 43),(R Z5787 u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3264,Z7238,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3574,Z7467,(R u1 Z104 1)⟩,⟨Z1148,(R (R Z4812 u72 72) u86 86),Z1148,Z1148⟩,⟨(R u16 Z1631 16),(R (R Z5428 u86 86) u124 124),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2556 113),Z6446,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3793,(R Z7597 u94 94),(R u65 Z437 65)⟩,⟨(R u56 Z1221 56),(R Z4934 u124 124),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1876,Z5536,Z1876,Z1876⟩,⟨Z2833,(R Z6784 u94 94),Z2833,Z2833⟩⟩,⟨⟨Z764,Z4080,Z7694,Z764⟩,⟨Z1397,Z5041,Z1397,Z1397⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5665,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3070,Z7077,Z3070,Z3070⟩⟩,⟨⟨Z998,Z4604,Z7811,Z998⟩,⟨(R Z1516 u94 94),Z5272,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2310 45),Z5976,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3317,(R Z7264 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z162,Z3614,(R Z7492 u94 94),Z162⟩,⟨Z1165,(R (R Z4832 u72 72) u90 90),Z1165,Z1165⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5453 u86 86),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2614 113),(R Z6498 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z3858,Z7619,(R (R Z509 u66 66) u90 90)⟩,⟨Z1293,(R Z4959 u86 86),Z1293,Z1293⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5572,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u56 Z2850 56),Z6810,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u16 Z797 16),Z4232,Z7730,(R u16 Z797 16)⟩,⟨Z1418,(R Z5205 u124 124),Z1418,Z1418⟩,⟨(R u43 Z2211 43),(R Z5706 u124 124),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u109 Z3150 109),Z7133,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1019,(R Z4735 u72 72),Z1019,Z1019⟩,⟨Z1578,(R (R Z5314 u86 86) u90 90),Z1578,Z1578⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6136 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3385,Z7413,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z300,Z3656,(R Z7534 u94 94),Z300⟩,⟨Z1185,(R (R Z4856 u72 72) u124 124),Z1185,Z1185⟩,⟨Z1784,(R Z5476 u86 86),Z1784,Z1784⟩,⟨(R Z2677 u120 120),(R Z6598 u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u16 Z571 16),Z3886,(R Z7643 u94 94),(R u16 Z571 16)⟩,⟨Z1317,(R Z4980 u90 90),Z1317,Z1317⟩,⟨Z2022,(R Z5602 u90 90),Z2022,Z2022⟩,⟨(R u49 Z2902 49),Z6843,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R (R Z931 u81 81) u86 86) u90 90),(R Z4372 u90 90),Z7763,(R (R (R Z931 u81 81) u86 86) u90 90)⟩,⟨Z1438,Z5225,Z1438,Z1438⟩,⟨(R u107 Z2235 107),(R Z5740 u124 124),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3234,Z7191,Z3234,Z3234⟩⟩,⟨⟨Z1035,(R (R Z4771 u72 72) u90 90),Z1035,Z1035⟩,⟨Z1594,(R Z5342 u90 90),Z1594,Z1594⟩,⟨(R u49 Z2491 49),(R Z6314 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3488,Z7430,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3536,Z7452,(R u65 Z32 65)⟩,⟨(R (R Z1094 u69 69) u81 81),(R (R Z4796 u72 72) u124 124),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1617,(R Z5405 u124 124),Z1617,Z1617⟩,⟨(R u49 Z2526 49),Z6410,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3758,Z7576,(R u16 Z361 16)⟩,⟨(R u56 Z1208 56),(R Z4897 u72 72),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1852,(R Z5520 u90 90),Z1852,Z1852⟩,⟨Z2787,Z6733,Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4024 u72 72),Z7675,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1377,(R Z5009 u124 124),Z1377,Z1377⟩,⟨(R u56 Z2059 56),(R (R Z5640 u90 90) u124 124),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u43 Z3009 43),Z6874,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z985 u81 81),Z4532,(R Z7788 u94 94),(R Z985 u81 81)⟩,⟨Z1490,(R Z5255 u124 124),Z1490,Z1490⟩,⟨(R u107 Z2272 107),Z5806,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u56 Z3272 56),Z7246,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3582,Z7475,(R u65 Z118 65)⟩,⟨Z1152,(R Z4816 u72 72),Z1152,Z1152⟩,⟨Z1638,(R (R Z5433 u86 86) u90 90),Z1638,Z1638⟩,⟨Z2575,(R Z6458 u94 94),Z2575,Z2575⟩⟩,⟨⟨Z455,Z3817,(R Z7601 u94 94),Z455⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),(R Z4939 u90 90),(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨Z1881,Z5542,Z1881,Z1881⟩,⟨(R Z2837 u120 120),Z6788,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R Z774 u80 80),Z4104,(R Z7698 u94 94),(R Z774 u80 80)⟩,⟨Z1403,(R Z5048 u124 124),Z1403,Z1403⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5674,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3076,Z7091,Z3076,Z3076⟩⟩,⟨⟨Z1002,Z4656,Z7818,Z1002⟩,⟨Z1524,Z5279,Z1524,Z1524⟩,⟨(R u109 Z2320 109),(R Z5994 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3325,Z7286,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z167,Z3620,Z7500,Z167⟩,⟨Z1172,(R Z4838 u72 72),Z1172,Z1172⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5458 u86 86),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2628,Z6552,Z2628,Z2628⟩⟩,⟨⟨(R u43 Z531 43),Z3862,Z7625,(R u43 Z531 43)⟩,⟨(R (R Z1304 u81 81) u90 90),(R Z4965 u86 86),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u102 (R u70 Z1976 70) 102),Z5580,(R u102 (R u70 Z1976 70) 102),(R u102 (R u70 Z1976 70) 102)⟩,⟨(R u56 Z2854 56),Z6815,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4263 u90 90),(R Z7735 u94 94),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1422,(R Z5210 u86 86),Z1422,Z1422⟩,⟨(R u43 Z2222 43),(R Z5714 u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 Z3189 126),(R Z7139 u94 94),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z1023,(R Z4739 u72 72),Z1023,Z1023⟩,⟨Z1582,(R Z5318 u86 86),Z1582,Z1582⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6160,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3403,Z7417,Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z320,Z3683,Z7542,Z320⟩,⟨Z1189,(R Z4862 u72 72),Z1189,Z1189⟩,⟨(R u43 Z1802 43),(R Z5489 u86 86),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2681,Z6618,Z2681,Z2681⟩⟩,⟨⟨(R u16 Z582 16),(R Z3984 u72 72),Z7650,(R u16 Z582 16)⟩,⟨Z1321,(R Z4985 u90 90),Z1321,Z1321⟩,⟨Z2029,(R Z5608 u90 90),Z2029,Z2029⟩,⟨(R u113 Z2930 113),(R Z6849 u94 94),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z936,Z4404,(R Z7771 u94 94),Z936⟩,⟨Z1447,(R Z5232 u124 124),Z1447,Z1447⟩,⟨(R u107 Z2239 107),(R Z5751 u124 124),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3238,Z7196,Z3238,Z3238⟩⟩,⟨⟨Z1039,(R Z4775 u72 72),Z1039,Z1039⟩,⟨Z1601,(R (R Z5349 u90 90) u124 124),Z1601,Z1601⟩,⟨(R u49 Z2505 49),Z6326,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3495,Z7434,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3546,(R Z7456 u94 94),(R u1 Z39 1)⟩,⟨Z1100,(R (R Z4801 u72 72) u86 86),Z1100,Z1100⟩,⟨Z1621,(R (R Z5418 u86 86) u90 90),Z1621,Z1621⟩,⟨(R u49 Z2531 49),Z6420,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u16 Z371 16),Z3762,(R Z7588 u94 94),(R u16 Z371 16)⟩,⟨Z1213,Z4923,Z1213,Z1213⟩,⟨Z1859,Z5525,Z1859,Z1859⟩,⟨(R u56 Z2795 56),Z6743,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4039 u72 72) u124 124),Z7681,(R u109 Z660 109)⟩,⟨Z1385,(R Z5018 u124 124),Z1385,Z1385⟩,⟨(R u56 Z2069 56),(R (R Z5651 u90 90) u124 124),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u107 Z3041 107),(R Z7044 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z990,Z4556,(R Z7792 u94 94),Z990⟩,⟨Z1505,Z5261,Z1505,Z1505⟩,⟨(R Z2294 u124 124),(R Z5840 u124 124),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u56 Z3282 56),Z7255,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3598,Z7480,(R u65 Z128 65)⟩,⟨Z1156,(R Z4821 u72 72),Z1156,Z1156⟩,⟨Z1647,(R (R (R Z5440 u86 86) u90 90) u124 124),Z1647,Z1647⟩,⟨(R u49 Z2590 49),Z6470,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z480 u14 14),Z3829,Z7605,(R Z480 u14 14)⟩,⟨Z1255,Z4947,Z1255,Z1255⟩,⟨Z1885,Z5550,Z1885,Z1885⟩,⟨(R u56 Z2842 56),Z6794,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u16 Z783 16),Z4200,(R Z7702 u94 94),(R u16 Z783 16)⟩,⟨Z1410,Z5194,Z1410,Z1410⟩,⟨Z2178,Z5687,Z2178,Z2178⟩,⟨(R u45 Z3121 45),Z7102,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1006,Z4672,Z7834,Z1006⟩,⟨(R (R Z1544 u14 14) u62 62),(R Z5295 u124 124),(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨(R u109 Z2324 109),Z6013,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3337,Z7401,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z187,Z3639,(R Z7513 u94 94),Z187⟩,⟨Z1177,(R Z4844 u72 72),Z1177,Z1177⟩,⟨Z1731,(R Z5464 u86 86),Z1731,Z1731⟩,⟨(R u56 Z2646 56),(R Z6580 u94 94),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u107 Z548 107),Z3868,Z7629,(R u107 Z548 107)⟩,⟨Z1309,Z4969,Z1309,Z1309⟩,⟨(R u102 (R u70 Z1988 70) 102),(R Z5589 u90 90),(R u102 (R u70 Z1988 70) 102),(R u102 (R u70 Z1988 70) 102)⟩,⟨(R u56 Z2858 56),Z6823,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z894,(R (R Z4320 u86 86) u90 90),(R Z7739 u94 94),Z894⟩,⟨Z1428,(R Z5215 u86 86),Z1428,Z1428⟩,⟨(R u107 Z2226 107),Z5720,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z7143 u94 94),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1027,(R Z4744 u72 72),Z1027,Z1027⟩,⟨Z1586,(R Z5326 u86 86),Z1586,Z1586⟩,⟨(R u16 Z2455 16),Z6294,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3434,Z7421,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z325,Z3707,Z7557,Z325⟩,⟨Z1193,(R Z4869 u72 72),Z1193,Z1193⟩,⟨(R u107 Z1819 107),(R Z5498 u86 86),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2708 113),Z6648,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z605,(R Z3996 u72 72),(R Z7655 u94 94),Z605⟩,⟨Z1325,Z4991,Z1325,Z1325⟩,⟨Z2041,(R (R Z5614 u90 90) u124 124),Z2041,Z2041⟩,⟨Z2946,(R Z6853 u94 94),Z2946,Z2946⟩⟩,⟨⟨Z959,(R Z4432 u90 90),(R Z7776 u94 94),Z959⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5237 u90 90),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2243 43),(R Z5758 u124 124),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3246,Z7201,Z3246,Z3246⟩⟩,⟨⟨Z1044,(R (R Z4781 u72 72) u124 124),Z1044,Z1044⟩,⟨Z1605,(R Z5360 u124 124),Z1605,Z1605⟩,⟨(R u113 Z2509 113),Z6336,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3501,Z7438,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3512,(R Z7444 u94 94),(R u1 Z8 1)⟩,⟨Z1065,(R Z4787 u72 72),Z1065,Z1065⟩,⟨Z1610,(R Z5379 u124 124),Z1610,Z1610⟩,⟨(R u113 Z2516 113),Z6364,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3719,(R Z7569 u94 94),(R (R Z347 u69 69) u72 72)⟩,⟨Z1199,(R Z4883 u72 72),Z1199,Z1199⟩,⟨Z1837,(R Z5510 u90 90),Z1837,Z1837⟩,⟨(R u113 Z2725 113),Z6666,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4007 u72 72),Z7662,(R Z613 u80 80)⟩,⟨Z1333,(R Z4999 u124 124),Z1333,Z1333⟩,⟨Z2048,(R (R Z5622 u90 90) u124 124),Z2048,Z2048⟩,⟨(R Z2968 u62 62),Z6863,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z969,(R Z4468 u90 90),(R Z7781 u94 94),Z969⟩,⟨Z1468,(R (R Z5244 u90 90) u124 124),Z1468,Z1468⟩,⟨(R u43 Z2248 43),Z5774,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3261,Z7227,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3559,Z7463,(R u1 Z89 1)⟩,⟨Z1110,(R (R Z4807 u72 72) u86 86),Z1110,Z1110⟩,⟨Z1627,(R Z5424 u86 86),Z1627,Z1627⟩,⟨(R u113 Z2552 113),Z6438,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3769,Z7593,(R u1 Z414 1)⟩,⟨Z1218,Z4928,Z1218,Z1218⟩,⟨Z1869,Z5532,Z1869,Z1869⟩,⟨Z2828,Z6780,Z2828,Z2828⟩⟩,⟨⟨(R u16 Z730 16),(R Z4064 u86 86),Z7687,(R u16 Z730 16)⟩,⟨Z1391,(R Z5026 u124 124),Z1391,Z1391⟩,⟨(R (R Z2100 u72 72) u120 120),(R Z5660 u124 124),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨Z3063,(R Z7073 u94 94),Z3063,Z3063⟩⟩,⟨⟨Z995,(R Z4580 u124 124),Z7799,Z995⟩,⟨(R Z1513 u94 94),Z5268,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2306 45),(R Z5861 u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3300,(R Z7260 u94 94),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z159,Z3609,Z7486,Z159⟩,⟨Z1162,(R (R Z4828 u72 72) u90 90),Z1162,Z1162⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z5448 u86 86),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2605 113),Z6482,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z489,Z3847,Z7613,Z489⟩,⟨Z1278,(R Z4955 u86 86),Z1278,Z1278⟩,⟨Z1890,Z5558,Z1890,Z1890⟩,⟨(R u56 Z2847 56),Z6806,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u16 Z794 16),Z4216,Z7718,(R u16 Z794 16)⟩,⟨Z1415,Z5201,Z1415,Z1415⟩,⟨(R Z2203 u110 110),Z5697,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u109 Z3143 109),Z7125,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1016,Z4708,Z7843,Z1016⟩,⟨Z1575,Z5306,Z1575,Z1575⟩,⟨(R u45 Z2330 45),Z6122,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3359,Z7408,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z3652,(R Z7531 u94 94),(R (R Z193 u66 66) u72 72)⟩,⟨Z1182,(R Z4852 u72 72),Z1182,Z1182⟩,⟨(R Z1756 u38 38),(R Z5472 u86 86),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2670,(R Z6590 u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u107 Z558 107),Z3883,Z7637,(R u107 Z558 107)⟩,⟨Z1314,(R Z4976 u124 124),Z1314,Z1314⟩,⟨Z2018,(R Z5598 u90 90),Z2018,Z2018⟩,⟨(R u56 Z2865 56),Z6834,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z907,(R Z4348 u86 86),Z7755,Z907⟩,⟨Z1434,(R Z5222 u90 90),Z1434,Z1434⟩,⟨(R u107 Z2232 107),(R Z5735 u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3226,Z7164,Z3226,Z3226⟩⟩,⟨⟨Z1032,(R Z4768 u72 72),Z1032,Z1032⟩,⟨Z1591,(R Z5337 u124 124),Z1591,Z1591⟩,⟨(R (R Z2485 u80 80) u110 110),Z6304,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3464,Z7426,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3522,Z7449,(R u1 Z18 1)⟩,⟨(R (R Z1090 u81 81) u86 86),(R Z4792 u72 72),(R (R Z1090 u81 81) u86 86),(R (R Z1090 u81 81) u86 86)⟩,⟨Z1614,Z5398,Z1614,Z1614⟩,⟨(R u49 Z2523 49),Z6402,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3735,Z7573,(R u16 Z358 16)⟩,⟨(R u56 Z1205 56),(R (R Z4891 u72 72) u124 124),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1849,(R Z5515 u90 90),Z1849,Z1849⟩,⟨(R (R Z2759 u38 38) u62 62),Z6696,(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4015 u72 72),Z7669,(R Z617 u80 80)⟩,⟨Z1365,Z5005,Z1365,Z1365⟩,⟨Z2056,(R (R Z5635 u90 90) u124 124),Z2056,Z2056⟩,⟨(R (R Z2996 u90 90) u124 124),Z6871,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z980,Z4516,(R Z7785 u94 94),Z980⟩,⟨Z1487,Z5249,Z1487,Z1487⟩,⟨(R u43 Z2252 43),Z5797,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u56 Z3269 56),(R Z7239 u94 94),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,Z7468,(R u65 Z115 65)⟩,⟨Z1149,(R (R Z4813 u72 72) u90 90),Z1149,Z1149⟩,⟨(R u16 Z1633 16),(R Z5430 u86 86),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2557 113),Z6448,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3799,(R Z7598 u94 94),(R u65 Z440 65)⟩,⟨Z1222,Z4936,Z1222,Z1222⟩,⟨Z1877,Z5537,Z1877,Z1877⟩,⟨(R Z2834 u120 120),Z6785,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z767,Z4084,Z7695,Z767⟩,⟨Z1399,Z5042,Z1399,Z1399⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5667,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3073,Z7078,Z3073,Z3073⟩⟩,⟨⟨Z999,(R Z4612 u124 124),Z7812,Z999⟩,⟨(R Z1517 u94 94),(R Z5274 u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2311 45),Z5978,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3319,Z7268,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z164,Z3616,Z7494,Z164⟩,⟨Z1166,(R (R Z4833 u72 72) u90 90),Z1166,Z1166⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z5454 u86 86),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2616 113),Z6514,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z512,Z3859,Z7622,Z512⟩,⟨Z1299,(R Z4960 u86 86),Z1299,Z1299⟩,⟨(R u102 Z1972 102),(R Z5574 u124 124),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u56 Z2851 56),Z6812,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R u16 (R Z800 u14 14) 16),Z4236,Z7732,(R u16 (R Z800 u14 14) 16)⟩,⟨Z1419,Z5207,Z1419,Z1419⟩,⟨(R u43 Z2212 43),Z5708,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3151 109),Z7134,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1020,(R (R Z4736 u72 72) u86 86),Z1020,Z1020⟩,⟨Z1579,(R Z5315 u86 86),Z1579,Z1579⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6138,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3388,(R Z7414 u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z308,Z3658,(R Z7535 u94 94),Z308⟩,⟨Z1186,(R Z4858 u72 72),Z1186,Z1186⟩,⟨(R u43 Z1789 43),(R (R Z5478 u86 86) u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2678 u124 124),(R Z6599 u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u16 Z576 16),(R Z3975 u72 72),Z7644,(R u16 Z576 16)⟩,⟨Z1318,(R Z4981 u90 90),Z1318,Z1318⟩,⟨Z2023,(R Z5603 u90 90),Z2023,Z2023⟩,⟨Z2916,Z6844,Z2916,Z2916⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u86 86),Z4383,Z7764,(R (R (R Z932 u66 66) u81 81) u86 86)⟩,⟨Z1439,Z5226,Z1439,Z1439⟩,⟨(R u107 Z2236 107),Z5742,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3235,Z7192,Z3235,Z3235⟩⟩,⟨⟨Z1036,(R Z4772 u72 72),Z1036,Z1036⟩,⟨Z1597,(R Z5343 u90 90),Z1597,Z1597⟩,⟨(R u49 Z2492 49),(R Z6316 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3489,Z7431,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3540,(R Z7453 u94 94),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨Z1096,(R Z4798 u72 72),Z1096,Z1096⟩,⟨Z1618,(R Z5409 u124 124),Z1618,Z1618⟩,⟨(R u49 Z2528 49),(R Z6414 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u16 Z362 16),Z3759,Z7577,(R u16 Z362 16)⟩,⟨Z1209,(R (R Z4902 u72 72) u124 124),Z1209,Z1209⟩,⟨Z1853,Z5521,Z1853,Z1853⟩,⟨(R u56 Z2789 56),Z6735,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4028 u72 72),Z7677,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1381,Z5011,Z1381,Z1381⟩,⟨(R u56 Z2066 56),(R Z5642 u90 90),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u43 Z3011 43),Z6877,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z986 u81 81),Z4536,(R Z7789 u94 94),(R Z986 u81 81)⟩,⟨Z1492,Z5257,Z1492,Z1492⟩,⟨(R u107 Z2273 107),(R Z5808 u124 124),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u56 Z3273 56),Z7247,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3585,Z7477,(R u65 Z125 65)⟩,⟨Z1153,(R Z4817 u72 72),Z1153,Z1153⟩,⟨(R u16 Z1639 16),(R (R Z5434 u86 86) u90 90),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2576 49),(R Z6460 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z459,Z3823,(R Z7602 u94 94),Z459⟩,⟨(R (R Z1252 u72 72) u120 120),Z4942,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z1882,Z5544,Z1882,Z1882⟩,⟨(R Z2838 u120 120),Z6789,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4112 u124 124),(R Z7699 u94 94),(R Z775 u80 80)⟩,⟨Z1407,Z5050,Z1407,Z1407⟩,⟨Z2155,Z5675,Z2155,Z2155⟩,⟨Z3077,Z7092,Z3077,Z3077⟩⟩,⟨⟨Z1003,(R Z4661 u124 124),Z7819,Z1003⟩,⟨Z1530,Z5280,Z1530,Z1530⟩,⟨(R u109 Z2321 109),Z6006,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3326,Z7287,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z175,Z3632,Z7502,Z175⟩,⟨Z1173,(R Z4839 u72 72),Z1173,Z1173⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5459 u86 86),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u56 Z2633 56),Z6560,(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R u107 Z542 107),Z3863,Z7626,(R u107 Z542 107)⟩,⟨(R (R Z1305 u81 81) u90 90),(R Z4966 u90 90),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R u102 (R u70 Z1979 70) 102),(R Z5585 u124 124),(R u102 (R u70 Z1979 70) 102),(R u102 (R u70 Z1979 70) 102)⟩,⟨(R u56 Z2855 56),Z6816,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4288,(R Z7736 u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1423,(R Z5211 u86 86),Z1423,Z1423⟩,⟨(R u43 Z2223 43),Z5716,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 Z3195 126),(R Z7140 u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z1024,(R Z4740 u72 72),Z1024,Z1024⟩,⟨Z1583,(R Z5321 u86 86),Z1583,Z1583⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6168,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3417,Z7418,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z321,Z3684,Z7548,Z321⟩,⟨Z1190,(R Z4863 u72 72),Z1190,Z1190⟩,⟨Z1807,(R (R Z5491 u86 86) u124 124),Z1807,Z1807⟩,⟨(R u49 Z2687 49),Z6620,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z589,(R Z3988 u72 72),(R Z7652 u94 94),Z589⟩,⟨Z1322,(R Z4986 u90 90),Z1322,Z1322⟩,⟨Z2032,(R Z5610 u90 90),Z2032,Z2032⟩,⟨(R u113 Z2934 113),(R Z6850 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z941,Z4420,(R Z7772 u94 94),Z941⟩,⟨Z1456,Z5234,Z1456,Z1456⟩,⟨(R u107 Z2240 107),Z5754,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3239,Z7198,Z3239,Z3239⟩⟩,⟨⟨Z1040,(R Z4777 u72 72),Z1040,Z1040⟩,⟨Z1602,(R Z5351 u90 90),Z1602,Z1602⟩,⟨(R u113 Z2506 113),Z6328,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3496,(R Z7435 u94 94),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3547,(R Z7457 u94 94),(R u1 Z43 1)⟩,⟨Z1102,(R (R Z4802 u72 72) u86 86),Z1102,Z1102⟩,⟨Z1622,(R Z5419 u86 86),Z1622,Z1622⟩,⟨(R u49 Z2532 49),Z6422,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z372,Z3763,Z7589,Z372⟩,⟨(R u56 Z1214 56),(R Z4924 u90 90),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1862,Z5526,Z1862,Z1862⟩,⟨(R u56 Z2796 56),Z6744,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4040 u72 72) u124 124),Z7682,(R u109 Z663 109)⟩,⟨Z1387,Z5020,Z1387,Z1387⟩,⟨(R u102 Z2076 102),Z5653,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u107 Z3042 107),Z7049,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z991,Z4563,(R Z7793 u94 94),Z991⟩,⟨Z1506,Z5262,Z1506,Z1506⟩,⟨(R u45 Z2297 45),Z5842,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3283,Z7256,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3601,Z7482,(R u65 Z130 65)⟩,⟨Z1158,(R (R Z4823 u72 72) u124 124),Z1158,Z1158⟩,⟨Z1656,(R (R Z5442 u86 86) u90 90),Z1656,Z1656⟩,⟨(R u49 Z2591 49),Z6472,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z483,Z3830,Z7606,Z483⟩,⟨Z1266,(R Z4949 u124 124),Z1266,Z1266⟩,⟨Z1886,Z5552,Z1886,Z1886⟩,⟨(R u56 Z2843 56),(R Z6797 u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4204 u90 90),(R Z7703 u94 94),(R u16 Z784 16)⟩,⟨Z1411,(R Z5195 u90 90),Z1411,Z1411⟩,⟨Z2179,(R Z5690 u124 124),Z2179,Z2179⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7103,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z1007,Z4676,Z7835,Z1007⟩,⟨(R (R Z1545 u14 14) u62 62),Z5297,(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨(R u109 Z2325 109),Z6014,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3339,(R Z7402 u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z3641,Z7521,(R (R Z188 u66 66) u72 72)⟩,⟨Z1178,(R (R Z4846 u72 72) u124 124),Z1178,Z1178⟩,⟨Z1745,(R Z5466 u86 86),Z1745,Z1745⟩,⟨(R u56 Z2647 56),(R Z6582 u94 94),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u107 Z551 107),Z3875,Z7631,(R u107 Z551 107)⟩,⟨Z1310,Z4970,Z1310,Z1310⟩,⟨(R (R u102 Z1990 102) u110 110),(R Z5591 u90 90),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨(R u56 Z2859 56),Z6824,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z898,(R Z4328 u86 86),(R Z7740 u94 94),Z898⟩,⟨Z1429,(R Z5216 u86 86),Z1429,Z1429⟩,⟨(R u107 Z2227 107),(R Z5722 u124 124),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7144 u94 94),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1028,(R Z4745 u72 72),Z1028,Z1028⟩,⟨Z1587,(R Z5327 u90 90),Z1587,Z1587⟩,⟨Z2456,Z6296,Z2456,Z2456⟩,⟨Z3437,Z7422,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z343,Z3708,Z7560,Z343⟩,⟨Z1194,(R Z4870 u72 72),Z1194,Z1194⟩,⟨(R u107 Z1827 107),(R (R Z5500 u86 86) u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2714 113),Z6649,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z606,(R (R Z3999 u72 72) u90 90),(R Z7656 u94 94),Z606⟩,⟨Z1326,Z4992,Z1326,Z1326⟩,⟨Z2043,(R Z5616 u90 90),Z2043,Z2043⟩,⟨Z2949,(R Z6854 u94 94),Z2949,Z2949⟩⟩,⟨⟨Z960,(R Z4444 u90 90),(R Z7777 u94 94),Z960⟩,⟨(R Z1464 u124 124),(R Z5238 u90 90),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u43 Z2244 43),Z5760,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3252,Z7211,Z3252,Z3252⟩⟩,⟨⟨Z1051,(R Z4783 u72 72),Z1051,Z1051⟩,⟨Z1606,Z5368,Z1606,Z1606⟩,⟨(R u113 Z2511 113),Z6346,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3503,Z7439,Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36640 ok36640)
