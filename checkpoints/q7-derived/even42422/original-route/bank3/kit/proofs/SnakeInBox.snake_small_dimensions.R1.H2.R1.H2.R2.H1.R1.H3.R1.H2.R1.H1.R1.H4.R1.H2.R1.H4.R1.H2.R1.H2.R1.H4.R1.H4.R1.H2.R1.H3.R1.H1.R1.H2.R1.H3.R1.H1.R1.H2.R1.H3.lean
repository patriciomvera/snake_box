import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)
private abbrev N := Store4.node
set_option maxRecDepth 524288 in
private def s14082 : Store4 := (N (N (N (N (N (L 3589 16239836547084 3589 3589) (lf 50429622) (lf 32831035) (lf 16520361074766)) (N (L 19662099983374 48265272 19662099983374 19662099983374) (lf 107089) (lf 209815) (lf 26865602584)) (N (L 61429410 14316489177130 61429410 61429410) (lf 67224280) (lf 51133464) (lf 15415736562728)) (L 91699 16806894125 22586347544 25801293882)) (N (N (L 39657095 27938289676 39657095 39657095) (lf 25953923248) (lf 34560402145) (lf 11842310131736)) (N (L 5299825134215644166 27968708676 5299825134215644166 5299825134215644166) (lf 63283857) (lf 214357) (lf 16515252375582)) (N (L 14645748269 8175855748545592 14645748269 14645748269) (lf 28627557) (lf 33865660440) (lf 17340426116140)) (L 8668024526163094 29138479 24465402910 8881880731533376)) (N (N (L 11278859 17617724668942 11278859 11278859) (lf 9816541705) (lf 206093) (lf 13766999693336)) (N (L 14105727527 6204153822991396 14105727527 14105727527) (lf 126681) (lf 218023) (lf 31480862)) (N (L 14911036967 8389851421921360 14911036967 14911036967) (lf 29151847) (lf 13426112888876) (lf 8458016311513132)) (L 50688681 34557255401 23123227692 31711090696)) (N (N (L 23660403848 25545964586 23660403848 23660403848) (lf 8177645701662856) (lf 200999) (lf 16517131430936)) (N (L 31317118601 17617730436132 31317118601 31317118601) (lf 58831560) (lf 213375) (lf 15420031537182)) (L 15183667757 6489131342348980264 15419385626688 17343110479918) (L 8740695583 66448115 17341773576246 44585996))) (N (N (N (L 50939014 12117457523724 50939014 50939014) (lf 8740698681) (lf 13378667733366844) (lf 16522776993888)) (N (L 22051 67203128 22051 22051) (lf 15192072777) (lf 220481) (lf 27670912024)) (N (L 6588487181 6909216464862250 6588487181 6588487181) (lf 118501) (lf 51141656) (lf 13216719601704)) (L 94885 34020383461 37778456 30089979962)) (N (N (L 70153 67139596 70153 70153) (lf 101059) (lf 34560139488) (lf 13216704909336)) (N (L 31052354215 32803711056 31052354215 31052354215) (lf 32405562001) (lf 207763) (lf 23100676126)) (N (L 14641547789 16243326221372 14641547789 14641547789) (lf 28625445) (lf 51147806) (lf 13766999700524)) (L 8739122713 32275027150 37791774 15420836849742)) (N (N (L 35981892106 31718430756 35981892106 35981892106) (lf 14112033289) (lf 214297) (lf 23116929048)) (N (L 6587435529 8315216164049956 6587435529 6587435529) (lf 33074285718) (lf 213369) (lf 17341768297502)) (N (L 14910510631 17624997095532 14910510631 14910510631) (lf 64869095) (lf 51179566) (lf 23116949548)) (L 11056284949313074 32408720049 16515797671980 17615038731272)) (N (N (L 8139287 31720003626 8139287 8139287) (lf 121040) (lf 197931) (lf 26862449688)) (N (L 31317117577 8174891259944998 31317117577 31317117577) (lf 63051) (lf 221567) (lf 33855416350)) (L 32392960681 31332864681 16519569137736 16517131433014) (L 17071647 31780407 30102569018 49839116))) (N (N (N (L 9705989 16240641856524 9705989 9705989) (lf 11263474171670576) (lf 67238636) (lf 17349558204528)) (N (L 91811 60870716 91811 91811) (lf 54894225) (lf 209221) (lf 16522768597016)) (N (L 14641550885 17618537318442 14641550885 14641550885) (lf 120551) (lf 26894700568) (lf 12530044394540)) (L 7664854567 66444005 37791768 17347405463610)) (N (N (L 22720877191 34414305292 22720877191 22720877191) (lf 30654171842) (lf 34556985536) (lf 15415736553496)) (N (L 15829951136902 67227752 15829951136902 15829951136902) (lf 11970670340647506) (lf 217441) (lf 23107491870)) (N (L 31855040165 34411153468 31855040165 31855040165) (lf 64344805) (lf 51161118) (lf 17340426122284)) (L 16255315481 15195757137 33860679710 33855434836)) (N (N (L 10615537167 25544916006 10615537167 10615537167) (lf 31329718981) (lf 215327) (lf 26862443544)) (N (L 14103628297 8174890991509540 14103628297 14103628297) (lf 31765077) (lf 199555) (lf 30089966622)) (L 5444222897855681550 64868007 27700010042 13218583964718) (L 16793237037 34557239985 25807585326 15961199507464)) (N (N (L 7656975881 24742228016 7656975881 7656975881) (lf 11759150178276422) (lf 210231) (lf 32241644568)) (N (L 6486041818646664 17617730960422 6486041818646664 6486041818646664) (lf 115297) (lf 42803258) (lf 11842330056744)) (L 25950507665 8460291869348008 30115938388 13218598649910) (L 8471207455 16271600185 13769702936640 61921292))) (N (N (N (L 10228231 34405900300 10228231 10228231) (lf 21998972465200) (lf 51303214142) (lf 15219736)) (N (L 10280714512909316 27967135806 10280714512909316 10280714512909316) (lf 63283913) (lf 216399) (lf 11842310131742)) (N (L 8200149541 8175442357940272 8200149541 8200149541) (lf 120515) (lf 30115938328) (lf 23107492908)) (L 25683644055 122479 33860679704 13769696645184)) (N (N (L 26881364614 27954552846 26881364614 26881364614) (lf 60661447) (lf 206089) (lf 23097530392)) (N (L 5513169417 67230830 5513169417 5513169417) (lf 45591) (lf 207209) (lf 17340426115102)) (N (L 31721609898 34422185020 31721609898 31721609898) (lf 62245573) (lf 33874049054) (lf 7894516598079532)) (L 16255308313 15195218481 15415749165096 22852686856)) (N (N (L 54075535 67193894 54075535 54075535) (lf 8177645701663940) (lf 198949) (lf 24442858520)) (N (L 31317118629 13078728570916 31317118629 31317118629) (lf 25473561) (lf 215421) (lf 13769684058142)) (L 8737021481 16270021193 32263430202 30089966638) (L 97855 33081648818 33860679726 17623897135112)) (N (N (L 9857679021583368 31721576496 9857679021583368 9857679021583368) (lf 27971652750) (lf 210235) (lf 15418957791256)) (N (L 7931189803 17615852953642 7931189803 7931189803) (lf 47270113360) (lf 30115962976) (lf 12529515392040)) (L 13217941246096 29152811 30115950688 16517133557814) (L 16543279 13237654830231608 15420044132424 12116652214284)))) (N (N (N (N (L 5637 34402748428 5637 5637) (lf 98495) (lf 63035) (lf 27686662222)) (N (L 19662099983374 25549634616 19662099983374 19662099983374) (lf 13040393801) (lf 211265) (lf 15420031537176)) (N (L 88621 15965762910250 88621 88621) (lf 67224272) (lf 22591328280) (lf 22580065320)) (L 63794867 34020383467 23123220504 17343110479930)) (N (N (L 43851399 31165806604 43851399 43851399) (lf 34410429624) (lf 34560402113) (lf 22560657432)) (N (L 5299825683971458054 31193092176 5299825683971458054 5299825683971458054) (lf 32405562057) (lf 218453) (lf 22580056094)) (N (L 14642600461 17617735679032 14642600461 14642600461) (lf 27576901) (lf 33874049048) (lf 6767929488075820)) (L 8668436978551958 32409243343 37778462 15420031543368)) (N (N (L 11279883 22860026916 11279883 11279883) (lf 14112034313) (lf 206095) (lf 23107491864)) (N (L 14107824679 11704338502692 14107824679 14107824679) (lf 111255) (lf 219505) (lf 24442858526)) (N (L 14911036943 17623922301032 14911036943 14911036943) (lf 27577895) (lf 26217607212) (lf 13767012290604)) (L 25818393768 34557255345 13217262764076 67178504)) (N (N (L 27955371144 26351274026 27955371144 27955371144) (lf 62235333) (lf 202023) (lf 24459111448)) (N (L 24876765861 17623904475172 24876765861 24876765861) (lf 47691) (lf 215423) (lf 16519547359262)) (L 15183667753 6489412817325690920 26222850112 30089979950) (L 17071671 66448101 25807585338 46161932))) (N (N (N (L 3412485 22832763916 3412485 3412485) (lf 8740698673) (lf 34560404205) (lf 30102581344)) (N (L 84643 49839164 84643 84643) (lf 54894281) (lf 222127) (lf 30089979928)) (N (L 14642600491 8175853869497386 14642600491 14642600491) (lf 120549) (lf 42759192) (lf 15415736576040)) (L 125625 66446061 25807585304 32241657914)) (N (N (L 9808654857 16243326221324 9808654857 9808654857) (lf 102083) (lf 34560139456) (lf 13766462820376)) (N (L 15829951401634 67215440 15829951401634 15829951401634) (lf 43603) (lf 211297) (lf 13217241782302)) (N (L 14645746189 14319978842172 14645746189 14645746189) (lf 30722597) (lf 26222821406) (lf 15416273433644)) (L 16257413687 32275025102 30102568990 16522768597076)) (N (N (L 18422728758276 67192868 18422728758276 18422728758276) (lf 14114132489) (lf 218393) (lf 17340426115096)) (N (L 14105727525 17615046071332 14105727525 14105727525) (lf 111193) (lf 214393) (lf 25786610718)) (L 8468059663 61198023 15417633194038 15416279744556) (L 11056284949313066 34557254321 23123259436 8175436989231112)) (N (N (L 14430743 31988440106 14430743 14430743) (lf 121028) (lf 199979) (lf 27669328920)) (N (L 24876765833 8175441015762982 24876765833 24876765833) (lf 25475669) (lf 51191838) (lf 16522768597022)) (L 25950509713 32407655081 26894725192 24459113526) (L 8471211567 60983 32250060858 51415052))) (N (N (N (L 18094597 34404324364 18094597 18094597) (lf 21998972991544) (lf 66447596) (lf 33860679800)) (N (L 84517 61921340 84517 84517) (lf 28105872017) (lf 214345) (lf 30096277528)) (N (L 8199099917 17620147937322 8199099917 8199099917) (lf 118467) (lf 27700010008) (lf 23100677164)) (L 8470687271 62245549 30102568984 32243769402)) (N (N (L 27015844487 34420609036 27015844487 27015844487) (lf 20746823) (lf 203659) (lf 16515252375576)) (N (L 86569 32811051116 86569 86569) (lf 11970669802988612) (lf 218465) (lf 15416273426462)) (N (L 31856089765 15970863194172 31856089765 31856089765) (lf 61196997) (lf 30115938334) (lf 7050091661656108)) (L 8739115545 15195755089 12529531120680 16522770702432)) (N (N (L 9505146761122822 27960844326 9505146761122822 9505146761122822) (lf 29178038921) (lf 217375) (lf 22043672)) (N (L 14107828777 8315628480913444 14107828777 14107828777) (lf 23374361) (lf 201607) (lf 32241644574)) (L 90673 60657319 51161146 24459111470) (L 16794286637 9023792654438608 30102569006 34395420680)) (N (N (L 19253271211016 46168112 19253271211016 19253271211016) (lf 11759150178276366) (lf 214327) (lf 31487000)) (N (L 8175442375036068 17623904999462 8175442375036068 8175442375036068) (lf 24202299093072) (lf 51191866) (lf 22570621992)) (L 32397157033 16524007542952 32263430228 7895067696074806) (L 16545327 16271069753 16518482026560 62446604))) (N (N (N (L 10231303 34408001548 10231303 10231303) (lf 25954185905) (lf 51303210046) (lf 32241630232)) (N (L 45437605 31188373566 45437605 45437605) (lf 54891153) (lf 218447) (lf 12529507520542)) (N (L 6588484109 16241447172144 6588484109 6588484109) (lf 120483) (lf 32255041560) (lf 15416273427500)) (L 33201942183 29679183 22586347550 8880643780942912)) (N (N (L 26887656070 67181582 26887656070 26887656070) (lf 54365831) (lf 208137) (lf 12530044393496)) (N (L 14103629349 6203878945082404 14103629349 14103629349) (lf 60951) (lf 205711) (lf 24441805854)) (N (L 31720821924 17623374417982 31720821924 31720821924) (lf 62245541) (lf 15419379335208) (lf 8457466555695148)) (L 10985779033828392 12955629021876272 22586388520 35682312)) (N (N (L 23794622089 23666909226 23794622089 23794622089) (lf 7614145052117128) (lf 202021) (lf 13218583964696)) (N (L 23800925833 14315683870756 23800925833 23800925833) (lf 31765065) (lf 219517) (lf 16518473613342)) (L 15179472425 16270021161 51179578 31487022) (L 8740697647 125557 24465404982 19074653196)) (N (N (L 38394407950 67199024 38394407950 38394407950) (lf 31998451342) (lf 212283) (lf 16518473613336)) (N (L 5372023466279846922 12667216490538 5372023466279846922 5372023466279846922) (lf 34553049809) (lf 32263446640) (lf 7893828866436136)) (L 16518490708136 62773995 32263434352 25791856698) (L 16543263 13237654827085880 16519555768392 22027454476)))) (N (N (N (N (L 5639 22295890956 5639 5639) (lf 97974) (lf 129661) (lf 17344994801742)) (N (L 18979 27965562936 18979 18979) (lf 15187877449) (lf 215361) (lf 16519547359256)) (N (L 6588487205 16240641865770 6588487205 6588487205) (lf 34418831568) (lf 26216517656) (lf 17339889251368)) (L 91813 63298283 37772312 15420031537210)) (N (N (L 52252295 31703726092 52252295 52252295) (lf 34410426544) (lf 34560393921) (lf 12529507520536)) (N (L 5299825684776764422 31729965136 5299825684776764422 5299825684776764422) (lf 30253879953) (lf 210263) (lf 23097530398)) (N (L 8199096845 17623372845112 8199096845 8199096845) (lf 27576869) (lf 26216517662) (lf 12530061700140)) (L 94777 16524813913294 25807585310 26875045960)) (N (N (L 18422728758276 43022372 18422728758276 18422728758276) (lf 14114132549) (lf 211225) (lf 15416273426456)) (N (L 14103629321 6696735035905060 14103629321 14103629321) (lf 126663) (lf 203659) (lf 13218583964702)) (N (L 8468059687 8601373194116200 8468059687 8468059687) (lf 29150759) (lf 51147822) (lf 8880228779724844)) (L 8471737899 32409232049 13767018582060 8174200038640648)) (N (N (L 27963499150 27961892906 27963499150 27963499150) (lf 61972676) (lf 204071) (lf 17341768297496)) (N (L 23800924809 17615046595622 23800924809 23800924809) (lf 63069) (lf 217471) (lf 26875039774)) (L 25950509737 32407670441 26894706760 13218583966774) (L 8740691487 33887216868 27686640698 48263180))) (N (N (N (L 9703941 13079533868044 9703941 9703941) (lf 8740696625) (lf 34426185964) (lf 17347410720864)) (N (L 85667 51415100 85667 85667) (lf 59089615) (lf 198981) (lf 32241657880)) (N (L 8199099941 8316591358901290 8199099941 8199099941) (lf 117443) (lf 51147800) (lf 8459665042096168)) (L 125605 34020383405 26881331224 16522768597050)) (N (N (L 9293627404848132 34409577484 9293627404848132 9293627404848132) (lf 100933) (lf 34560131264) (lf 14178781253656)) (N (L 15828072088710 31736256616 15828072088710 15828072088710) (lf 6128983214411523140) (lf 213345) (lf 13766999693342)) (N (L 23801976485 15969252575292 23801976485 23801976485) (lf 26511909) (lf 26894700574) (lf 16515789255724)) (L 7664849433 123505 32250060830 30096277588)) (N (N (L 35981892100 22860551206 35981892100 35981892100) (lf 5912387943877872708) (lf 210207) (lf 24441805848)) (N (L 7661177353 6486041118662692 7661177353 7661177353) (lf 25473621) (lf 215971) (lf 26862449694)) (L 14914706987 61197991 15419383005238 17340426154028) (L 8740173357 32408707761 24465402926 13487288907784)) (N (N (L 14433815 32793749546 14433815 14433815) (lf 61972676) (lf 207147) (lf 22049816)) (N (L 31321318057 13491315439654 31321318057 31321318057) (lf 32817757) (lf 26217619500) (lf 32243769374)) (L 32397157037 16524007557320 27700031566 17341768299574) (L 8471211551 64874167 37810234 54566924))) (N (N (N (L 18106885 23638073356 18106885 18106885) (lf 21998972991536) (lf 34426185964) (lf 23096998936)) (N (L 10280714513697314 62446652 10280714513697314 10280714513697314) (lf 32401366673) (lf 210255) (lf 17349552955416)) (N (L 14645746219 17623369175082 14645746219 14645746219) (lf 118435) (lf 42772504) (lf 13217241783340)) (L 5588619561984085014 66443949 32250060824 33855434810)) (N (N (L 27022140041 34421659660 27022140041 27022140041) (lf 54366919) (lf 220075) (lf 22580056088)) (N (L 6587436581 67229804 6587436581 6587436581) (lf 45639) (lf 220075) (lf 16515789248542)) (N (L 23667758244 34420609084 23667758244 23667758244) (lf 61196965) (lf 32263430174) (lf 7261197895761964)) (L 16257413673 15195230801 22586356776 35657736)) (N (N (L 27821153927 31718955046 27821153927 27821153927) (lf 31329723081) (lf 218399) (lf 30089960472)) (N (L 14105727497 17615851380772 14105727497 14105727497) (lf 25473609) (lf 212349) (lf 31487006)) (L 8737021485 8671741968485542 30107549754 25786610734) (L 21732013667372 8495820645179568 32250060846 17617723096072)) (N (N (L 19253279339030 25547537456 19253279339030 19253279339030) (lf 11759150178274318) (lf 220471) (lf 33855403032)) (N (L 8175441434724488 12117460672554 8175441434724488 8175441434724488) (lf 24202299093072) (lf 26222862400) (lf 15415736556584)) (L 32392958609 16524007018664 51179604 15417615624246) (L 16545311 13237654830239832 25807614016 131084))) (N (N (N (L 37556871 25517651980 37556871 37556871) (lf 34544647857) (lf 51302161470) (lf 31472664)) (N (L 15691170269858 31993683006 15691170269858 15691170269858) (lf 63292113) (lf 211285) (lf 13216704909342)) (N (L 14642600485 34405906480 14642600485 14642600485) (lf 124611) (lf 32263430168) (lf 16515789249580)) (L 6697699689188502 29679151 23123220510 15418957801536)) (N (N (L 26887659657 11426507803662 26887659657 26887659657) (lf 8106588688450694) (lf 198925) (lf 23100676120)) (N (L 7663276583 6485353923890212 7663276583 7663276583) (lf 12041175985327126) (lf 211313) (lf 15227934)) (N (L 31721609892 17624179727422 31721609892 31721609892) (lf 64342725) (lf 13217241782307) (lf 13217256472620)) (L 50688695 12955629020815408 23123221548 27952979976)) (N (N (L 28097979023 24740655146 28097979023 28097979023) (lf 8177095005538440) (lf 207141) (lf 24449674264)) (N (L 31319216807 16239836559396 31319216807 31319216807) (lf 31765017) (lf 210303) (lf 17343110479902)) (L 15183667759 15194165801 33874049082 25791856686) (L 8740697631 16808995413 15417628213302 43010060)) (N (N (L 38402539030 25548061746 38402539030 38402539030) (lf 16383207115918) (lf 199997) (lf 25801293848)) (N (L 45176482 17616926699562 45176482 45176482) (lf 34418831568) (lf 51191928) (lf 12529524829224)) (L 16516476129424 62248619 33874049144 15418957791290) (L 16539167 13237654558650424 26881355848 13078728558604)))) (N (N (N (N (L 99975 34403273740 99975 99975) (lf 98881) (lf 13378667733375068) (lf 37810260)) (N (L 20003 31723673656 20003 20003) (lf 15192072783) (lf 219457) (lf 17344184225816)) (N (L 8200149547 34404333610 8200149547 8200149547) (lf 54887) (lf 26217568280) (lf 7894516061208616)) (L 125619 66444011 24465402904 26875039802)) (N (N (L 6977933276680327 31972685836 6977933276680327 6977933276680327) (lf 35395) (lf 34557248193) (lf 22563803160)) (N (L 24606232199 31998401616 24606232199 24606232199) (lf 32401363601) (lf 214359) (lf 12530044393502)) (N (L 14645746213 17623909718072 14645746213 14645746213) (lf 28625477) (lf 26217568286) (lf 13217241789484)) (L 8739122729 32275027174 26881331230 15420037840968)) (N (N (L 18422728758276 27960320036 18422728758276 18422728758276) (lf 10890807817) (lf 213273) (lf 16515789248536)) (N (L 7663276581 7330053738222628 7663276581 7663276581) (lf 126615) (lf 211321) (lf 16517131430942)) (N (L 6319525391 17624190737512 6319525391 6319525391) (lf 62771943) (lf 30115938350) (lf 15416273446956)) (L 8202774059 32408720081 14179335445548 6696731277808648)) (N (N (L 27963499144 31183130666 27963499144 27963499144) (lf 106692) (lf 207143) (lf 25786610712)) (N (L 31319216805 6486041387098150 31319216805 31319216805) (lf 63059) (lf 219519) (lf 32241657886)) (L 23801975441 31333388969 15420057501768 15417615610934) (L 17071663 62071 37791802 30732))) (N (N (N (L 18092549 14316489167884 18092549 18092549) (lf 8740172337) (lf 67238644) (lf 32250065008)) (N (L 87715 54566972 87715 87715) (lf 63283919) (lf 200005) (lf 31500312)) (N (L 6051088909 17617732009002 6051088909 6051088909) (lf 117411) (lf 26886311960) (lf 8881877510307880)) (L 32797451428 63298221 27686640664 30096277562)) (N (N (L 4758337233296296964 34411153420 4758337233296296964 4758337233296296964) (lf 11406618186253316) (lf 17694791418048) (lf 22570618904)) (N (L 8104935117636742 32004693096 8104935117636742 8104935117636742) (lf 11969020535546948) (lf 215393) (lf 14179318126622)) (N (L 31856089771 16381571008572 31856089771 31856089771) (lf 62247653) (lf 27700010014) (lf 23116936236)) (L 16255315497 15195757161 37810206 32243769428)) (N (N (L 73231 43546662 73231 73231) (lf 31325523653) (lf 213279) (lf 15227928)) (N (L 14107824677 12116655366180 14107824677 14107824677) (lf 23374409) (lf 219513) (lf 22049822)) (L 14910510607 62770855 26894700602 24442858542) (L 16794286651 34557252273 37778478 14311925774344)) (N (N (L 48049799 67195946 48049799 48049799) (lf 14919441935) (lf 216367) (lf 30089966616)) (N (L 31321313929 34403285030 31321313929 31321313929) (lf 32815701) (lf 51191854) (lf 11842313803816)) (L 32392960657 16524007557288 30107549780 7894517940256822) (L 16545335 64868023 33860679738 60870668))) (N (N (N (L 3936775 16241447165964 3936775 3936775) (lf 21998972989488) (lf 51303214190) (lf 24441797656)) (N (L 5263725831013024772 131132 5263725831013024772 5263725831013024772) (lf 59089609) (lf 215375) (lf 33855434776)) (N (L 14641550861 17623906048042 14641550861 14641550861) (lf 124651) (lf 51161112) (lf 13766999694380)) (L 25684176551 8882986311862444 37810200 7895069038252096)) (N (N (L 22586397318 34423760908 22586397318 22586397318) (lf 52792967) (lf 201993) (lf 17339889242136)) (N (L 7661178405 32811575406 7661178405 7661178405) (lf 61017) (lf 221537) (lf 23116929054)) (N (L 16241464267940 34421659708 16241464267940 16241464267940) (lf 64346853) (lf 51179550) (lf 13217247035436)) (L 16257413657 15195230769 13766481711144 34395396104)) (N (N (L 37822086 31987391526 37822086 37822086) (lf 31327621769) (lf 220447) (lf 33855396888)) (N (L 23800925861 8175440747327524 23800925861 23800925861) (lf 31769177) (lf 213919) (lf 33855403038)) (L 15179472429 119401 30115938362 26862449710) (L 21732014455340 9023792384942256 37810222 17623360262152)) (N (N (L 9857679021583368 27963465776 9857679021583368 9857679021583368) (lf 31998451398) (lf 205113) (lf 25791856664)) (N (L 8175442375035016 8315629286219818 8175442375035016 8175442375035016) (lf 47270115416) (lf 26894737480) (lf 6767928951204904)) (L 32397157009 28628523 16522790363232 8459666921144374) (L 8470158879 13237654830239800 17343115753536 11704333781004))) (N (N (N (L 43848327 26324531212 43848327 43848327) (lf 34544644785) (lf 26267245665342) (lf 33855388696)) (N (L 7394316839 67206206 7394316839 7394316839) (lf 59089553) (lf 212309) (lf 13766462820382)) (N (L 8200149517 17617733581872 8200149517 8200149517) (lf 8530729332999330) (lf 51179544) (lf 23116930092)) (L 8668436978558118 15195741743 37772318 8459668263321664)) (N (N (L 3938827 15962004813838 3938827 3938827) (lf 102985) (lf 203021) (lf 13217241782296)) (N (L 6587436553 8174203796737060 6587436553 6587436553) (lf 111303) (lf 216433) (lf 25786604574)) (N (L 6589011471 17623912863812 6589011471 6589011471) (lf 60132005) (lf 13217267744812) (lf 8879679023906860)) (L 48590505 32409246385 12530067991596 31174217736)) (N (N (L 28097979017 44595242 28097979017 28097979017) (lf 8177645701663880) (lf 197927) (lf 15417615608856)) (N (L 31321313959 34402760740 31321313959 31321313959) (lf 59093705) (lf 211867) (lf 26865602590)) (L 8737020457 16267907625 15418975371328 15418957791278) (L 17071675 16271067733 24465436726 43535372)) (N (N (L 38402539022 27963990066 38402539022 38402539022) (lf 31998184590) (lf 203069) (lf 17343110479896)) (N (L 31452124834 13079533877290 31452124834 31452124834) (lf 59093200) (lf 33874059388) (lf 22570628136)) (L 16518490708112 121453 37764120 16518473613370) (L 50429622 64123 17344189495368 14315683858444)))))
set_option maxRecDepth 524288 in
private def p14082 : Prog := (q (q (q (packedGroup 6 0x1ac8e7621086054b5c73e13a431739e8e6e39f87ba0c591514acd10a014855226f8c7e39b8e7a1528606399857639f884239d86b245181da033457716987ba17785624c492c215d938d3dfc8060f692ad26fce7226f8e6d350c09e03d4cb7192929526fc5d631f85b2154910a17a895e22480ea035837e39149a717587ba17a92c6158488f22380e50d1c14e0d1496b25a8e69266c5ba17c49970c281b20d0498b1bf84d125ac96a03d413f1f5813d25dc5b24d949530fa92b104bc65a04b494f04392e9117c36a32d41f70628d41050c10e050414b0438149044c11207d444f113845d159c556159412b0428129158c556158455b155855921bc98a21b491f269891d23ec9a623e457b2668579248c99a26548f326f88f1240c9022484887254888521cc95221c48ef25d88ed15ec94e15e4d3f1a18147043814526dc8424de4163046816126bc1124bb49ab0478d3d118c452118413b0458139057c11a05741fb04781f9056c11a0564157046815511ec45611e4203047820107fc11e07f49a316f89b524fc11a26845fb09692d5179c5be17e45531798c7e3108e7a3df8b8616e8372152855239986061af8e6e210855639f87ba17787fe1fe899226b893e26a855a203845a1bf84c93dfcf7e2e193e714f86053dfcb8631f8c421528e6601584c239e8e761ad8f7e4da857e17d91461428e6a12880aa01d53e31cd88354f7c94a1fc4e4f0348d55179ce6e39c929e25589be35585e6393489f23d889d26dc52e17f494725189b5378c0d237840fb03480f94f6c5121de53d74bf842d249c99a24947131c4870618f49bb1fd898e26f89ba20c53d34c287f54f3c8060f787d620c53434d0857215b92ad4f2c35e242c7d21fd455f155855d226c42e241890a26f899a226899603e85761fd53c70da842d0c7c1160c75347144850e39992ba39a41ab0f487ce0da80d216e81aa4d153c303480e94e7c3f64a6496b0288e29251c96a251492b26f89294e0c7ce4e052d304792d104fc3f204f53831ce877a20e933625e4983224890925fc98225f531b0ac83ce10b41ab26f8906263888a10b87f606a80f104fc13e0ca48df27289822374de320087ce37853030ee80d210993024c64de30fa92ad377d39a1fc4d3317687fe4e0433f1778d310cec33a163833d34cc7fe1f3855616887ba4e74c4334c8dde3788c424efc0d24eec7ce4edc3ea20192af4ab80f9179c80617953b315587ba15853af03e930210b53ab4bf84294e9c7ce20188314e8c7ce1fc539f158893e25189ae25a899227089b61fa882e1d7880d4e6d2c2264539721182ee11253171f393154e4c5ae24dc5da24d48f726b88f5238c9be238538f26487f1252d336263491726f894a15e4913245891124cc98224c538b1c5938715084d14aac3f64aa538320c937f4ce85ed4dec552181535321286014cfc5b61ac87f5179c3ea4cf452b16a851217944fb14a84f94cac7fe4ca52ab1ff92aa4a64967241890e26f896a22689664d480f94ddc3d21ce82ba10a89064dcc9be22689ba03e857620e536f4c980d225b80fa22bc91622b536b14f85fd239c99a2395333257889326688914aad2aa4ca53074c180f94c7c3c64c793314bfd2fe26e536717a895626f80d20f893454d2d34a22652b74ad80f94d8c522133535f441841e43a535b25a89654add2b603a5357034931911bc46e164535315c85ed4d3c73a20d534b26f89554d1c89a03e534317b895626f933f22689ba4af531316985564c448eb24588e94cec9564cdc9be26e53331f583c620c532f255929d4cac7d60fd88314c9c5b217b532320c931f26e89be24184254c6c3ba03e4813251896a26d8811250c99a25053171ff92fa20c89aa26b89c14c4c56203a888f24f89ae22352bf4af80f924dc81217b893626a48ab25a88a94c3c7f24c2c96625a899d4c1c4264c0c89a4bfc9be24152fb1ff881104bc02a04b46a70db85ba03c46a31a986a2164489725a88954bdc65e1b752f319886dd058c69a05852ef1bc829e02181f5268c69a06e89a14bac0860a381f504cc10a04c52e711b8011025c08202546f71bd872d058c04605852e319d872d4b7c04a16452db1a386e1268c04605648bf26888bd231c68e1b7486721988c50d1c0de0d148d723089a623552d706b811604e861607f52d31be81fd4b3c45219f8461234c9a2234488325488814b2c11619f813922dc98a22d403704480360a38141371c9be2264d470da83560db8c4932dc35e0dc8cb5350c0321a1814134fc6fa08046eb0b780c91b9c6e634f8dca1ad8dc5152c5be15285fd1b9c6e635186b235046e71ae86be37644c31ba86121b944a314684f1127c4a2127859112ec4c215f84b94b1c95a4b0c9ae24f493726b895921ac86a24d52bf15d88314aec46a14584f11d5c46a13e45fb14b85f91d4c75618887514adc89a26f88894acc80603f92af20c92ab22a896a27352a71c3872218f52a30f092994a7c59a17585ed4a6c0da03e5297042812d) (q (packedGroup 6 0xb182c2310545f371945d4c1c3d24c153af0f493ad517c3d203e53d70ef93d651447fb37180fd1fbc5ba0db87f5046c122046834115bc7ee15b87f950fc5a250f545b1498469515c57e17f54030778bc14fcc6b61ac8c55231c5ae50041ef0e081ed198c6622314d1f4c48d1d156c5ba156467b19e846104bc5ba4fc410b042812d514c8060ef866d138c50611984e14d7d35e1048416438544f21293e5512c2d609e543b18c861a50e872e511c45215084cd4fac59a4fa54430ec844150fc7ba223543b11484d550dc53613344ff1d384fd50cc1ca04e542f1c68821505d4162bb4f8b3e291ad407c50e3ffcffe407542b0fa92bd509c2e611241270499186093919107bc1360b281ed502c36e502488f177888e15849a716b89a5508c5ca4db4e7b16e8e7a15652ff1e1875107dc1ae19a8139043c10e07d432f10b92fe20e41571a6832e05541c319a81d204e415f070815d503c81e5038825057c69a00f815d29fc7d629f541f17686d1361c3d20f183be361541322e888202246c317586d11a7c03250441b706d803e1a781590a5c29602181111a0c6821b0541b0b68851504c68a050540f1c68861377c59a37752531be825e07f5203008929546dc74220d519f16a940d463c5aa17c4c7f2018c7d3e5d02a467825248d4f8b3e5816e0668f893e5cf9605c91d5401d00648e91aa0929031401d00646f8236414500708c823e40150434109196409824a483504341082260869005410d41246f4fff3ff91b608790413ffc2260868ffd407d202407824a463521b0929095461d21a46190160888ff5461c22e461521b41291ba0879209464d21a089824a464521b408821a4005057494941a4868226415541b08a8256406525349491fe08b9039505caf21ac8acd504d052087920d4f4cfc20868fb9461c25246152e34b887f54b1c5ae1ad93d217b4e4716b85ed139c4e617185e90fdc0da1f485ae0fd92c639185ed503c5da17a540b16e80e9174c5d213854070c580c14a6c5360334d5735592993b5c06a3b554031f389094ffc7d634c530f4c385ed4fec72a20853f7016887225c53f316885b634053ef1ac9161399ce6604153eb17787ba20485614f7c7d23df53cb07c921d4e7c1fa35d538f22d887d460c26a26a82793b5c6d615384b93a7c71a09e4d7735d8ed63a791ea09290113b5c20a08d82324054e9f086821e40a4d7735d919e3fc82264604d7735d8fee08f918535dc2120838ff50f7c3de35d83fa0f98d8535dcd760fa8e9d0f7c3f20f783f635e4ea71ac9381360cd823b583e63a94d830fc8eb60f68d814c4c5ae4c4426f1c6826d4d9cdc6030809e041534b03492b54d1c94a1fd534317285ed30ec0da0358c394c4c5a216e8d151a5c6961a485914c2c5d615852fb16b8f5b16e85b63414d1f34785b23d652ef086823247c490b17589094bac7ce3df494725192f920cc7fe4f788314b8d30a17a52c717292ad4acc2ca09e48eb23a89d13dfc5a21ee85de2424e7f14e860539ec94a4f34e771ee87f139cc73a20e4e6f1be92e139ac3fa38c4e6711b84e9393c8060f98831391c7e22554e2b4c2929d377c5d617a4d574d2929d350cd522018d4a31fc3e64d34b870f880fd2a0cc7a1b4c3ea20193411b3c6ce1b4863d11ec47a1644a7f0368f7d29ed35a17b481b4a988191ebc71615087ad26fc46219c84d1266c7e644349971af93c9261c09e13c41b31f581b125ad146429817642349170f69299079c03e079490b377856123fc3ea03e488f251880d21ac54616f85fd20bc88e15847db0df9111054c1521f786a911bc9322294043010846d1ecc7fe20b43071f683061ec47e3371939d1efc7fe1eac7ce20b40e30388b8519bc7ce20c455b0d8890911ac46a13c45531f38d31128c66e1cb44833718d4104ac0de00440e304a80e2140855231f936a1818e6e1658e7a12882ea2108e7e17787ba12087ce1ff893a4b089424cd899226c882e1fa880e1cc86ae1bf87a9128d36a39e850215f89a23998e761428e6a12884ee02787323558e2a03487ce0fe883a273810322a8101120c7ba17785610c5c062004412b0388e721208e661418e6a04a8e7a31f850216c9362134845a1c58e7e0c58e6d120c55204a8e7a39c80e21408c7e01a86d612e845a39b85d616c831639f87164a7895a4b0855a0ebc7b6209431717587ba4a792c6156412b39c80e229f8a8239d93461438e6a02a8011038c0e214f81290c3c86a261412b31f8e4e04a8d55077c7ce06cc7fe20c412b31f8e7239e80e22668956371852225a40e303881de1548c7e39e83623918e7a39b834a0598a7e2a085fe16085860c391521ee87be1f9914606c88fe22d899604a908d0c3c30e0d0814e00440e339b8e7231f85b239e89a60778a7a154855617585ea255895a4b0855e15887e21f9914603888fe06cc3ae44740e316c816622d886e04b908e07481b23de90a6038801e00c89161208059077c55226f92b239e910a3de81de01a91463998316) (packedGroup 6 0x37d8eea2a58a9a0b894b6004844224e80620ec9365041c372223810604682e212785424e184ce033867201a8461046c80252c8c4237a94b60e881f20f881e624e4107223943a2aa8e0200482e20188cae12740f752d947624e40e70dc834a1769326257889225692c22558dc616e80d204180f652d80e60ec809e014844203182e21408dfe25d8de5041c5da4db40ab0dc836209f80aa3be8ede2af8ac238382c603883a238240ab176932625692c22558dc609f94b60464043041827e15680423458cde20088123df94921f4888e32f404309f80aa041855a4c485da20384a63368a2e28a801201083820b880621ab80c207b813605881e1010ca2a31794de34085364b9806613484be4a680c60bb80421a492f51abc3821ab480f176827e041855a0de888e1ab87ba26994b6140894213489b21bf880e20088c5223c2d63b3849d1abcca63368ebe321455b3338cf220085ae33b8f5a4fa83a2038898214089a5127c37a52f410716e80aa09f890a1278d1239d880204187ba52d8f7e22392c21f486fe2649386134856e3bb85361ac8ee5041ce760348eea0f6855a263899e371889604194c6027805203185222378f51156cae22b780123ba855a1ab8ec6385899614d92e64f04ec70e0806207b8ec5344c5ba344490b09f849e242837a4ba8ec60b594be3b3c71e4e14ec73b18f123a38ebf07e91f5242c5ba3be8f3a3af88021ee8f2e52d888e4b086fe264856e4e186b23cf449f16e8e1d046d48e3bd40ab09f811a12785c216585861608f5a02a8d164f78cbd02ac5da02a84a71ee890a26994b61f485022508cb226c8802262880d02aca2e28a853600484d2133806602a449f04685c21658586160827e3448e1e39d880214d84d213386fe12784a650f929a0bb82d60b892523d58ec63a38e1607c83a21ad920539dcece4f78f11344ce1e3b793de3ce411b3d185c2165827e0468d1639d8cdd046c58616085961708f5a0de811a231880214d84d213386fe11484a650f801202ad29a02a82ee0b582e24948d123468c864b2901d231ccda1ee88c53d6ccce39d8ced3d1c5c21658586160827e3af837a0468e1e3d1880214d84d213386fe114849e129943e004929a03182ee0b582e20118f5638592ca3e24f474ba8f113afce1e3be8f3a39dc53620087ba262888d387c5da4cc4e0b3be8ebe53b880234ac1f203e889e0e54d0f1688e7532bc54203349973d68eea2658f45290c732515481320485de345498313484ce1c98461107d46232342c7516801109fc27e249898229f93be332427f2498d0e0db8cea09f8d0e0db89262908a460b183d251489d2244842a0e68c96548801109fcd0e0db892633a8d0e107836e0f487ce2498952201945227088f60e5827e32b4d0f10382c60df83d231bc406441486b4d0866d0b1c92621a82c624993d64eb80d233a42c724982c621ac36a0db8c6d0b1ce1e0f4892634a93ba15c80d20b194d231b886a1af8d0d34ac92634a81aa382551b107912d387c9265468e1e5438c6d546c1aa54649bf26f84cd549c2aa2ec55235168b3134ad51a31b42c70b192a231b42c70b18d2a4a8c5ba4d249832498eda33a898222892a1547c40644f551b0ac8cad136c54213649830349409249d4f224989c24b094b624989d224489c223d87fe0f487ce336839e254839610a827e329465b196813110cc98210c55170f28c99544cb0a0ae8b29543c3d2542c7ce03494224ab550716b94fd52dc5de52d53030db9301515c51a51584ed540c71e13454ff17685ed0c3c77a0c384e9064d0f63e1819242553231ff93214b1c36a4b148df0288ec5108c2be10842a323782a153ec0a22c249270f481dd126c92612652e711592e553dc2aa10b448712185792e8c3fa2e854c3263933d523d48e03e4bc703493ba2f1548f0f88eb9082c20a46f545b0df81360b394c1204cd1652387ba204540b224940902ac0aa11d859251685c153cc36e03485ba4adc3d24ad54ef53b83ca0ee8eb153bcefa0f88ebd1b6c062033462b187862a1b654eb18686261b654e71a586d913fc626115863213f54e30e082e25364faf0158fad537c6be53454db2128449535ccde534c7ce20183ea26e54cf29f8cbd12bc4ae13054cb1f3866e1ad93453e2c6b63e254c716e80d203b54c3018814e07854a7045811e09a4df352983720d88df1252c94a4cf54bf214844952ec7fe50f54b716893b14acc1364ac54b3345837238554af21394ab0b68449529cc5e0d78cb9528c03a01b462f185862e1f2549f0dc9111526c7ce2708e4d525cdf632f835e3184df70d8837237d549332283a2337548f4c493b2345548b0de9395521d20e47c823246551f70e881f247d5483102844123cc3e203e41e723c839501cc1ee04d81e601c547f0fa93a551ec3fa2e754774cd81dd4c3c7ce4c354730ec844551bc1f20e553c301984bd4ccd3c24cc932551accd2315839a0b38c81519c0d24ed4b6f1ac86b62db432f0ae87ce1ce83ce0cb5463))) (q (packedGroup 6 0x38f88c638e85ce3908c7213d8d49231ce7e1d588420388e3e09f8d49173cc7221285cd075c1d602d94a1230c6520949201229c5b234c46931a489ce31f489b20083a251b48971ff934d154c5ae154442b1078429056c84239f404b01281590aec2ba0ed8429223c5ae4df945103ac0d60d880e9221c3524c7422349b91be088920d19ec53219e486b3038bce2d483ea51f89ce1a48b211bbc72225542971bb829520bc7924bd44ab4619192095822a3fb40a712a84c1021c08626b80a622188d9002c1420028111019c0ce0198011204cfa61249261203c6b637f47fb16b92e11fac02e016c0160164573191810e113891e230423308c85711d5c84e39f45cf38c8756038836e2688e2e1738d491d5c0e20db875a1f38e3621885d6444929e4b18756310837e38844f73788e2513bc23a11dd33a514423b16b85f108dc4ee13d847602b418346691ae060917908cc23a1fa823208d90491fac23a40b824a3e5423b093825208e902915cc7ea15c8ff20958f9515cc24215c47eb469900208f91b911ec6a211e432b1f583291f1c3ce39c478310380411d5c95e03594091cfc492113456b31c93be38944eb0f487f90e4c8a60e4893215a84e91ccc59a4c246631e086611c8d336371880650a46eb1c784d51b6c71e14c84d115cc2463fd41030fe87fe46d810227385724d694fd040d1b627380a204046d70d6813d1abc5da1758f611a9c3fa1ce942220d89ce1a4c8aa03e463f16c8e1d13cc00e11580ae13c463716c94fd18ac3e23b243cb0da83c9188c72a09d454f15387c2188455f0e6855d188c63e1f1854d162c22647c455f0aa8429132c71614c84c9156d4fa2c744e74a78cd912ccd320fe8c99106c6d612c4417162804d0f0c8fa23043bb1c9827a19f84d50e5c7ba1fa43932298dc624c895613943474e6856d058c16227042c70ad9381079c45a157416323d8395010c2c607b80421d68162218912e3fa881e079831a48680e10b1c1620b18cf603487ce4ed8efd07bc54a07b41e70798536106430f425816a42c4303156911107bc53e26f41e71ca882619e84d5058c3c20c3836e0f483560d281ee058847e0c086b2547886210181e644d82ce53a862a0ee80120d185824da43030f48cc228e8a3633887ce0049452201895204a8062516814e270809e32388f6013839a0e4858a0c083410c3c3c207b8162010830e1058861173c7ce51794c1105c47e14f84d21338722118430f444837e0c343bb0ff8cb20ee8c760e691150f0c1ee0ba84160d283c210181e5156d51a43d44831fc898e120899d105c41601089b605885b615685ce03492b5173d4ce337455b105950e0fd8cb21b485d632e441707b82ea0df90e231b841644044fb1ac93d9107ca7a24342bf1f389b907bc16201081ee13e82be1f3847e26d8c664fc84c24da853e15f9146313850a254898631642bf058804207b84fa0da86be26d85b60f4853e106889a0af841d13ec162121c36e03485b61f3945e0f492ae263888a03e85ce1fd86a612188a107bc16211f81ee21884c245886b21af8e1a5438c6507bc55a0da836e3188a0628287ce0f48012317929e25593361fe883a02781ee1cc847613e455b058855a1888c621f383d21278c5e10b929e25593361fe883a0a18c45188c5b61af94d61f394d21fd8e2a336455b06a80d254393ba380454f0c192a620944a73e1909605c90b1127c5ae241890e120d3364d68869106c72a13443cb0ac842d0c3c4020f4913d058c162010854a53c8ca24f988423428406334945227489120ae83ca4dd90ea4f19469058c30e058841a010853632a8cde53b84d21ca92d2322839a07c840647f441b0c394ee0db92a105fc17e1a743c3104841a43943bb0f095150c3c16254383d2101913e218854e0f491160c3839a0ee80fe02786ea1b08c850eec8ae27494510c3cc9e33687ce4a789564cd87fa20e809e02887321d58cd507bcc460288c59079d35e44541630798162341836e07b8f09058c2c65438d0a2878a2233483ba34085d64a789662558dc603f809e0c3836a0588ca20ae842a51a94050c3c42e0ae8ca10b1d38a01041ef0ee9349079c5ae16e8d05058c36a0db8c55010c27e0588cfe058827e07b8cf6079804214f89a22608cce03888021c0943d07bc1e61ff943e1bf9385079c16209f8ced078c50a11980a21cf830d058c16209f80d24ee8f05039c50a11980a20394163010827e058804214f87ba17785ba034882e4ec805224e848203141633bd853e268880226080e23ae83a20f88d29046c6221cb410718d872d039c3e21cf8e6502ac4664b5404302a804209f855a0398cde2008812345949250f888e1bf92b252540e709f804202a855a0398106200811a0d28df20b89481041ca163368a1a32c89a60d7850231380120b886d9039c27e02a855a03988022238106046c9a650f850226241072008ca632183e20e881f20e588f652640e733689a614084d21bf94b902ac04203483620d280aa0398106) (q (packedGroup 6 0x1bc82921a788d6044429f01b84524d8423b0f4896506fc3e21a440870a78085069cd8623140eb16e80e9065c26239b415706f8155063c4fe01b40730b28071060c4f201b417b0f8883d05ac18e05a818205e8186468418f0698196063819e47441a745e9176069917d05ac16a05d891d040d172455876245a40e70f3889501dc7ba15b406f01b80e611582b212a807621288462ab8ab2143823901dc06e12a82b211580e62ae80762138aae0408a8901dc63201b807612a86262ac874a1cd8aba18e861a2a987ca1ee916d039c2b201d80420394457039944601d806e115894a03944572ac8a9e53a93ed106c92e27185d10e4c7420f388390acc06e294423b08e8a8909fd18e250895508ec0a21d083fa0e480fd039c06e27940772ad806f01d8a6e01d827e2bd823a01b84aa0ac8af221285e628f8ad603480e62a442b301d827e2bd84aa143872225589fa463894a2b5427f01d944627e423b01d823a2bc8afa5078a6d08ec4aa01d823a2bd89a22b5850a18c86261d28736453853e27e423b01b8076213937a27e407709f823a01b875628c807609f84aa1f388fe22b89d21a28a8d09fc23a01d806e09f93be21186321ba81fe28390de07c8a1109fc0761c889565418a460fa950908ec27e01d84aa0ac823a4ef8a3108ec50e1bb82390acd3be28e427f01d863a186827e1f282b21f3946628b87ba291427f01b884a01d84aa18c86261d2827e45c42b301d84aa18c86261d2916e09fc7ce1cd946628e407701d9446275407709f84aa18c863a189861a29a8a6201d8a721f287ba2688a5a53a86b21d287364a2407729a806e09f884a17994ea01d94e2275407721285e629686b2280800e29280763eb427f12a8a6629a850e16b88061cd87aa27289ce24c935a17a85c6275894a1388a5901bc06e09f89a225289f101bc2b211d898612a806e13b850e27d42b3252827d01bc98609f847601b94460ac89fe200839e4e487ba21a42b311484c901bc47609f898601b8a3210684523b58a760db93d60ac8a8d106c27e27c806f1528452115800e16f841a151806d11dc98611d8af212a8aea4a789564cd88060ef91b62a4447709f854a27e427f261827e12d855e53a84aa18c862611d8aca2b986b216a4477261827e12d855e12a85062b38ad21438476377450712d898609f855e4be84aa17c85d6141847617a45f312d827e53a941618c86262bb84aa16ac74a21887364a3455f12a8af22bd8aea1438dde255933619b44b709f898612d8a6a2bd945227388aa23f8a3912dc98612a84b629b866e27388aa23f8a3d12dc63209f86261d294ea12a84b6296850a1ac87364a0853e27544b7261863209f86261d294ea12d84aa1ac873645744b751489ce22a88fe288427f26184b65118e7e21086ea237855e28f827e280455f0e689fa4c08a7229883be24344b712d944627b44b71f1944612a850616a89861ba89da17c896e244855e277406f01b84b5261c9ea2b1804229546eb11486e9106c45211585be1518419252c45250d47e335588691f1d44627c466f0ef88064f844ab2898a5e0348aa24ee8ad9049c12612a459f2618fdd0e5c59e1ac839513dc80619b933a39144870ec85510d5c4f626984861f18d4e26d8d6a35b88fa4f9884a0d580e11f1c7c63928a7e39747c751380410d5c7d20d5933e26393361f18d49121c9a613d88fa2e58b3a2c18b7e1f88606212848603847e32e583621f488fa14e87e22e444bf4b984bd174c466142873617487a9247c16e48c43071f0830513dc9a613d8c9224780e2212860614f8b05247cb06103804230a44f7269894a13d87db07b8b9513dc8fa17884f60f3840e1f6804226d8d6a1ce891d1f6c36e17884f60cb8b3a2e481aa21087da310494b26985e213d80e2212837a112844623e86060a983b2140944e2e58ea639f8b91247c7ce0db894a247432f0db832d269cc963a687ce398946635c47e31f894c1266c9424cb48fb26888fa3a0899a0388e8639f884209f8d5923ec9a2320899a03885e23a1836e23e499f0f384f520dd3aa20d499b2688c823a18b8a35693e62128e523788e8911ed2de11e46d703586d5183c01e18341974758196473423708d80b115cc4920078571051c0321a1818a05146ff1bf8975017c90221d805d25dc9763f38fc208a8fe1265cf720898f75262c98a421824a42f498b089821e422498743382264484983459899a456497725d90d2089912525dc25608b90bd254c21242f494f3f3820e3f049430f49371242c3d2242483316887ba1f3883124ec7ce1f1489f2128605226c0d20db93ad20fc89e226473f3bc8d8e33080d24ee8ed11a2c3e61d0880620f460f191873d002c68a1bc8292002403722f88d200d860e253491f1f388390aec39e0ae490f17787ba4c5490b1ff83a64ea866d157c3b615748fb0cb84f523dd2c252d48df2a1827e293462f1ae8bf9046c61204644a318b84a1231ceaa35f83da3a845cf1e882fd13dce3613d93e62de44f7) (packedGroup 6 0x3b80fa0ad8c2103ec6da30840ef03b80fa0adc2da1c781e309e81b34b384d503ec0ea03b80fa0ec8056214844a06382ca30485da06c8ce21b48c3506cc37218f866d03bc0fa0ec80ea01586da214818e214949e03d8d1903ac75a01580ea214818e5278b3103ac33e21a40db03b8bbe03680ee03a8d924ef8ed903ac0ea03b80da01594ae1cf87fe16e81b210283720ad40ef03b8c2607880ee01580ea52b8c222688bfe0c38bdd078c0ee2cc41b301594820f794ca0fb40ef03a805652b80da268948210283de0b283ee130835a06c81e203b40db015948203683ed0adc056138418f01583ee11240fb01582b503ac0ea30580ea2ee80ea30680fa0d883f503ecb2603ac692063847601580ea03e88520b684420ec835e5428d910d7c3b253f89564cd940103ec056112855e44440eb0d783b203a88a225795064a780fa374418f11d87ce0638cca12c8c2d063c18e121835f015835e50684410d7c05611291120d783ed063c18e30f40db0368b0d0decb122c28b2a0de8b2d0cccb5e2d68b3e1f3837216e83310dec3e60b143331ad873a0cc40db036835e2cb43334d187bd0adc56211041e31ad924104fcc1e2eb8bfa301862e0ad81e1015c0561ca93fa10f88260c68279015c0560b6871e0c4827903bc13e2eb40570de805501dc6b61af89a22fd40571a08055019c536019405701d8bbe0e080762dd80760d283323058b2e30e89a2015886a16980ee1a2888901dc6820f680762f0834a15d886901dc73e0e0834a3328cba01d88f626443db0f68b621f4834a3df88690f6c69e0d283da4a8834a21a93de2cc469f1f4834a21a8f7e2f743330cc86821a4c6ae178847617b89561a2cdc62f68bbe2458b5d0ccc3820d283321a0c2d60c4944a26a82690ccc5e211d83321cf8bc253f895e248886a15d80750ccc7d20cc83f62d883da1f843f74f788690cccbde53f895e2488d0e0cc87f50fcc50237740db2cc80da2c341b31cf8b2a2ea813e308418f0fd8d2d036cb0a0368afd04fc6d60fc88ea06c40db036813e4ca400f003818d01dcc4a33286b601d466f1b984c2492843a490431f1ce87b1048c1220c7465721194a918bcb6e18b464314486b21fe45f341990361f9906d162c546162445f0d9845d11bc64217c40a3028846d08ec3d208e42ab0aa8eb1193c88e35b45df0ef85dd172c7020ab877508ec90608e8dc64cd85ca4af41631f3816113cc20613c417b05e88f118ec6fe45a42c30b0889911bc0aa11b8b85117c45e0d68ee118cce120108d39177c3ea177462b3548926397462731f8bad177c3e635f44f716887ba17784f5186c2aa2c2461311784b510cc5ba0db80d210c458f1bf8f81015cbfa0158b2d024c092163460701f8019163d2663e7849249544ab46c91fe0879039123c98a3f3448b1a686dd07fc20607f446b1638415050c00205040af00c8059026c75202b846a4b64093024925a1258f99024c48a1238fa1001c0920018099002c8d20024097025938e48040970088095006c01a50484a917cc75e1a045eb19d826650c45d30c98d3d171c7fe20d45ab2049269164cb4e2d786b22d6458b2e88b49160c58236d83be36945830f483ea3bf456f1bf9125094d12609490890bfc2060bf45635068445126c41a1ac849904fc9c6239813d157c3720fb454b1198c0113ac50a1ac84e9151c3ce0ef8b9d13ac7361de897a24a9336174434f0da834d113c40e11344ab00684a901cc38201c44271098b3d0d0c0de05383410a1c28613a453b0ef83d236a42530948fcd141c3664c644ff0f38c9d0a1c286250404b0128341083c352083404b16486a201244f7251856113ccbae0aa8b950edcbda0ed8bad02ac50a02a447b14684d1109c7ce0f39321107c53a54043e303493050b1c6b60b143371db91450ccc80e3c5430f1ac8e79084c3e613d40ab02880a9083c3c616c842622185ca107420b0cc833611e415f0f8815e0bb88461eb41c315f85821aa4193064923a1629031064c212483823e409415f0bb84fe05781c2033415f4e582ee13c88460579486064820a48e41934bb820e46a415f211948a0bb8382310830e057819113fc78e211882113cc84620883e21c181fd0f8c84650b422f4b48821084c2120839051085c22e08584f208483e113cc216482823e4084217090824608590150c3c30e43d44ef1bf90d1058c80607c83e60588e4d0c8c32243e44e30fb8441132cfd208991150fbc2d60b28b020b282d62cd80d20b282d62dd93ba2da43d7215860503ac89203a41a736181a613283d60fb8d95132c62a362444f12d8d460d3c3660d38cc510cc43203c4027193802611344b712d8c523518c6912dc4b637b836238444b70d48d4637e44ab19281a24a541131bc829204442b3020817208782b111dcd1e4c4859a1698d25115c8ee2324283195813105fc28205f44531e188550f8c20e412422f0f8822e404822a40a422f095822e47a43e340b91ee089923502bc612185874d003c00e02b42b3)))) (q (q (packedGroup 6 0xddd0da43090ce1f98d810c9d10242e82263f2415f0578fbe3da8fde15c8fd5052c31a012840e1bf910e415858e42a84ee45689820c980321a1828a0dd845605243d325d80490f0c04a0eec2c60ea84d50ecc1fa01240d317880d10c8c3260c8404f15f858601343ab19d8139087c15a090409708780950e5c43a114418706185d10dec02a196426b35d82690bcc04a0bc427719d866a1e941531d1815108cc23209d42ef0e6842103dc0f613d84124ba415b1d5815a07b8bea0de817b2f18b49056c1ee056839630982ee0de8b5e05e8bd90e5c37a05682ee0db83960f884262d843970e98b6254988990dec2ee07b815a1d5837a2cc8b2e2bf861a242437b07b8b150dcc6fa134435f09e813609d417b05e8bad0d6c4b611386121178cf9054c4721b281510d5c2ce09843534478fda092908d015c5ae015420719d8205064c85a064434730d831608a8ce21b485d6346433309384790cac6c22f5431717882410c3c7ce16b8481081c2061bd4107081810501acece01a42fb081939d0bdd18201a404b0128069046c20604642f350380690bbc41e01a422f081822d0b7c20650c42db08184a10b5c20617342d34fe80690b3c2064b441f708181f50b2ce9e01a42c708192c9099c26601a42630988069096c25a01a425f097806904dc13601a413b08181390adc2060bc42a308182f50a7c2060be429b0b7806909ec2d201a427709e806909cc72601a426b09a806909bc2061cb41fb08181f9094c2ce01a424f1ca8069090c0d20908c1e2f58be651489ce22a8b2a4d58b59090c1ee08a40d308a81ee0348b2a3088c1e2d68de22f540d308a81ee307822a07b8bd608a824207b889e4d485962ca886a2d685561f3822a034947e271851a1528579090c84a17981ee2fd422b3c68d2237580d24ee8f65088c62201a42173f182423f841e70c681e5083cfa63e482263db420b3db905e403857241941e7012882619d8139078cf5e3c986c2376400b22f8009003c00e1c441df003881906fc00e15341bb0038315063c00e1b340130038011060c00e4a94107187810505fc47e1b8415f3f98fc20a68fd101dc076094413f44782563f6412b06e848903ec6fe45240f31c6806903bc26e01a40eb04781165298d7601a40e32119425036c3ce077400f0a7800d01bc21609c8069003c06e003851e06040d709d812601a40b302c8d7a0f48ea902cc3fa0f38d9501ac0da03580b201a80e203a85d619340d735480b303a859a17585ee25692c202c87b61cc40b303a85d601a80e21b485e218a89a620788261c5886102ac59a17585ee25b89122578892255933623883c61f580d620e406b01a80ea1758a8202c806a03a950a0fe80a902cc0fa01acb3a02c8d5a30a80ee27089c627392c2248935a04a89a603c8d6a01a8d6e31087ce0dc8d0d03cc0ea377859a17580f104ac0ea377859a175815e35a80f3143812a35740ef03b89a60578d4235a40ef03a85d635280ee35a82ee03c8d6d01ac2ee01a929904ac1e64d840ef31f8d5102cc12a03a85d603b852a258897e1f386420d2813e11082a613e873a02c413f03a85d603b852a1f389564cd83b239c80b103bc0ea17580ee04a813e05782ee26980f339187ce255895e4cd892203c834a343413f03a85d62ce86d22e0412b35b80fb03a85d61b48e5d03cd44207740ef35a80ea17586d239640eb03b80ea03888fa0d5875607b8b962e487ce1ff80da0e5898e248933610687aa2908b8d03ac0ee1f680ea0db80ee0d580da267883103ac0ee0d58c7a0ef839e03a40ef3598e5632293be3a540d716c93fe0358352083832a4f3842e03c83aa0f0817d03ac35624380db03a80da21a40eb3588e9239a950a32140db07b8e8d02ccd4a02ac56a38f407b088807a471822a465407b086824e48b407701d824e0928fe101dcfba095909101cc2ae1ce81f231f83e60a8406726293d212340571ff8935012c04a3b3804a01582d652980661ca81e1015c04a07b804a0b5805652f40672528065012c07601e8076015804a1958b5a2cf8b4601c8c7d01ec05601286562d78b562d68b3e212947201e407701d804a2f680561958c1e2eb81be2cb407702a804a015865603680b201d8c11036c04a01d8ba502cc0aa1f3804a0fe807a39c8b26270872a13585ba4b0882621a845a1ed856502ac04a01586561f380aa542946651e40ab2c28b2a0fe807239c407b227884a14082c6063407721293f901cc9ce4d6872a13483f221a404b0128b62012805603a94ae3098bb230887ce0fe8e7226889ca2ff893202a8c0a14689bd012c0ea01594ae01c8afe03b804901cc0ea01594ae01c804a0b283ee26889be146886a04f87ba52d837201d834501cc0ea01594ae01283ee26889be1408379012c0ea015844a11080da52b800e26894a6004812a0ee846226f84d617d851a26a94e602c820a09a80720c2807a105804903bc3320fb40eb03b80ea2d740ef03b80ea30540ef03a8c2617680ea1b48bd903ac0ea) (q (packedGroup 6 0xadc04a17740b301280b10a8c04a18c429f01285810a4c04a0ad428b0128be9092c04a2fb42470128ef508bc04a3cd42270128f41088c04a3c0421f0128ccd083c04a3be420b012885d07cc04a21841eb0128405079c04a3b041930128d95057c04a36e41270128f0501ec04a01e87161c2804e05681fe064407b01384d208c85324b3404f012804e13485420b5815d013c07a13186721c287921df879604982c606b82de0ba804e07940ff03f8fe9079c4be118412707f904101ec11604780ea079804a045811e049815a2168079079c79641041c3012885906fc9a201041870128185069c04a05683d5010c1be06981ee2fe81e601081c2010945227388aa27189221f381e61d680721fb935616441e706f821e06941bf178804206981be0c78dca1b08f49077c15a0d140430128be20128db201280423cc41bf06f831e06941c3334832e3ab41bf51489ce4d681a64a78d020699452273935a4a788aa4d58dbd069cdc20128bf23cb87823d3418f01282fd015c7ba15485ae1768056104930d061c15a21541830128041053c04a0f5414701282a1050c04a0e181820538146050836630b418301283fe0699105053c04a3628147012814601281a610081420d3838644141470108ee1050c04a2d98dfa0108d35048d3f611b40fb03e87a201b410f01282d209384d60bc84d219e8861034c3fe012c0d207b82920128181017c1fa410404b0c482920c9805e079804a043405f01780d1012c04a3fa8256089916a05090dd017c1c204882e6012829207381ca06b81c60a281fa179863a0b6820e44b805e0d5822607c85f20538f0d048c1ae0b981ce0a481164d4889e051851a048405f012805e0a7414319d81960b98331043c29244b40d3043818619d81be034804a0b88139034c142043818606f80d244b804a01c81de07a818e0b98c222ec86a62d841eb061810e06f807201280d244b814207786760e8813a0b98bd62e786a62d141df2f483a2306414306f80d205041bf06f81c30e0832506fc10e061818f0ea8049061c292060c04a401810e01282ce01280d2410416307e9055057c1fa18e414f1248349052d2260899061050c04a08b8141051c1461f0881d051c182208414303781e6034815e052840a0c181160c6830a004824607740df03782220a49041048c75207040df088904209a812608882a20888186058881604881ee1c3801205181ba037814e0c1837e06f81ea1a5818e1704123048837e050418704982220bf8d75049c2221c58125058c126088414708881430ff81a606140e31a188b6219814232d405f012816607381ae071805e058804a03882563fa40e30c680e1017c04a0b3820e409922247e91ca0d2860e00c824a246805e22f836205141f308981f208243574178226488434b48a822641940870a48855000c9ae236888201f84de0228002021433304e82590c9c292112431f3668f0e5438cd10b2c2c601d40e33ec927e4a1906a47980e2092420708182650abc2ce061426f1be826d0a4c0d2012829208fc2ae0b2823e08990b50b2c95243942af2538fc50a4c04a03482160d582f9091c7de0d04217085912643c823e3f842170918256085424743982463f3428b26892cd092c646124868604b86c5061c18612a421b4848f8e1249215003c826207800e218417b2fa817a01c421318581fd058d24e095903504bc49225c887202b40ff08990dd038d2921f9928501cc0e22c580722cc80fe0e78b1103fc0722cc80e22c5821a2c9815a0d195122c2873a0f385c5038cb0a01c8b3201280e22c98b2e1f3815a0d1873a0c789ca25f85ca26886b22c640e32cb80722cc85da2c282122c440730588b162bf80fe01c88462c483ea038815e40184362c2822e4f240e321180e2079822e41040732c4834604b8afe03f824a2cb83ea4e989ca25f8b0a01c873a027855a13e92ba2c6424b03f83460ab8b0904bc1622c58afe2c9884a22785e62cb8b1a04b815a14683462c78b121ac84ea53482a60d294d9058cb122cb80fe0e681622c240ff0128b162c283ce2cb828a0d1893a2bf89ce4cd88aa0928b260cc80fd0a2cb2e0128b162c283ce0568b2612783ca2c0827b09e81360b240ff15680fd092c95608dd29e21a421b2cb85520f38b09081c1ce0a84187081918a0928185076c1da20b420712a8226061c4aa406821a3fe415f0e081e5052c44211180d301280d20ec8065034c0d21e5810f0ec83d1034c43e10e83b20f080d206b81ca0738166052405f124860e007805d013c01208d804d034c3c206b81ca07381660ec843a10f804a0dd82060c9859e043815e3f984c63f687660348851043c9960f9828a06182260439129061c03243090c606184c623383e2432410f00c82260a4911a04384c6233911e0f8c87212580590a2c3e20a243e7426822642743e3183891a22f857200c81860a490c10a2d0ae435913a0a285710ddc04a0ec88160f081ae073843a10f83260c2833a0dd83de13243db0898fd1) (packedGroup 6 0x4b408700b8f2a36a823a3ad86a614180aa09e8e05015c02e01080263ca950e36b40430158042021880a0708052024802e36a8636255853a07a80aa01e923e0a18eb5024c02e0148636255933624980da35e4087015815a02a404301580aa0568052176822200b932625692c20104057202875a0218056024853a0a2409324980f63674057088833e091404352d824500bc042014805633a802e139405733987ce010805216b821e13f8d3100bc02e02a80d225789220eb821e010802e02a8ce601485ae03480264e8836a0d78c4d010c1de00bc02e33a809230c402f087802e0108052144919e25593360398c9d00bc02e14680ad010c02e1d6804201580af05481a5015c0520878ce607c811a33a8056336402f33580ae00b816233640af3358736087850a02b805209f8c3102bc0ae05384cd02bccd61168cda05880ae00bc1521d6820600b808618241631cd821e014899a30c40af339846614285b61264093054805202480f2134409308785020528046335873609f40533378f1e368820e02b809200780520aa843102bc16205080ae3c7820e36889263c84163380820e3378da206a8f1d054c026031c14e17f84d2133820609c80c9003c0c60034047011800d053c53e003414b148800d02ec0ba00340bf02f800d050c2520034063018800d02dc0b6003407b01e800d03fc0fe44b413b06181c1038c176038412f00982f1024c0260244123009826d03bc02603b411b00982d1041c02604140fb009811903cc02609340d300980f1032c47e11840b311f84c1010c51601040af04d824902ac24200380aa06081e102acdda0a78dce36993a6273935a4a7824100bc52e0104027009821602a802707e806607e802e009829206381ca0c6801e02b87961e6814902bc1fa00b80fa20a40a70e6801d00bc02e14084d21c5818d00bc50200b80de0dc81fd01cc4ba01c4093024839a0e98f21024c2260e8820d01ec07a1e584da01e829a1e582ea0b2407b0a682ea07a806a058877e1e682ae09d813901ac2b602c404f0f383be35e402700b8536010802604580ba013825207181ce06b801200781fa11a830a4b3834207a83de0f68219013c02e14d83ba09981b1012c13600f402f13384d200b813601282ce00980fe007404b07b804a01e81f1012c13600bc2c6099803d009c11606e802617a803d009c11606e84d202f803d007c0260b38fce0078989009c076007c0ca030801e009879a1e48091009c0ca0038026024802e011c536010402f03280a5009c01e01280c1007cf7605080ca01180c24498092013912e029801e40f91da496818e0628032005804214981224bf925d007c04206380ba149801e009890221d802e41f907a06280ad00bc02624088761fa8166051401f0078fb6411900a00b818a04892fe413404f032804602480c21e287a244981423dd806a013926249a9052477927204b846d011c0c201180d2030414303085fa15b80c206b80ca05181f61e68091034c1ce05140cb01e912e07c807a03081ee06340c308580ab0b3823d029cf764488492446406f150800d01ad26a3e9818a477404f01385a9011c79e44b403f01180ea00f803b00e801100fc00e029815201a820a030804603a801200f80ca12b80aa0c281ea0ce80d101ac06e01a40d303483de0b59245043c0ca00340c30c4810d011c0460c480c1011c1ea03a804600440cf033800d011c0460c280c308c89aa09a404700380c2011833a05083de0534153029810e0c6881e01b882603c81f1053d1060c890a1043c06e0bd40c3030800d02ac16a0c082a1029c1ee003406f0be83aa04e821201b409312e809201040731248041003c10e21a82360ae817a08a80720db82be27885ae1f3814e02980aa4a78bb6255895e0c193362488b9e0e487f20cb8bca1ed8bd6054800d0afc07205e82ba21a929e25b891208d836e15194f62e7423705e83be4e989ce4d682360aec14e2f480721f394662d5422b043817a08a8b462da81aa01c422b0b6810e1f3814e05e80a620193a627189d2248891221a82de168836a1fc82be0bb87b61ad822a03c88250a2c1ea44f422b053822a0ca8b59092c24e08c414f053807205e94f2043414f01c85e2056824205e810e0cb8b3d029c0a60538b4201c817a0928bb64d58dc6241895618d8bba05682420ae8b99053c07205e824a0f187d6229814e0a28b55053d2aa09240a705e810e029810e05e824a249814e21a424b043824a2ec82e2178815a090832e01c42e30928b620438c1a5438071053c0562d840a70b880720db815a021814e09085e61809112010837e1ac80a645842e330689262d542df2dc8b6a1b08b350a2c86a056810e0cf8b59081c5be010410f2d78bda0a2810e01c815a0c5935622b89d2189410f01c8bda2d78206305828a4d58dc625586360438c25081c28a13c828a0ed8c160a2807216c820610a85d621a42070a2839a2f6404b0128205003c04a00342db012858905ec04a05e42d70128359))) (q (packedGroup 5 0xac2f6002c0c2002800201b8042051400b000806e011865e03e812205f81ce0194003134800a00080ca133400b19c84cd000c4d206f80f2002807a0828001008d05a49e8faa47891c20ac921d005c016011401b07a806a006401700584c6035820218580c9006d1c2416908249d86063ea401704d867e00f82660328046134400f04581060354003000800b03a8039000c07a0008f861348fea003801649490de03f80820508266022909621f887a006886e458865e24f90b2129800a00c805a45c80071a3817d000c07a02a912e00180b63fa8002040916a1da8256458814202640033fa80b641d807e17a90960178022097808a437887e21e800245c81b642c828e0388036458816e1a381da444400745580760148ffe432808e013802a00188b22348072442805625a81b645389ae0759071015c08e059808602c805607c407300188b2234802a023804e01d80523ff908e432819e05b914642981b624f914e26b9071001c052423800645080763ff837900ac08e013816602180524238006450802a01d8ffe4328f7a01c817202b819a4299072442869a20b92f245291520a088b223482960559131023c076432911e023838a00b408f02390ee01d805244c809245380de0e54093014908e001914201d8ffe04288b223490ca00289ae429907224f80b601c408f01480760a98269021c05201d807a03b813a45540070148076024826a02180760148ffe050808e23688820148005023c0524238fda0088076432808202486663ff848a429808e044887e45388b60a091521989155024c076014826a451807a02a809201d805245580de06f8209024c052423864a1ae8076014908e43280963f640871e79155014c076447830a014802d01cd1463de8072450407702180760d4809209782f5024c08601d908e3f6914a08c80923de809e41c80ae23088ba220808601d80073f6835200140af05c81a2429893e451409f027800d024c08601d82324528fda42380220d480b641c807e504808601d908e1948fda008835204c40771d68092096826243b80ce452803e0748075024c02604f8196452408702a808601e90ed021c2a6047803b033803a04340771dc8335015c20617f4053432838e43f404f059803d010c1ce01d402f0108052013822200b819201a9509010c0420138152049404f010804e014815a02a802e0548f2a36b82c2031404f010802e0158086543804e010802e01580865438dae0db85e20c387b6) (q (packedGroup 2 0xb801e02983a2079815e028822d001c00601282f5001c0020028006053806e02e80be008820a006400b000802603c80161354007000800a005800603c84d5001c00a001804a008c00200582661354007000800a005806e053804600a80be05084d6197825e04a800601a820a07a8021) (packedGroup 0 0x2011806e05280aa002800607e800e00580be004806200f4017)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14082 : (runProg 6 (evenMask 217) (s14082,get4 s14082 0) p14082).2 = 0 := by rfl
set_option maxRecDepth 524288 in
private def s19972 : Store4 := (N (N (N (N (N (L 3589 25818595386 3589 3589) (L 8470687283 16795915839526 8470687283 8470687283) (L 108187 8316179042037802 108187 108187) (lf 206101)) (N (L 78485 8880226095370264 78485 78485) (L 8740695599 16386966215788 8740695599 8740695599) (lf 61197991) (lf 207763)) (N (L 7394316839 13218583964718 7394316839 7394316839) (L 9816541705 8597100506931214 9816541705 9816541705) (lf 32275027150) (lf 58820192)) (N (L 14642600485 15349175054344 14642600485 14642600485) (L 15725791765 64022588 15725791765 15725791765) (lf 64868023) (lf 39868440))) (N (N (L 10231303 30117249096 10231303 10231303) (L 16257413687 14526162438192 16257413687 16257413687) (L 34553049809 12668021796912 34553049809 34553049809) (lf 208167)) (N (L 48053911 13215362735134 48053911 48053911) (L 25954186935 31711090696 25954186935 25954186935) (lf 6489131342348980264) (lf 205711)) (N (L 86569 14596199980078 86569 86569) (L 8177645701663880 31181557796 8177645701663880 8177645701663880) (lf 34557255405) (lf 17337741772312)) (N (L 14910508559 14523470733332 14910508559 14910508559) (L 12041175985327126 67233908 12041175985327126 12041175985327126) (lf 66451179) (lf 25005945886))) (N (N (L 22722974343 33885845616 22722974343 22722974343) (L 50688665 15971286831160 50688665 50688665) (L 118467 16379960391736 118467 118467) (lf 205113)) (N (L 8140299 12804386479144 8140299 8140299) (L 25954185905 17615038731272 25954185905 25954185905) (lf 28628523) (lf 201607)) (N (L 14107824649 8880642438765622 14107824649 14107824649) (L 11759150178276366 26351274026 11759150178276366 11759150178276366) (lf 9023792654426288) (lf 28496930862)) (N (L 32397157033 55418960 32397157033 32397157033) (L 25473621 6697147352768548 25473621 25473621) (lf 34022746348) (lf 30108860456))) (N (N (L 41492102 13214557428760 41492102 41492102) (L 13081846043802 67223100 13081846043802 13081846043802) (lf 62247653) (lf 204101)) (N (L 15281266963598 8881052876580904 15281266963598 15281266963598) (L 11406618186253316 22854259726 11406618186253316 11406618186253316) (lf 66444011) (lf 83500)) (N (L 87595 8882980243169344 87595 87595) (L 54894281 67199024 54894281 54894281) (lf 13097123365570644) (lf 15419385626688)) (N (L 48588453 15349987703844 48588453 48588453) (L 15422343712920 6204154091426854 15422343712920 15422343712920) (lf 17694791418048) (lf 48788526)))) (N (N (N (L 75399 32261070906 75399 75399) (L 5588619149531696150 29975148586 5588619149531696150 5588619149531696150) (L 17209720673434 15965762910250 17209720673434 17209720673434) (lf 220441)) (N (L 77335 8881875362824216 77335 77335) (L 17071663 34421718636 17071663 17071663) (lf 64868007) (lf 218465)) (N (L 5299825134215644166 13219120837678 5299825134215644166 5299825134215644166) (L 10890807817 15962004813838 10890807817 10890807817) (lf 15195757161) (lf 99960)) (N (L 6589011495 16246152157192 6589011495 6589011495) (L 6128982939130169364 31725246526 6128982939130169364 6128982939130169364) (lf 13237654830239800) (lf 25809682456))) (N (N (L 43848327 28508203086 43848327 43848327) (L 8739115545 16247773255728 8739115545 8739115545) (L 34418834640 15966568216624 34418834640 34418834640) (lf 210223)) (N (L 7656974857 6767927609027614 7656974857 7656974857) (L 25819968694 5992631513925640 25819968694 25819968694) (lf 32407670473) (lf 199029)) (N (L 14103629349 16521157978158 14103629349 14103629349) (L 107211 67192868 107211 107211) (lf 34557255377) (lf 14594742986782)) (N (L 5444222897720151054 58542116 5444222897720151054 5444222897720151054) (L 126681 8174203796737060 126681 126681) (lf 17351060346042) (lf 30106239006))) (N (N (L 22588494470 6415121007530008 22588494470 22588494470) (L 95803 34418290744 95803 95803) (L 120483 14319978842172 120483 120483) (lf 199997)) (N (L 95899 6767928951204904 95899 95899) (L 25953923248 8316174478635016 25953923248 25953923248) (lf 65919723) (lf 219517)) (N (L 24876765863 13219135520826 24876765863 24876765863) (L 27836386959 31988440106 27836386959 27836386959) (lf 65923827) (lf 13425310200886)) (N (L 63013041 61980268 63013041 63013041) (L 25473609 17615851380772 25473609 25473609) (lf 51303210046) (lf 23596))) (N (N (L 13381139 6767926803721240 13381139 13381139) (L 17205014647962 15971289976900 17205014647962 17205014647962) (lf 62245573) (lf 210255)) (N (L 20003 17339889283112 20003 20003) (L 30791799493 7329638468569102 30791799493 30791799493) (lf 66444005) (lf 51211318)) (N (L 5372024291182003210 8882981316911176 5372024291182003210 5372024291182003210) (L 32405562063 27963990066 32405562063 32405562063) (lf 64349909) (lf 26894725192)) (N (L 64317093 16385209064484 64317093 64317093) (L 47643 12666679619622 47643 47643) (lf 205711) (lf 58769454)))) (N (N (N (L 26080781446 27699223616 26080781446 26080781446) (L 6697699689188502 16247771682858 6697699689188502 6697699689188502) (L 115423 34404333610 115423 115423) (lf 217375)) (N (L 14433815 6415121812836382 14433815 14433815) (L 16545335 19899885576 16545335 16545335) (lf 16267923017) (lf 204131)) (N (L 31052354215 15418152481838 31052354215 31052354215) (L 31327621829 38828052 31327621829 31327621829) (lf 15195742769) (lf 26212325400)) (N (L 14911036967 14521858541582 14911036967 14911036967) (L 16796599297172 31193092176 16796599297172 16796599297172) (lf 13237654558650424) (lf 30104666136))) (N (N (L 52252295 30120394836 52252295 52252295) (L 10981929802813464 34418286640 10981929802813464 10981929802813464) (L 6381115388755739682 34405906480 6381115388755739682 6381115388755739682) (lf 199987)) (N (L 12664958429320 8457052359783454 12664958429320 12664958429320) (L 25684438174 8174062599686152 25684438174 25684438174) (lf 32407655081) (lf 203659)) (N (L 14107824679 32243769390 14107824679 14107824679) (L 107205 25544916006 107205 107205) (lf 32408720049) (lf 17339889242147)) (N (L 15179472429 58548272 15179472429 15179472429) (L 108183 11704338502692 108183 108183) (lf 13378667733366844) (lf 44062760))) (N (N (L 26887663753 12527360038936 26887663753 26887663753) (L 8471209515 31193878588 8471209515 8471209515) (L 28627557 16799526607932 28627557 28627557) (lf 211265)) (N (L 78996 12804402738216 78996 78996) (L 34410426544 34395420680 34410426544 34410426544) (lf 65918635) (lf 215423)) (N (L 31319216805 7895068232945722 31319216805 31319216805) (L 8389164252630158 24742228016 8389164252630158 8389164252630158) (lf 125557) (lf 13426116558906)) (N (L 10770410849977362 131295 10770410849977362 10770410849977362) (L 23368217 14315683870756 23368217 23368217) (lf 34560402113) (lf 52465708))) (N (N (L 7400970914441363 6768201681630232 7400970914441363 7400970914441363) (L 16794286637 16247781644368 16794286637 16794286637) (lf 60132005) (lf 211285)) (N (L 85667 13768341875756 85667 85667) (L 54366919 6907838317220878 54366919 54366919) (lf 29679151) (lf 50415168)) (N (L 31455794850 15343537888264 31455794850 31455794850) (L 32405562057 31723673656 32405562057 32405562057) (lf 17350255036628) (lf 28505337940)) (N (L 64320149 15349182918694 64320149 64320149) (L 63051 6486041923969066 63051 63051) (lf 222127) (lf 25012237366)))) (N (N (N (L 18106885 50393152 18106885 18106885) (L 8668436978551958 14524551819312 8668436978551958 8668436978551958) (L 24202299093072 17620147937322 24202299093072 24202299093072) (lf 197927)) (N (L 48050839 12803044300830 48050839 48050839) (L 8470158879 35682312 8470158879 8470158879) (lf 16270021161) (lf 207209)) (N (L 15829951401634 16518473613358 15829951401634 15829951401634) (L 8177645701663940 23665336356 8177645701663940 8177645701663940) (lf 12955629021876304) (lf 15419375140888)) (N (L 14910510631 28357195790 14910510631 14910510631) (L 42519 32811051116 42519 42519) (lf 63091) (lf 22590017566))) (N (N (L 9804452357 32271032416 9804452357 9804452357) (L 48590489 16246163167282 48590489 48590489) (L 117443 17623370747952 117443 117443) (lf 208179)) (N (L 14868143221896 7895064474849310 14868143221896 14868143221896) (L 11263474171670576 8174200038640648 11263474171670576 11263474171670576) (lf 16524007018664) (lf 215971)) (N (L 7661177353 7472855227863094 7661177353 7661177353) (L 106063 23935345706 106063 106063) (lf 34557252273) (lf 31491628)) (N (L 15179471401 55409726 15179471401 15179471401) (L 102039 8315216164049956 102039 102039) (lf 34560404205) (lf 25813876776))) (N (N (L 6316367367 20432574488 6316367367 6316367367) (L 33738815155 31999188028 33738815155 33738815155) (L 30726757 17623922301032 30726757 30726757) (lf 220481)) (N (L 19662099983374 13766475419688 19662099983374 19662099983374) (L 102083 5991532807596046 102083 102083) (lf 16805844525) (lf 42807320)) (N (L 6486041818646664 8458430507424826 6486041818646664 6486041818646664) (L 15187877449 31184703536 15187877449 15187877449) (lf 16271067733) (lf 15419384053818)) (N (L 49114803 15348108648484 49114803 49114803) (L 56994457 34402760740 56994457 56994457) (lf 34560139456) (lf 62971948))) (N (N (L 18977855382532 8879264022688792 18977855382532 18977855382532) (L 8740697655 16248993536104 8740697655 8740697655) (lf 29150759) (lf 210263)) (N (L 10280713976038404 13768878748716 10280713976038404 10280713976038404) (L 54365831 8596688190067726 54365831 54365831) (lf 32409245391) (lf 55617571)) (N (L 8199099941 15347295998984 8199099941 8199099941) (L 108227 54566972 108227 108227) (lf 61043) (lf 17349571573872)) (N (L 32797451412 15971282112550 32797451412 32797451412) (L 128735 8174891796815914 128735 128735) (lf 208137) (lf 30112530486))))) (N (N (N (N (L 9733 26892341306 9733 9733) (L 7664854567 34418281510 7664854567 7664854567) (L 128715 17616926699562 128715 128715) (lf 211225)) (N (L 55915157 8880638412233752 55915157 55915157) (L 8740695583 16386969361516 8740695583 8740695583) (lf 64872167) (lf 211297)) (N (L 13838868007 14592978742318 13838868007 13838868007) (L 14114132551 12663458394126 14114132551 14114132551) (lf 32275025102) (lf 62998128)) (N (L 14645748269 28355622920 14645748269 14645748269) (L 6128983214411523140 131132 6128983214411523140 6128983214411523140) (lf 33215335606) (lf 39869464))) (N (N (L 18619911 32264740936 18619911 18619911) (L 7664849433 14527773057072 7664849433 7664849433) (L 17622443339984 17616928272432 17622443339984 17622443339984) (lf 203051)) (N (L 48049799 13765120646174 48049799 48049799) (L 25954186911 31979527176 25954186911 25954186911) (lf 6489412817325690920) (lf 211313)) (N (L 6587436581 27680349230 6587436581 6587436581) (L 8177645701662856 31718430756 8177645701662856 8177645701662856) (lf 32409246385) (lf 17343520503832)) (N (L 14914706959 28358768660 14914706959 14914706959) (L 111315 5992772710976548 111315 111315) (lf 66451131) (lf 25811255326))) (N (N (L 27017941639 66123896 27017941639 27017941639) (L 48583321 15972897443896 48583321 48583321) (L 118435 34408003640 118435 118435) (lf 210235)) (N (L 15482395 13766462823464 15482395 15482395) (L 34544647865 12112897269768 34544647865 34544647865) (lf 29152811) (lf 211325)) (N (L 23800925861 17341768331318 23800925861 23800925861) (L 11759150178274318 27961892906 11759150178274318 11759150178274318) (lf 9023792384942256) (lf 28505319470)) (N (L 50422440 58564688 50422440 50422440) (L 23374409 7330466055086116 23374409 23374409) (lf 34426185964) (lf 32256352296))) (N (N (L 54075014 13764315339800 54075014 54075014) (L 17205419664554 16383605267518 17205419664554 17205419664554) (lf 61196997) (lf 206149)) (N (L 15281266961550 8881877510307880 15281266961550 15281266961550) (L 5840189336398889988 23659569166 5840189336398889988 5840189336398889988) (lf 34020383461) (lf 99884)) (N (L 7931189803 7895894745720904 7931189803 7931189803) (L 59089615 24742752306 59089615 59089615) (lf 13097123769010260) (lf 26222850112)) (N (L 48588437 15972892200996 48588437 48588437) (L 47699 11704606938150 47699 47699) (lf 197891) (lf 50364462)))) (N (N (N (L 83591 48820282 83591 83591) (L 5588619561984085014 15349989276714 5588619561984085014 5588619561984085014) (L 25475669 16240641865770 25475669 25475669) (lf 210207)) (N (L 8139287 8882974874460184 8139287 8139287) (L 17071647 16799551514734 17071647 17071647) (lf 60657319) (lf 220075)) (N (L 5299825683971458054 13768878748718 5299825683971458054 5299825683971458054) (L 14112033289 16374323247118 14112033289 14112033289) (lf 15195757137) (lf 66143868)) (N (L 6589011471 16795907975176 6589011471 6589011471) (L 32939281045 67206206 32939281045 32939281045) (lf 13237654830231608) (lf 26883428376))) (N (N (L 52236935 32266313806 52236935 52236935) (L 16257413673 16383601597488 16257413673 16257413673) (L 17622443339984 16241447172144 17622443339984 17622443339984) (lf 216367)) (N (L 9857679021583380 7049402587835422 9857679021583380 9857679021583380) (L 13219823971486 6203737748031496 13219823971486 13219823971486) (lf 32407670441) (lf 200053)) (N (L 6587436553 28485658670 6587436553 6587436553) (L 104133 22860551206 104133 104133) (lf 34557255345) (lf 17343522076702)) (N (L 90673 55399466 90673 90673) (L 111255 8314941286140964 111255 111255) (lf 129661) (lf 32253730846))) (N (N (L 26883461766 6766964731039768 26883461766 26883461766) (L 8471737907 28371355708 8471737907 8471737907) (L 124611 15969252575292 124611 124611) (lf 203069)) (N (L 49102491 12529524829224 49102491 49102491) (L 17618139967664 13487288907784 17618139967664 17618139967664) (lf 62248651) (lf 210303)) (N (L 23800925833 8879680902955066 23800925833 23800925833) (L 8389164252632262 32793749546 8389164252632262 8389164252632262) (lf 64349875) (lf 14594749278262)) (N (L 32262677160 62498414 32262677160 32262677160) (L 31769177 12666411184164 31769177 31769177) (lf 51302161470) (lf 47737900))) (N (N (L 39660179 7049401782529048 39660179 39660179) (L 8740173357 16246167885892 8740173357 8740173357) (lf 62245541) (lf 215375)) (N (L 22051 24441805868 22051 22051) (L 60140229 8174063404992526 60140229 60140229) (lf 17349582640356) (lf 48788515)) (N (L 48846498 17344184250440 48846498 48846498) (L 59089609 67200050 59089609 59089609) (lf 34021427925) (lf 17344202864712)) (N (L 64317077 34418280484 64317077 64317077) (L 42571 8316178505166886 42571 42571) (lf 206083) (lf 62971950)))) (N (N (N (L 5509637 28504533056 5509637 5509637) (L 8668436978558118 16385210637354 8668436978558118 8668436978558118) (L 114383 8316591358901290 114383 114383) (lf 218399)) (N (L 40185491 6555859302240286 40185491 40185491) (L 8471207455 22047377416 8471207455 8471207455) (lf 16270021221) (lf 209251)) (N (L 31048683143 16517668303918 31048683143 31048683143) (L 29178038921 31714236436 29178038921 29178038921) (lf 15195230801) (lf 26212326424)) (N (L 14911036943 15346492262414 14911036943 14911036943) (L 16796195850388 31736256616 16796195850388 16796195850388) (lf 128635) (lf 32252157976))) (N (N (L 6977933276680327 32267886676 6977933276680327 6977933276680327) (L 10985779033828392 28366633010 10985779033828392 10985779033828392) (L 118501 8316592164207664 118501 118501) (lf 202035)) (N (L 14863981684872 7050089782607902 14863981684872 14863981684872) (L 98881 8314800089090056 98881 98881) (lf 16524007557320) (lf 211321)) (N (L 14103629321 33855434798 14103629321 14103629321) (L 121553 31718955046 121553 121553) (lf 34557254353) (lf 17339899508776)) (N (L 8737021481 58552376 8737021481 8737021481) (L 126687 6696735035905060 126687 126687) (lf 13378667731269692) (lf 44063784))) (N (N (L 11279883 12802238994456 11279883 11279883) (L 5660817894048293914 31197024316 5660817894048293914 5660817894048293914) (L 30724709 34422185020 30724709 30724709) (lf 213313)) (N (L 81439 8879266170172456 81439 81439) (L 35395 8319473013542920 35395 35395) (lf 61707947) (lf 217471)) (N (L 24874666633 8458018190561338 24874666633 24874666633) (L 8389164117101710 46168112 8389164117101710 8389164117101710) (lf 16808995443) (lf 13770116599866)) (N (L 10774259678340642 15346766466084 10774259678340642 10774259678340642) (L 31765017 15964957603876 31765017 31765017) (lf 34560393921) (lf 54041644))) (N (N (L 76309 7049676660438040 76309 76309) (L 21723960603692 16383609986128 21723960603692 21723960603692) (lf 29151847) (lf 212309)) (N (L 87715 14180660309036 87715 87715) (L 60658375 7330050785432590 60658375 60658375) (lf 29152815) (lf 51216448)) (N (L 6588487205 55382024 6588487205 6588487205) (L 43603 67203128 43603 43603) (lf 126583) (lf 17345813477460)) (N (L 64309909 28363487270 64309909 64309909) (L 38427 12117460672554 38427 38427) (lf 198921) (lf 25817546806)))) (N (N (N (L 69127 33873262656 69127 69127) (L 94777 28366108720 94777 94777) (L 24202299093072 8389846321647658 24202299093072 24202299093072) (lf 200999)) (N (L 41758355 21237880862 41758355 41758355) (L 16543279 25537051656 16543279 16543279) (lf 15194165801) (lf 209257)) (N (L 15828072088710 14595394670638 15828072088710 15828072088710) (L 7614145052117128 43022372 7614145052117128 7614145052117128) (lf 12955629021876272) (lf 16518886776856)) (N (L 8468059663 15972886433806 8468059663 8468059663) (L 60999 67229804 60999 60999) (lf 63083) (lf 41441310))) (N (N (L 9808654857 58781792 9808654857 9808654857) (L 25952611993 28368205880 25952611993 25952611993) (L 117411 17623907620912 117411 117411) (lf 210231)) (N (L 14868143220872 8458014432464926 14868143220872 14868143220872) (L 21998972991544 8314937528044552 21998972991544 21998972991544) (lf 120427) (lf 219513)) (N (L 14107824677 7895067696074806 14107824677 14107824677) (L 14919441935 24740655146 14919441935 14919441935) (lf 34557239985) (lf 51179564)) (N (L 15183667757 58555454 15183667757 15183667757) (L 126615 17615046071332 126615 126615) (lf 17626208790764) (lf 26887622696))) (N (N (L 10615537167 17337741760536 10615537167 10615537167) (L 25684694683 32002333756 25684694683 25684694683) (L 28625477 17624997095532 28625477 28625477) (lf 222127)) (N (L 25677346447 8880228242853928 25677346447 25677346447) (L 104131 6202639041701902 104131 104131) (lf 16806894125) (lf 51195928)) (N (L 8174891678910600 8459667458015290 8174891678910600 8174891678910600) (L 15192072783 31721576496 15192072783 15192072783) (lf 16807938645) (lf 16518895689786)) (N (L 48064147 15349182394404 48064147 48064147) (L 59093705 8316590553594916 59093705 59093705) (lf 34560131264) (lf 61484))) (N (N (L 18977856170500 13214572118040 18977856170500 18977856170500) (L 8740697647 16386429344872 8740697647 8740697647) (lf 62771943) (lf 214359)) (N (L 60117669 24995984428 60117669 60117669) (L 60657287 12113702576142 60657287 60657287) (lf 32409243343) (lf 55658068)) (N (L 14641550885 14523467587592 14641550885 14641550885) (L 124627 60870716 124627 124627) (lf 61031) (lf 33874049144)) (N (L 32795871380 15972892725286 32795871380 32795871380) (L 114331 8315629286219818 114331 114331) (lf 206095) (lf 32260022326))))) (N (N (N (N (L 9735 28502960186 9735 9735) (L 8470687271 15348110221354 8470687271 8470687271) (L 104091 13079533877290 104091 104091) (lf 214297)) (N (L 55915157 7895888303269912 55915157 55915157) (L 17071671 16799283079276 17071671 17071671) (lf 62770887) (lf 213345)) (N (L 5298136284355380230 24459111470 5298136284355380230 5298136284355380230) (L 14112034313 13488094214158 14112034313 14112034313) (lf 32139496654) (lf 63014512)) (N (L 14645746213 29966235656 14645746213 14645746213) (L 6128138514200037396 26356516926 6128138514200037396 6128138514200037396) (lf 16271069753) (lf 24467500056))) (N (N (L 37556871 52490312 37556871 37556871) (L 16255315497 15972895346736 16255315497 16255315497) (L 30257295568 13080339183664 30257295568 30257295568) (lf 207147)) (N (L 6414433838244998 14177439079454 6414433838244998 6414433838244998) (L 25954184863 67178504 25954184863 25954184863) (lf 6489413298765205544) (lf 216433)) (N (L 7661178405 17344989535278 7661178405 7661178405) (L 106187 31986867236 106187 106187) (lf 34557255401) (lf 11566791020574)) (N (L 5444222897855681550 16246155302932 5444222897855681550 5444222897855681550) (L 114393 6203878945082404 114393 114393) (lf 65922747) (lf 26885001246))) (N (N (L 27022135943 10878089968664 27022135943 27022135943) (L 25952604825 16246164740152 25952604825 25952604825) (L 124651 17623909718072 124651 124651) (lf 212283)) (N (L 81563 17339889245224 81563 81563) (L 34544647857 8174887233413128 34544647857 34544647857) (lf 6525512327493358634) (lf 212349)) (N (L 22726658697 7472306008916026 22726658697 22726658697) (L 11759150042745870 31183130666 11759150042745870 11759150042745870) (lf 30729779) (lf 30115938350)) (N (L 32262677160 60925544 32262677160 32262677160) (L 31765077 8174890991509540 31765077 31765077) (lf 51303214190) (lf 44101672))) (N (N (L 54082703 14588952206360 54082703 54082703) (L 17205419664538 16385215880254 17205419664538 17205419664538) (lf 61196965) (lf 209221)) (N (L 7824008685366414 16515254509608 7824008685366414 7824008685366414) (L 11406619796866052 31175790606 11406619796866052 11406619796866052) (lf 63298277) (lf 83502)) (N (L 14373115403 8458844703336520 14373115403 14373115403) (L 63283919 46692402 63283919 63283919) (lf 34021435093) (lf 17343530989632)) (N (L 64320179 16246159497252 64320179 64320179) (L 47691 12116923801638 47691 47691) (lf 203659) (lf 52465710)))) (N (N (N (L 99975 33871689786 99975 99975) (L 25684176551 15352405205034 25684176551 25684176551) (L 32817757 16378081343530 32817757 32817757) (lf 213279)) (N (L 14430743 17337741799448 14430743 14430743) (L 8471211567 34422185043 8471211567 8471211567) (lf 8671741968485542) (lf 221537)) (N (L 5299825684776764422 14181197181998 5299825684776764422 5299825684776764422) (L 14114132489 16786641680398 14114132489 14114132489) (lf 15195757105) (lf 66160252)) (N (L 14911036971 34418266120 14911036971 14911036971) (L 16796599297220 27968708676 16796599297220 16796599297220) (lf 6777679273082794040) (lf 27688737816))) (N (N (L 43851399 54063182 43851399 43851399) (L 16257413657 16795918460976 16257413657 16257413657) (L 52837 16378886649904 52837 52837) (lf 198961)) (N (L 5047131659050690568 6768202486936606 5047131659050690568 5047131659050690568) (L 25819968670 11288263542792 25819968670 25819968670) (lf 31333388969) (lf 205173)) (N (L 14105727527 17345794844718 14105727527 14105727527) (L 121547 23665860646 121547 121547) (lf 32409232049) (lf 13216730873896)) (N (L 6589012521 58545194 6589012521 6589012521) (L 108231 6204153822991396 108231 108231) (lf 16807942717) (lf 41480222))) (N (N (L 26887656070 11565304664088 26887656070 26887656070) (L 8471737899 28374507580 8471737899 8471737899) (L 124579 16386402865212 124579 124579) (lf 208189)) (N (L 49100435 8878991292263464 49100435 49100435) (L 34410429624 14311925774344 34410429624 34410429624) (lf 62248619) (lf 211867)) (N (L 24876765861 7261749530628154 24876765861 24876765861) (L 7825252091006094 67195946 7825252091006094 7825252091006094) (lf 65922739) (lf 15419383005238)) (N (L 32262677160 62504558 32262677160 32262677160) (L 25473561 8316178236731428 25473561 25473561) (lf 26267245665342) (lf 48788524))) (N (N (L 47000211 12527377345560 47000211 47000211) (L 16794286651 16795923703876 16794286651 16794286651) (lf 64342725) (lf 216399)) (N (L 26147 24979725356 26147 26147) (L 15696547384002 8385169639098382 15696547384002 15696547384002) (lf 122479) (lf 48842298)) (N (L 31455794850 8458845508642894 31455794850 31455794850) (L 63283913 48265272 63283913 63283913) (lf 66448101) (lf 15421668114516)) (N (L 48581269 14523475451942 48581269 48581269) (L 63059 17617730960422 63059 63059) (lf 207763) (lf 61486)))) (N (N (N (L 18092549 30115151936 18092549 18092549) (L 8668436978558102 34418283562 8668436978558102 8668436978558102) (L 114335 17617732009002 114335 114335) (lf 220447)) (N (L 41759383 21218482206 41759383 41759383) (L 16545327 22852686856 16545327 16545327) (lf 16267921993) (lf 199017)) (N (L 31052353159 13769684058158 31052353159 31052353159) (L 31325522569 17623900280852 31325522569 31325522569) (lf 15195218481) (lf 13425302336536)) (N (L 8468059687 15347297571854 8468059687 8468059687) (L 61017 32004693096 61017 61017) (lf 64123) (lf 39907352))) (N (N (L 70153 55636052 70153 70153) (L 50688695 14526162962482 50688695 50688695) (L 120549 17618538891312 120549 120549) (lf 205107)) (N (L 14868143221908 8457464676646942 14868143221908 14868143221908) (L 8740698681 6203875186985992 8740698681 8740698681) (lf 16524007557288) (lf 213369)) (N (L 6587435529 6768205708162102 6587435529 6587435529) (L 121541 31987391526 121541 121541) (lf 34557254321) (lf 17339889255976)) (N (L 15183667759 108092 15183667759 15183667759) (L 114327 7330053738222628 114327 114327) (lf 34560407285) (lf 24471694376))) (N (N (L 73231 13764315338776 73231 73231) (L 5660817894048289818 31730751548 5660817894048289818 5660817894048289818) (L 27576901 17623912863812 27576901 27576901) (lf 215361)) (N (L 19662099985430 7050091124785192 19662099985430 19662099985430) (L 36419 17623897135112 36419 36419) (lf 8812479994762410) (lf 219519)) (N (L 31321313957 13768891338810 31321313957 31321313957) (L 107089 26352846896 107089 107089) (lf 16271074901) (lf 14594750326842)) (N (L 10774259140674578 15347303339044 10774259140674578 10774259140674578) (L 59093717 16239836559396 59093717 59093717) (lf 34557248193) (lf 55617580))) (N (N (L 18969802318852 7471889128649752 18969802318852 18969802318852) (L 21732013667372 34415157328 21732013667372 21732013667372) (lf 27577927) (lf 218453)) (N (L 91811 24459111468 91811 91811) (L 52792967 8174475721856014 52792967 52792967) (lf 29150767) (lf 52528712)) (N (L 8200149547 15346490689544 8200149547 8200149547) (L 42515 49839164 42515 42515) (lf 62071) (lf 17347424090208)) (N (L 24742807700 15349988228134 24742807700 24742807700) (L 63003 6697148158074922 63003 63003) (lf 200969) (lf 26891292726)))) (N (N (N (L 3936775 27701320776 3936775 3936775) (L 8739122729 29976721456 8739122729 8739122729) (L 47270115416 17623369175082 47270115416 47270115416) (lf 202023)) (N (L 48049811 12528165346334 48049811 48049811) (L 16543263 27952979976 16543263 16543263) (lf 16267907625) (lf 212331)) (N (L 8104935117636742 16519547359278 8104935117636742 8104935117636742) (L 8177095005538440 25544391716 8177095005538440 8177095005538440) (lf 12955629020815408) (lf 26212364312)) (N (L 14914706987 16246153730062 14914706987 14914706987) (L 36375 32811575406 36375 36375) (lf 63035) (lf 41442334))) (N (N (L 9293627404848132 33881651296 9293627404848132 9293627404848132) (L 24878338713 29978818616 24878338713 24878338713) (L 120551 17624981366832 120551 120551) (lf 214327)) (N (L 79387 13765133242398 79387 79387) (L 21998972991536 6907837511914504 21998972991536 21998972991536) (lf 29153899) (lf 221561)) (N (L 14103628297 13768354467894 14103628297 14103628297) (L 11759150178276422 44595242 11759150178276422 11759150178276422) (lf 9023792654438608) (lf 26221245486)) (N (L 15183667753 51422788 15183667753 15183667753) (L 8670640303869078 6486041118662692 8670640303869078 8670640303869078) (lf 34426189044) (lf 27692932136))) (N (N (L 9505146761122822 12527360039960 9505146761122822 9505146761122822) (L 33738815147 32804497468 33738815147 33738815147) (L 30722629 17624997619822 30722629 30722629) (lf 198981)) (N (L 15277104901262 8458840408369192 15277104901262 15277104901262) (L 100933 10189557213198 100933 100933) (lf 12814822679300140) (lf 51199006)) (N (L 8175441434724488 17342305202234 8175441434724488 8175441434724488) (L 15192072777 31990012976 15192072777 15192072777) (lf 13097123769017444) (lf 17343529416762)) (N (L 63794867 28362962980 63794867 63794867) (L 59093657 8389845516341284 59093657 59093657) (lf 17694791418048) (lf 66123820))) (N (N (L 40184467 7472851201331224 40184467 40184467) (L 8740697631 16798746208360 8740697631 8740697631) (lf 64869095) (lf 218455)) (N (L 30645766818 17349552955436 30645766818 30645766818) (L 102985 6908250634084366 102985 102985) (lf 16524813913294) (lf 55617603)) (N (L 14645746219 14523736024072 14645746219 14645746219) (L 108179 61921340 108179 108179) (lf 60983) (lf 21246262296)) (N (L 32797444244 16246160021542 32797444244 32797444244) (L 108235 17615852953642 108235 108235) (lf 198933) (lf 47771702))))) (N (N (N (N (L 4650039322884967428 30113579066 4650039322884967428 4650039322884967428) (L 5588619561984091158 15349183967274 5588619561984091158 5588619561984091158) (L 128667 14316489177130 128667 128667) (lf 218393)) (N (L 109205 8881050729097240 109205 109205) (L 8740691487 34421712492 8740691487 8740691487) (lf 62770855) (lf 215393)) (N (L 5299825684777029154 17341768297518 5299825684777029154 5299825684777029154) (L 14114132549 14312731080718 14114132549 14114132549) (lf 123505) (lf 83576)) (N (L 10562739784406052 15972884860936 10562739784406052 10562739784406052) (L 6128983214411523092 31188373566 6128983214411523092 6128983214411523092) (lf 13237654830239832) (lf 25004373016))) (N (N (L 39654023 33875359816 39654023 39654023) (L 16255315481 16246162642992 16255315481 16255315481) (L 34418834648 14317294483504 34418834648 34418834648) (lf 211245)) (N (L 78361 6556821374921758 78361 78361) (L 25684700831 5851894024521736 25684700831 25684700831) (lf 6489413298764681256) (lf 218023)) (N (L 5513169417 15421642156078 5513169417 5513169417) (L 120523 32792176676 120523 120523) (lf 32409244337) (lf 26213898270)) (N (L 5444222897855679502 55396388 5444222897855679502 5444222897855679502) (L 111303 11429460593700 111303 111303) (lf 65918651) (lf 28495620126))) (N (N (L 27022144137 7047752515075096 27022144137 27022144137) (L 13219017609368 16383603694648 13219017609368 13219017609368) (L 120515 16243326221372 120515 120515) (lf 198973)) (N (L 79507 6556822717099048 79507 79507) (L 34544644785 12662653087752 34544644785 34544644785) (lf 62773995) (lf 213919)) (N (L 31317118629 8457468434743354 31317118629 31317118629) (L 32132931215 31720003626 32132931215 32132931215) (lf 32302643) (lf 32263430190)) (N (L 63005352 61974124 63005352 63005352) (L 23374361 8315628480913444 23374361 23374361) (lf 51303214142) (lf 33866971176))) (N (N (L 13380115 17337741761560 13380115 13380115) (L 17205419660442 34415148094 17205419660442 17205419660442) (lf 64346853) (lf 214345)) (N (L 18979 8882977021943848 18979 18979) (L 55939781 31981100046 55939781 55939781) (lf 66446061) (lf 99886)) (N (L 5372023466279846922 16519549476936 5372023466279846922 5372023466279846922) (L 30253883081 25548061746 30253883081 30253883081) (lf 66448115) (lf 14595423774792)) (N (L 47008405 16247770109988 47008405 47008405) (L 63069 8174891259944998 63069 63069) (lf 204035) (lf 55617582)))) (N (N (N (L 99987 26893914176 99987 99987) (L 33201942195 15972893773866 33201942195 33201942195) (L 32815701 16790399776810 32815701 32815701) (lf 215327)) (N (L 8138259 11566090571806 8138259 8138259) (L 8471211551 34422242926 8471211551 8471211551) (lf 119401) (lf 197987)) (N (L 24606232199 14593515615278 24606232199 24606232199) (L 5912387943877872648 22855832596 5912387943877872648 5912387943877872648) (lf 15195755089) (lf 13421544225816)) (N (L 6589009423 58530830 6589009423 6589009423) (L 14872050501780 67209284 14872050501780 14872050501780) (lf 13237654827085880) (lf 28494047256))) (N (N (L 43855495 33876932686 43855495 43855495) (L 16255308313 34415140912 16255308313 16255308313) (L 58983 16791205083184 58983 58983) (lf 197939)) (N (L 9857679021583368 7049677465744414 9857679021583368 9857679021583368) (L 25819966622 6907425195051016 25819966622 25819966622) (lf 31332864681) (lf 207221)) (N (L 7661178377 16522768597038 7661178377 7661178377) (L 62235333 43546662 62235333 62235333) (lf 34557254377) (lf 22591369256)) (N (L 8737021485 55402544 8737021485 8737021485) (L 126675 6485628801799204 126675 126675) (lf 13378667733375068) (lf 33864349726))) (N (N (L 13766483841670 8878027072098328 13766483841670 13766483841670) (L 8202774059 29985120316 8202774059 8202774059) (L 8530729332999330 34421659708 8530729332999330 8530729332999330) (lf 209815)) (N (L 79509 7049678807921704 79509 79509) (L 34410429616 15961199507464 34410429616 34410429616) (lf 62772907) (lf 213375)) (N (L 23800924809 7472855764734010 23800924809 23800924809) (L 8389164252632206 23936918576 8389164252632206 8389164252632206) (lf 8813030826419378) (lf 17343528368182)) (N (L 91699 131283 91699 91699) (L 31765065 13078728570916 31765065 31765065) (lf 34560402145) (lf 50364460))) (N (N (L 47003283 8878989144779800 47003283 47003283) (L 16793237037 16246171031632 16793237037 16793237037) (lf 64342693) (lf 201041)) (N (L 84643 12806265531436 84643 84643) (L 20746823 11701385712654 20746823 20746823) (lf 29679183) (lf 51213370)) (N (L 61429410 17349552959600 61429410 61429410) (L 63292113 25549634616 63292113 63292113) (lf 66448085) (lf 16521179750484)) (N (L 64320165 15348109172774 64320165 64320165) (L 42523 17620146888742 42523 42523) (lf 209815) (lf 66123822)))) (N (N (N (L 18098693 32262643776 18098693 18098693) (L 8668024526163094 14523746509872 8668024526163094 8668024526163094) (L 115297 17618537318442 115297 115297) (lf 208165)) (N (L 40185479 12528165345310 40185479 40185479) (L 16545311 23657996296 16545311 16545311) (lf 16270021193) (lf 201065)) (N (L 12529537205382 14182002491438 12529537205382 12529537205382) (L 31329723081 22860026916 31329723081 31329723081) (lf 15194169905) (lf 14594741413912)) (N (L 6319525391 15349176627214 6319525391 6319525391) (L 45591 67227752 45591 45591) (lf 32831035) (lf 33862776856))) (N (N (L 9804452359 33878505556 9804452359 9804452359) (L 48590505 15971285258290 48590505 48590505) (L 124645 17620149510192 124645 124645) (lf 207155)) (N (L 7612489329617032 7472852006637598 7612489329617032 7612489329617032) (L 8740172337 11425702497288 8740172337 8740172337) (lf 16524007542952) (lf 214393)) (N (L 14105727525 13218598649910 14105727525 14105727525) (L 31730013380 23666909226 31730013380 31730013380) (lf 32408707761) (lf 31479843)) (N (L 8737020457 114236 8737020457 8737020457) (L 126663 8174478674646052 126663 126663) (lf 34560407277) (lf 25008567336))) (N (N (L 6316367371 15413589071896 6316367371 6316367371) (L 25684698795 31733897276 25684698795 25684698795) (L 27576869 17624184446032 27576869 27576869) (lf 219457)) (N (L 19662099985422 13216719601704 19662099985422 19662099985422) (L 101059 17624970881032 101059 101059) (lf 121453) (lf 221567)) (N (L 31317117577 7895480549809210 31317117577 31317117577) (L 13040393801 27963465776 13040393801 13040393801) (lf 16808995413) (lf 15418152481827)) (N (L 10774259677545490 14523474927652 10774259677545490 10774259677545490) (L 56994505 16789594470436 56994505 56994505) (lf 34560139488) (lf 58769452))) (N (N (L 9716662359303172 7894101596861464 9716662359303172 9716662359303172) (L 97855 16248990390376 97855 97855) (lf 27577895) (lf 221525)) (N (L 84517 17341768297516 84517 84517) (L 60661447 8385581955961870 60661447 60661447) (lf 29138479) (lf 54101582)) (N (L 14642600491 14522125405192 14642600491 14642600491) (L 109267 51415100 109267 109267) (lf 31780407) (lf 32263434352)) (N (L 32797451428 14526159816742 32797451428 32797451428) (L 12182188888462362 7330466860392490 12182188888462362 12182188888462362) (lf 206089) (lf 28501911606)))) (N (N (N (L 10228231 28506630216 10228231 10228231) (L 8739122713 14525357128752 8739122713 8739122713) (L 47270113360 17623906048042 47270113360 47270113360) (lf 204071)) (N (L 41758343 12803044301854 41758343 41758343) (L 16539167 31174217736 16539167 16539167) (lf 6489413298765219912) (lf 209261)) (N (L 15829951136902 26875039790 15829951136902 15829951136902) (L 8177644761352328 27960320036 8177644761352328 8177644761352328) (lf 32409246441) (lf 17337741755928)) (N (L 14910510607 16385203297294 14910510607 14910510607) (L 60951 67230830 60951 60951) (lf 66451187) (lf 24469072926))) (N (N (L 4758337233296296964 62976112 4758337233296296964 4758337233296296964) (L 50688681 14526164535352 50688681 50688681) (L 124647 16242520913976 124647 124647) (lf 219447)) (N (L 8140307 12529507523624 8140307 8140307) (L 21998972989488 8174474916549640 21998972989488 21998972989488) (lf 28628555) (lf 199555)) (N (L 14105727497 8880230121902134 14105727497 14105727497) (L 11757088458443790 25545964586 11757088458443790 11757088458443790) (lf 8495820645179568) (lf 26222821422)) (N (L 10703752285149224 55412804 10703752285149224 10703752285149224) (L 111193 12116655366180 111193 111193) (lf 34426189036) (lf 28498241576))) (N (N (L 27824823943 12802238995480 27824823943 27824823943) (L 25145726619 67216956 25145726619 25145726619) (lf 26511909) (lf 200005)) (N (L 15281266963606 14591109146664 15281266963606 15281266963606) (L 13578308101 22317386766 13578308101 13578308101) (lf 63298283) (lf 44123688)) (N (L 8175442375036040 8458431312731200 8175442375036040 8175442375036040) (L 23104797842504 32795322416 23104797842504 23104797842504) (lf 13096848487663700) (lf 14594751899712)) (N (L 8527424342803602 29973575716 8527424342803602 8527424342803602) (L 56988313 17623904475172 56988313 56988313) (lf 34556985536) (lf 47737902))) (N (N (L 76435 13764327936024 76435 76435) (L 17071675 34420670056 17071675 17071675) (lf 61198023) (lf 210267)) (N (L 85543 12806265531438 85543 85543) (L 14112034373 8385994272825358 14112034373 14112034373) (lf 32275027174) (lf 55674452)) (N (L 8200149541 14524541333512 8200149541 8200149541) (L 109141 62446652 109141 109141) (lf 64874167) (lf 22588444696)) (N (L 93751 16385209588774 93751 93751) (L 128723 12667216490538 128723 128723) (lf 205077) (lf 33870641206))))))
set_option maxRecDepth 524288 in
private def p19972 : Prog := (q (q (q (q (packedGroup 6 0x4587a66d69b352f5c00e3408bd5697cade697593707999356dfc1160555b7b14e98bd6ddc6e6039870d33acd1633a4cd33668cd16dcc37a3ec5b6b2ba9b69318c1e631848472e788456dbc5366d55b6b2789a7728e8b966868d45664c72e1ca8415353c6ee69d4d4b1bb99911c6cd4e35245d317487196d9cada2e05b630d9851215f5b5f328857d6d6cd9a3288d66301857e2c7827e0575b5708084156d4cda6315cd4e3155b4f2738b81362cb2e2ba9b45109c42636259a313e811615d99a26745b4b6758ca56d1c52e6364c0f1e98c0d6bddaf62c55b4303f8021072c82a05081960725b3f19288116cecb466915ab72068b2a6ad5b373058d9606a9b331fa8b8d339c81e3394c0f0558c0e2c544273638d69108c4221dd8425339cb2a2ba86e61e28aae33958db63681a96cbc10604c9b2b1ec81696c9c6e62ab870d1c8cade1c85b2317c809967dc82a67d5b1f13685756c6c7ba6955b170398cb5695c13211c9a556c4c10e0685b0f06a99a215f5b0b66785796c1caea2ce8b8d6c0caea2c55aff0ec84720fc4ce71c38ce633a8d8e3458d6a3678d926becb0e2e28a122d75af72538d696bccaea6725aef1e599bf20699bd650c6ee6505aeb3638c8931dcd9a31d5a3f062882a04a87ba6309912213858668f81a16b7c1566b78c056b9c1926a183e20685ae36868d6569bc5de33ccd9a33c8741679c5066799a6d6b7cd9a3058d9662f9adb1fa99f96b5c6ee04187b21c85acf35c9acd211c8221b887b62115ad306485556b3cd0e20e59e730584da6794cb706481a132cccb632c5acb0629a016b1cda6336cd4e3365ac312081616afc4821685abb2bb8b3a1489ab72e39ab368788396abcba62135aab1e79aa724b8b1d6a8c53e6905a9f15085916a6c18a68d48331e486ba20c5a971bd8811697c6ee6975a570408169635c82a15198d5344cca232b8d9a3458c163449a5606a5a9367c811634681aa30accb630a4c7b35c8c796a3cd0e302cd7230259a766981a96a2cd8e3628b656a1cb462de5a833288cae3668d163058d1206a9a231f4883967ac50a67a9a0d667d99e3654c273099a2215e5a7f0cf985969ec6ee1c85a77173871969cd6ba59b83325965a6f04899d169ac8c22755a671bb8719698cd163445a5f0418721696c1166745a571cb8839694c36a15f5a4f0ec84c1692cb2e1368b61691c3b21325a432788b9168fc17201299dd68ec0e668b5a3720a854a05081bd68cc83a3418d9a3058d966705a2f06281a168ac1926805a0b3019a0a0555a2763185763449a233458cad687cd06686cd9a3655a172d19a132738b7d683cafa1428b8d682c0e60685a0734198c5680c10206859ff04181a167ecafa14e8b8d67dc54e05098d567cc79a20e59ef2e399eb36599e73668ca215d59e33428839677c0fa00859db208884d675cd8e36259d313e818606a59cf63d98c563ec6e61e0870e63e98c5672cb2a6658b8e36299c73638d9d670d8f206a59bf2d8883a63dd8f636259bb04c816966dc3b210a59b33458c2566bcb1666acd123458d75669c576668cc16667cd9a328599b14184425b759972ca8b6164cc82264c5993173871d663c45a1e9815d30cc07a30c8d7e2f9491724589121de598b26789fd661c89221e805208d4c0f35d8d163035983230896965fc90e27f42db26682d965ec8f627f4397295858a0e54cc73408cc565dc65a2045973179864165bc656204596b23b8945659c5a61c085c5658c98e275419b0668021657c88a27f4bc72f1800d358c8d62754c672688811317cd563608d2d172c5a622e87021724c1335f8c5d2f8cbe23044bdb2b080f22f68d5d311cc663588c45656ccc2356cd423564d3f01682352f7cbde34f4c3b35f8c312f2cbca30e4d272188bde34959572648996204595326389fd316cc3235f8c59653c89e008822a22780222c0814610c594b0a18c6b07781fa21a82dd318c99a0b74bd32f48c69300c5ae23885d92f6cbda300464730d8d82318400b0768262101864600283a9651c75610c59431eb872164fc1de23881f964ec9a60b8593726782dd64cc7aa212592f07580420cb821164acd9a305509311584421169091434c44a11790d1472c03e23b821146ed1ce4728aae46e592711f85a1648c90e2638a09647caea2c7897315f8d6e35c8ca925bc972219896d646ca760e555630968246558591720886c61928699644c18a06e590f26882dd642cb4e2d2889d191c8ee085463b191874e18e59071ef816d640c18e00858ff1ef817163ecd0a253cd8e339494b253885a25258f73638d0963cc73e2e358ef20985e219286c21a658eb20886ce17886a1639c8221b58845638cb462e04a07192866d280ca0621e8a01637c1862ce81ae636cb8e337cc263458da905dc2d60b7819226889a6204416305d875605844c732f8d8233744c3131880e13049d327089d222758d706581bd634c7a61138b15633c50662f58cb121816d631c7822058839630c18a06f58bf04881a9) (packedGroup 6 0x74ccb3a7395d2f201866d74ac1960705d0f2ba9d0d749cba26845d232be9ab5678c8166784c2f30b85c1747c546070413704d98c166bd9ae20e5bf704f9bf5746c78a1e790f9722dc8a2c75af72ab9af607c5b6b2bb9cf560ac2c660a58170b983020bf981533bc2f20bd98552c6cb1a33b853e14a914d33bd13a14b91fd2c6c536148853a44f48ff24b9b691c3c79623f45ff1b985fe3388cee2538cf22f88d6a056860a2c646032be90d917fc6e61c386020568c062f88cf235e85fd180c6021858cf23598b19442c7ce20e48ff1e287a644248fb23f88fa1de5d172058705744c2f20bf97f972ddcb60565ce77398835743c8167165bc72ba9cf5665dbc66654ad72ca8ad62e35d0b66a8835741c4ca64384c1740cb462df9cff31884d11b4c6d22145cfb1f487ce6365cf71e28aae2079c5973cc6de2145cef6349c276b899c52f7c5060489a8215d49bb2f789b9211c8461b789ce7099a1173ac9ce2815ccf14e9ccd739cd963415ce3273866d737caae2c55cdb14f89e272a9bb9735c9e22e55cd32668d61733c53e4755ccb2ce852a2e35cc701a81fe0af5cc36b68d0572fc0520245cbb16d881172dc06a18e5cb32378ae117fc5fe2c651cb47299aa6315caf205883572accde2e55ca714a9a41728c81213389a726982dd66dc7561d4854266d5afb2ab9af9727c1966ce5c9b4299c97061852e2ce9a31724c1926ce495f256895e2275c8f06485426ce5c7710883ee65284c16becb2a2ba9af9715c1867154c2f3328c2d63ec0aa06e4ccf04898f9187ccfa33387422c7861e044843671d5c8b2f38d75721c7423685c83698883971fc4860585c7b33e8b1571dc06a05c5c7317886952ddc9d22d08b7571bc08204b81651ddc77605a59e3678870571acb0a5b85c676e781a1718c93a6e44a071b28a056e5cafa6e55c5f64081a162fc51e06198bd716daf61c15c5714b9bb9714c11a2be8bce36a8b89713c67a6b18b89712c0be6445c471b887b62125c4311b96e570fc2222c0891970ec06a18f58fb06198f970acb2a2ba9c2970dcda2046874170ccb422045b772a89b7570bcb2a2e25c2b2778b896f5c9ce6849bd6709c806708c5da19b4aff3349a1a7084a9f2bf83ba2a75c2319e9b7b1f88b896b6d92a6869ada6de5c1f1ea8721706c7aa21559fb2ba8b8904ed9fa6b898d1038c13a0385c172ba8b8d6e3c44e6e35c131eb8721703c11a113815d702caea6ad5c0723389d535cc14635c5c0366c81b1678c94e6785bff1a19ac62e45bfb0438ae16fdc1360085bf32ba9b972ca8b8d6dcc79a20f5b6f1d59911038c3b60385abb192869563ecb3a14798d9637c60a33c55632588639352c7ae3524bc72f18bf9472caae63450d32d184c9366c3ce0a3842d363c3b21084d8b27885362e54d832ca9aa135fc0561de4d7304e802105dc1e605d4d6f0618d89355c1866e54d432be9b6d34ec81663e4d371e59ab9348c52e6374d1f0db9b71345c4564344d0309595611c4c266472420b07482090eac1da0ea43a707683a50ebc1da0eb43a307683a1084c1d2084421b0748219083c1d208342cf07582cd0b4c1d60b445c316985c1171c5a6171470f1b987111c1c6e61c341f31b98705073c1ce07c4bcf3458bcd33fcd823554cbf3608cbd324cd82324474335c874133ecd7235b498b36389891fbcd9a1fb4c873668c85314cd9a3144c9f3278d35332cc9e3324bf73408bf52fbcd022fb4c833508c812ffcd422ff4cf735f8cf52f1cd7e2f1498b34e8989218cd222184cf734788611fbccfe1fb474333d87412f3ccfa1d0400f2f3800d6fbcaea6d1cb3a0619b456fac8ee085c1d20854d4f1eb8d4d6f9c18a04a81bd634caee6345aaf2089aad172c02e1724d3f0788d3d644c82a644590f079990d176c5ae1764a9f1bd8a9d038c6fa03841fb07781f908ec1e208e423f078823d6f8c1e60b548532088851212c8222124237078823508cc1e208c422f078822d1c9c6ee1c9471f1bb871d1a6c8261a6485720888550b8c1e60b842df07982dd1a7c8261a7469720986951a8c8261a846a720986a50efc1ea0ef41c720a81c506ec82a06e41bf20a81bd070c82a0705bcb1ed9bc9072c54e07242db07982d964ec1e664e58e71ed98e56f7c4ee630c82a6305bdb17987792b5dae22c5496b21f8969174c6ee2b585d11c8c6ee04387216f5c9c62b68b85306daea3065bd3153814210a5bcf1c094596f2c8221b588496f1ccea3644b631098b61362c1163625bc31b1866d6efc4726cb5bbb04581a96edc6ba28e5bb3667857d6ebc0e605a5bab66785716e9cca215e4b432d08b3e2275ba324c8aea2c75b9f2038b81333cd72333484f2088b9e2135b9b2c78d66365cd9a3658b8d671cb3a1488afa2e34c8b6718c8968cda321cb872a6365b971e58b3a14b9a316e4c44a6e3caee2c75a5f1ec9a5d1c2c6e61c25acf6b38d6d6e2c82a1ee884d6e1c45615f4c173058d9a3598b1d6e0c1de0fb5b5b07e83ed6cdc5162ba8456)) (q (packedGroup 6 0x94829276193a52a3d42652d832e0bc82fa4ff93d25418286758438b0a48a8e505838a2098a562804a8f0a4858a2a349c70948292106939a4e889c619d89de3f58a6a29d94e250682fa52749c7091882648b858a4dd441b2098a027618a564e942530a482463e7841a160858a3e48252547833e50a42532098a020e08a4e3d88252271832e503826250742530949d9a4ba49c7501882624389c5106c292209941610693c23e4833e0cb94ca4fa890e0a189c77788a09106c1ee3e482463e788260cf832e53293ea280890e0e08a4e2828f62661932e11a92e90e2c33e532429331882921fd81a21fc9be213283ce4dd93520b5c82a0b5912a733852e4c391d90b5c82a14f82d64c38c590b5c82a44a853644b429309182d66528c620a4858a4d48f9d0a4c2d6652829209193d60e28f9e3d88582524933e09c85424c699860b8438b0b5994a4d442d74e88292091882a1628f9e1569dba0e29dae29a89c60f793510a4c2920a69dc6774429320a8292771855e11b93350a4c292106858a07987f20b58c620b784ae2df886a22283ea6fe83ed106c2463e7936631884194d9c2463e79d8e29a9351091c82a15993f6091942251893b64d9855e2a383b24cd821e0b783ea2239b414d9d3664db53b709193a276c856652193b67625487518824676c82864fd85660f49dad518c566091838676c53534db93920c29351508c7f61fc932b07a81e6134512744994120bd94ad449c2f20c294211c4c1d21c44bdb03380262a28bd9091d3f6091846e15987f61fc882a15784ca0f181a1271c7f22088a6a776424709185660e1441b4f595120c294c1091c2464fd856610683c675c441b1fd87f220a841a13243cb15f999e2e54247521824627183ca51894c20d784e246243cb52189c64fd87f61fc8b7a0f29d01271c5662088bbe2ed89c644989ce4f183060bf93cd449d43a2739329091d48615988220db82462ef8bb650e89c64ca8a5e44954873d893f615987f220894862ef8bb627191262978b820f88cb5271c3c20f683de27154873d882475019462091825609693d64c69da253f53f7159882a1569ddd271c7f22e083f627181f94f8c2e64ef53c752b943a0c093bd4edc82229a8bbd4e9d4c250a82fa544425309493a64f1824a4fd53a709882764e942534f8948609493b5779c8de07e5ddf7779375778c86a07e5ddf15991394cac7f25148b820c293294d9d3664dd5ddb2e08bb5775c8ca07e5dd320a994a4cd855d106c41a1575dcf24088c276a5dcb0619bb9768c8ca0ab81f94c0c3b215752eb4ba93b64c0827a5215d8b1fc8b82768423b0148239512c81635553371d9876a10c842e76e8a8d492c9de492513b5129d8a14a91394cbc90e08c532b0f793b14c9c33e4d652e3090932e4c9827609c93364ca92e1771c58a4e85dc30f38cb575fc7661da9d7d76fc05a08b5da32088bb5762dd8a512c5125125d8b20a913a14f915944ec82a768930e44e5a47277914944eda46450850a44e5a47145853a480544b20a84fe145913d4c3c7f61fc9a454bad2ea0a082724f152eb4c382764ba53df01482354cfd3d6524824209d824a09c940608c822e24080524c3532b014890208d5127449932a4e9826e4fd532b09682464f151274ec944a09493dd448c53e14d91210d1dd8a14f882a14a91250cec33a4ca8346509433b0ce83364cf4ccf2be8ccd76ec82a12b85594d9c56a4d95db72a28ab9453c51614284fe4535db34db936215b936576bc7f61fc87661da882a132842e1575dab08d801a2275da72059c95768c82a484852e4505d9f00f88f1766c0522438235765c82620a80c9100c4a210083a5764c03e0855d8f2088bbd083cc3a0835d7b23989412a3c82a75e855d034ca8e034817e6365d8b20a918214b911d761c8262918a012f2cbca08448f323c821175edd7a1565d8320a8b1975fc46a10c5d7b1fd87f275e5caf1e09cad75ec3b21345d773278c4175cc7f60685d6f1ee99d9316c52a14f9131018c06201686990dfc04223b831e0df8c5a0845ca701e8cca2fc49f727b8b9119fc5de1ab867d231c9f617b8695175c64a1b289ca175866d18ac62a23185d9604c7921ab88355fcc79220f4aff1e485de1ab89ee20f8afe341556b2ce9ca5555c7921ae9ce52e2caea2e2554f041871d234c8d22368b85099c26609b825a09f954d099c26609e825255a426709995555dbd76e60497a60b998515dbd7f20ba82fe5db57f35e282f25fc5d6b0fe80da0ef57835fa97820bc9849759dd6675a97b60c1979d75ac2fe0c0988d759d782619830a6125d6323581f9742dd0a2c75d5f26782e1756c08200842670999749755c7aa67646032ba860173ec79620e40bf02f8021730c1e207782b52f1c1222bb879614e9cfa16adcc220e40f30099bba06c87de060817e00e874203c85aa2f1441307481da1045d531f58679753c81a20d5d4b2ff80f1751c7a60555d431f8867974fcb2a2e2cb166b88b8974ec87a2595d37151859d) (q (packedGroup 6 0x6365e0b1e59ddd781c81e6c95e03173912577edd6e77e884977fd9327559dfb1b78bb177dc75a2045df31e7892e17786e672259a311699a1679c442679541b1b1941a6ae5baf0449bad77ac6c62124c7f2bb81221038c7e69899b277a5def74f8d6635d992a6989deb68898cd777c81a20e4c47143850648342cf31182cd0dfcaee110850604884162c7857e0df81b1776cb2a67b5dd3110845a4374bdf1e584422f75dcf1458aea365872e25c5aff0409afd6f6cb026f6447b04c847a05b5dcb4ec941f667941d771caa225c5b536d4834971ec0b63c141832ba9a1a52481822e55b472ba93b26d18da21cb9c7976ec9322c4497325c8b156d2c4da13e9a4a6d2857576cc5166fc536f2ab936d76bc92e4fa5dab1ea9a79766d4ba51683065425d973df8aae3e35d8b1439d870d7857d760c60a1d05cff2d181920ec9cfd75fc53e3f15d733599aa975ada8a32a857d731c45a1e98aea1459cc5060c0aa27698e903ac1166fb9001011c2e65ec400f011817e060800e2ff80e974fcaee1108b15230c8c22595a8b1168cfa3028c7a4fa98d2132998e10384162a280ce0eb86461c453ab0fe88ce4ea4ca732987ea6a253033188b8f134930213340f311681161e98aea1458b2a2e394a63688daa3598c0666c8b1666381562ab80f174cc5f624654a764a9a1a529420b0828be54d6c89622385b64d65c5b21c888225948fb23e89654cbc88216c888e16d932d294c78a71646a71a98a521a65d1b0a79de5743c04a0305ce32e985a1733caea2ce852e6e65cc72c58d6664a9a1a6cc9bb952dd4b6039839d245dd6a0fb422f21a886e2d4405f08b8232017891572dc19e2045c9f6868d8971dda1a7055c271d4875610b5c0f6b89aa96f0cbae1685b271e29b25082cc3a0825b8f1509a9e0ec9c756d6ca922d445eb17a808a18f409301280914dbcb2a4db562758996e16d0c86a2228ae1589d62605495414dbd36e6fc5b0f1d288116b7c5ea1905ac32479cc50e7c44e2bb8cfa31e98d21038aa20e783f16a9d8225fe82fe5dd5a4717c86a568cc1166fb59cb16e870272d59b71499dc9651c75265140e306380e166bc52e6c159a76869bf1661c10e68b40d703598c15fdc7be69557cf0409ac15e2c7be16484320a5805202657532ba99ad562c1de0fa55730b184a9553c41a2e3551f2378b81544c52e74c55076df9a8e67c54ff0459b450f2c36a2ba89e214483c9538c516365872e64754cb0de83763d854af64a9a1a52b54c314599a61fa99ed52dc11a6b74d972ba851615f9b0e32887ea36554af14594a770587ea6ee549f13f9bb24ec549364a9a1a06b87ea7054b5f1e9845a2c744271098b5d521d78e33b97f551ec5b21bc8779518c7461d881691ddc7521dd545317a806550ec18e07a83be22599012c8cab22aa83ae2f488612c4cb121ca8b21059c3fa0fa8a960ef408704b8086059542b6d081a1509caea14599c9508c1926c4541f135837615c46cf1ed86ce212541b1d38849505c7aa504c10e69e540f13f850a3f840d704f80d6008540b0789da90dfc25a0df54072ba9d3d4ffc79674348472e788454fdc7926a94d8b2be8d8933bc2e633b53eb1e99b8d4f8c7a6703471723687154f5cb2a68353d30a59cbd4f3c7a674653c711a99b54f0c54e72753bf1ea871d4edc7ba6ab45d31eb85d14eccb3a13f9c151fbcb2a1459a311a8c6a217c8021066c3b207d819919ec6ae17786791ccd92a2cb99d206187321fb53ab0fe83ea2a58ae14e9c19606e539316b810e1c753772e99d554dbcd9e6758b5d4d9c5ae16d9bc14d6cb52204533f0438ade719533720992e14cbc9fe1a953270a781f94c7cb7a3a3c80e0684d032038b7d298c9de27b8e8d099c2662988d025d4826a55c531b14b99c14c3c73e06a530b11f92f30e085a112dc4b620452eb2d18b7d4b8c5b61bc921b064914b2d1881144ec6ca16b85b673851271ec954d2a3c18a2044a63099958a5e2824e5f349c70a89b59240c2a277544cb1169d45066c4220878222066990a13247171c585d91dacfa602d8f911d9da1e671441b1f387ea6a443471e99c266e3433b0ce834650482fe4ea43470ba93e10ced43a4ec82f250243374f183360bf830a51443374ec83064f342d71da874a05c42470918f9e09493624db82ea0c1935a31893910a4d36e0c19391094c8261fd87f20a4825213b84ce44e9d960b58382280833a0cd8826280882a3f58fc2126852e69194b50cdc826280833a20a94263f58fc2277852e45242d709487f61fc829213b84ce44e9d8211a9d7e76581e21d9876a10a83ba0b5834627192e20cd940e4ea827244982764bc941e6619dcd0cdc7f61fc84ee13383460cd841a298805208d89022a3849a3f04a8f51e94a609d93bd298d2ea29882f24c2827251e4a6320993be4f482fa12693ce4868a622779225271c2521fd87f20a484ee133913a760846a1d9876a10a838b0f381a1094c252765931d094c2520a489c60e293262a3438b271838a) (packedGroup 6 0x7a958905fc64a1a7404305f84421e581221419a8215f8bde0b38aee311837a0dd804220e883e1f48a2e30598cd010caee0488d06343992a31d8cfa62f81b21058b1e13a804223b8bca325417f1e59dee110850631f8a8a0489a8215f82ce2bb817e20e98c620f87d21f198ce3078cfa31e87422c7841618188a623a825a317417f110850615f8aee0488d06343992a31d8cfa62f98ce06c837e1058b1e05f80420c7836e23b86452f6d8c62f644cb04584c92d9cb2e2069dde63d8b65143c50e3ef4bff2ff8cc14acc6fa1bd83bd4a9c39261e41f32cb89b607c529b13889b66275283023990549fdc7a3c652332099b3d47bd88662282fa601518b209864a1b288c628189ca26f91891c8cb462b787221d291ed48ac6661968695483c94217091fb32f8d2d324cc9230d51ef06486ee043996e1c940e303f80e1471caae2c351c319286c271c51a76b08415234c9ce19286ca28188c668488d22d0519b20988c6462c89e6429a9512ac4aa367511704b8021444c9ee48c510724c9b910e8caa20e844ab6ba84a9440c1924ca50f30bd967943bc7b271b802143ac21e01950b71358d9b0dd8579364c6ba20f4d7736496c1047cd660478d750acc2be36682b142bc92e6ed509f7208cad3abcaea39a8b1e1f39acd39acaea6e64e6311681161e78aea52b85166368d663019bba1f68b1e6639d823074e3f2a78d872748b81355cd661f39c7533cc7963288cae047da1a698811d33ac5165c542570959d9d32ac21e5144c8f07a81e61304c872b78b81311c50e6944b3704885326d54b332ed96e52c8c7a61138aee72249eb14f92291cbc87a27546e31b886ba1ab92b11b8d29a1ad92a516fcda20e8ccfa2c341f31378b65076de066698ce106ac81a6a44183206950503cc78a73740b31e79c6102bc9da506400f02c9a2a00380ae7748c4602cc0b215980d202b800e33a8cce68c90dd02cc0b202bc0f26c680ad034c7ba77e40af02b80f2034846e1598bb60608d925b083b20409afe0fa9d1a058418314585662ed81da5c540f300380d21168f2d034c00e03c80d236581163cb40f315980ae11b96e62ec8bb61ee8411034c00e0348116433835e42d40d302b846e2ba85160ff80f212483b25b180d23048c8e0038d222ba84ea53040f315980ae11b851607696dd02bc00e02b8d8602b800e03c919a33391a668a800e02b919a15981a6123855e66640f303c80ae1458aea00381aa15f8d965388ca2048893a686927e2e581824a089ee48341ab00383663f7411f4429c1503cc0ae02cc56606985162ed8c8502bc00e03c8456116909e6c6800e03c8456116909e6ef91c21e28e6a39883fe1458aea1598bb647198c62058d063428d5664a9a1a524894e4699c162e583b21fa8b362cc96d646281aa03480ae02c89ea0478c6e31c8bd62c88d2616f81f103cc0f21458aea003856615f949e3659dce5388ca232b872e045811e2299a1a5249a627058b961f38b362cc883a0e884725b99b1a2ed43a323989da02a83fe444909e43c8e3e390893224e83b221891164408bd21b898ea0e896d219d910503cc00e03c8caa115845a6c6909d32ac0f26c680f20038cf26fb872e0458caa733909e711893a4404cf30038cf21e99b3652b91a63019b166df40f31598bb603c8d9315b970503cc5662ed800e5b9847203c91c6783909d03cdb3603c40d30e880d20e94d8711584424664d230d78fdd33cc0f24274cab53291ce0db91f9311cc460038cb60398f2e064800e04587a66df9a0a3028be264a8c7632a8d7a15f8fde762836a0df91ed33ac00e4064c871579715317cac23178941311c00e3114aa7156971503cc366433400f15981a600385162ed971615780f268a85165c58566076c1a615640f376c8daa6989e0a2a983b25b581da03c970613890ad2a9ddb236a9a62782897e3ab80f243b42cf0b387967778d1a32c8d0e33e8d0631d992a2bb8442141812231f9dee63384162c7857e06c8aa605f804223b825a0c786470eb864608442cf67982cd13ecaae5c042cf1e59dde3468cb234299d63418c8664a881a06184fa13682cd25fc4da5c1400f33c8d221ee814e25f800e6c68fe22ab881e6929b4a3618d9210d992a33a99d26eb9b2525fcd226c690ea679897e3fb50eb33c900a25fcd221ccc7ba212810a129c6624ef42cf2cb9a4a1cc99d212a81ae15e84a62d98aa625f811e02983160ea82ee0b34cf368a8d21104c6de212400f2ab881e1e286e62bb8442141812274f9af673d8d66169802e64a8c7633c98ce06c84120034d1f34794ca3e14dd711c99b9348de1e3488d6e37580f1348de1e76c8d9e6758d222078aae5099a4a13890a5348de1e76c8dae32c8d9e6ba8b2a1458aea1599dfe43a81861368d2212a857a0c590c9787ddb23688c0a787845a0459b167515e1f1599e1e77f8f1d787ddb2367894e2079b166c95e1b0399cf5785c05a0304c2730981a9784cf060da8f25783c7961458aea04594ae1069a233419a22)))) (q (q (packedGroup 6 0x41a84f31e59c090ebd09e15e42d70a5906d01bc06e3d3897234442cb2e79cf101ccb2a2da406f6f2903e41a806e41997b23fb8aee1109aaa3599a1a2bb82d501bd06a5ec8fee2bb84421598df237e9c4640f879e0a5906e13c80d21428b2a6e5900a3c78e6a3678da236a811a24a892233e8c0a31e840e32d8b162a280e6056806e01c860a2f38fce1f586ea0eb8c6e31c8bd63498faa26c89e60b289895ecd06a05098c267d8fce13b900a4ec8dae32c9b1a3c7845a5ec85721358fa95ecc35e3ea48470da88fd13ccfee21184f21109069541c76620e54530da84f615e541f1ee88494fdc6823414d1300390691cac7966ac93b111ecca25418d12686872a6cc441b1539be50b5cb363f342973ea8296419847a409837641a8aea0b58f1e1e9845a527900a4fd841a2ef8fee6a1850a77153f711e902625cda0a25c4c9705098c125cd06a11e90260b58f1e11687a63ea8296419837664788eb24b837f6f2903d0b5d06a2ba8faa0a5906611e90260dd837e0b587ba6f2884a40f86aa1b1892e41489de69d437f13b851632542d711e82962ef8faa419902641a90624fd900a6a18aa21e58aea0dd811e25c8d5623a9d3e10d903e3df8fee02382d64f0837d4fdc4fe33c90b547bcb46064999d106cf1e0a5906611e902641891ee3d38516106928236a9aa23f351ef11e82964198faa47b93c240251ef40984fe42d9a2232846bb50799c511ed06a66a97b2402829641991ee4ed906237f8df62ba810268b81a23d3880e06399ae2e080223688da626b808633e871a40f93f61ae843611e816227689de012945241459ab2a897b240291ee4ed90620a5906637f8df666a818a06799023d3808614b903e355906966ada0247b57b368a91ed355c7962ba892e66a8d562c351ef3c797b267a900a148852e47b5a476a68f4d67acdfe37d98f63d3853a7238fed5eccdfe37d906a5ec900a2d1819263d8f4e30790622088ba64e7999f65d92e963dda2e15180d55ecc7a62ce97b27058c0636a99b27158f4e6a69a2e3fb80e6055c11a11381555ecda1a27c99c647bcf4e6a68fed2dac43e67a484766799c50a5c9ce3ea82962e098e22e18b26203900a2e8902641a84fe13583e26808f1d0f8caea11699ed0a5c9ce3ea8aa20a581a20f988462d18b6a268900a41a8c0e135902604083e23c785a247b83821178f7d303d89e5ec82f660848472a8829606880e62119062749906a4098aea6808f1e1169cc663d8c0e3d3811e0449bdd0a5cdfe37d880e064818a749900a3d3906a4099cc66d18f1e10d84560a58f7d688da1a55a8fcd684c9f23414c976f98f4d211c6de2738b9e2df8b8621188063255a0b1448fcd632c7621d198c9656c9ca2274abf19a872522ec8ba2af4c4b3c78f7e01d903d2afc702659995a2b144a31c099666568abd125c8ae5ba849612896792fdc1321ef9bd922bc496127967d03bc0ce03b462f18b896d0eaca8a0ea40bb02e8bf631241cf22b81cd66ec40666e4d3f01280c5244c46a0ec8d8e10a891234f46d32e786d1679c01203159d31e59d0966ecc3a3049d9221783a966ac79624b883266a8b0d30dd8722c298791a1dac61a14a2722888ee1868a26250471322a87121708cbe30d59a72ea9cf14e1d3824e18811666c82a0628b1d663d90a68793b1642c79620f46833349a1a1a058f71e9845a2c558f311d9b2d636c18e445434f080834d633c6961a785f203058bf06281c1105cafa10549a326882e12cdc51273547e71409a511cfcaee1128b351a0c6861a087366de473b3419a1a4ec8d1a32c8c76343845a2ba811a14284162e5857e0c89a8906cc1b206b873a1cf87e61fa868a6b18b99622c61617044f313c9b1d1f1cb4672842976808102058808264042371f183f105cc17216480520a58235621caae6bb580774f96df6b893d55b4db1633956c70649d05562c51656248d344e88d1562da1a64a958950ec016030532b20681f14c6c19250e47a31e09d15021c7be021461f1e7861d17fc7a217f419b07781991fbc81a1fb49f30619a1a64a8b3a4c648db1928b464ca89ce1b289f24628b8223691995b0c0b63f6558b06b81b21fa98f1179c5e618c530f64a9a1a2e48b961fa930d541c5163288cae6a09a1a698910a63c54e32d19d25366c4e236654cb49889de491549352489f552bc79243e549336a80b67004d431118d41514c64a691542714f89e21068b9236a928369899b267c87d26ee526b1e6811614e8afa16a841a1f498d9325c8da19b4c4714f89f527ccb4e27c8c4531fc01a16c80c21a64c5f1e69ddd311c82619286ca77d9ab9047c7960474c1f10681161e58aea5299a21305c4864a04bdf14992692f2c53e6fc4a331358a312c7c6f272e4647191905d28cc35e15e45f717d9c3d0dfc47204080e20648b466bf83b24b8932a2b68b8e0fa802205d81fa1d1837d23ac45676e47c772c83e9191c0b63f7437b0de901d11ec92e28c437f02084790dec6ba40b431f27386da19b42cf) (packedGroup 6 0x64f824203b85fa03d96960f983d2587967a59c80260548306033966e0a1965600f8cfd1c5cfaa58b993e0a685c903dcfaa58b993e03d96560a185c903dc8b23ea962e64f824203b85fa00f80f65878026054807e2fc8c9e59e830659b82a25a28b0a65a40f722c8faa58b993e09080ee17e83ce59e96720c1840659b82a25a28b0a23b8f4e6fa40ef3ea962e03d952a1728fee09082a20a1829a5a2965659d88a223b90265a088e217686fe03b96962c287160f3967a59c8b5a1018ac67648c3a354471723880ee5a58b0a1769ad6587815243f861a198968503bc8e217686fe1c583d25879672009815203380ee66e8bf9409c5ca3ea962e3fb82a25a2828659588ee03d952a00f829a59d824200a861659e819a5a5900b0f983d2587967205480ce33fc07e66e8be5066c6162288b0a2d6819a251961e34b83ce33f9db659c4fef3ea962e3fb9dd65a24fef03d952a3ea962e64f96821858fee0f996960f696760a08b0a46c4fef03d952a3ea962e64f9682185802a5878ac364f968222d9de65a587026598cc2356967a2d68ac62b08b0a2a296760f0967103dc0f6172d66e0c1967903dcfaa58b93260a788de23896965a080a2053810258785ca00b870203d4fcf58b96460be96353dfcf7e3eac30a43c4f7f5a382f25be4f4f75d89453c7d73271a972539dd7425cb8b0a5b94bff47e894903dcbfe03d4e4f3938e765a382ea5be4e770c182ee59e4e4f59b96b60be96a537fc08210a4dfb2d5800d37dc4d655c4df3145930d365c5de20d4d83116949d35edbf61de4913145891120dc9ee6ff47cb4fd9cad19fc7961ab87ca19f8cd23368d0636988361f39c151f2c7962ba87e21f29ce5350cc7a6644d270419a2d347d91200680c52b5c78a2ab8aea2b54d1350c942e10193d92cfcb3e2a74cef2b7810e1c9866a2e1467b60489ee3418cd26869b7a19e4c8b045874131ccaae6784c6f2e9885106bc53e06b4c1b045845a3654be333e80f12f5cbb275b492330689212e6c52a27b8b3a2e6468f1a38a012f3c1ea07884212c3c8aa6224a332ba8b9526cc5ce19b498b136945125cc81e2ab9af1244cb2a1389b0a705408f121808e63f48eb04b9c491f7c4f628c473f65285911cbc016031468704a9911182c36a3f645c739d800e393459f41f800e3d5451f3478f9e3dc837240b445f0ef823510ac10271f439f219872d0d4db4270142d748491421479201049c12644542c30b0981633b97e50b0d77e5ea82ee5d8429704c848269597ce1d49789072caea16f99ad06fc272097974d066c02622986161c085c647e894505cc9de1a19c2901bc79a6ad405f0b581aa01b9026017906a1828f1e1508fee113811a1518f4e3f384ee1e98bca3688c7a3508f7e11f94b5017d06a01b902605c81aa166847e3df8fce11a8fee16782520178f4e1cf8c7a3688bca6b9906d017cf7e3fb8fce080817206a819606f875614d805d05cc1aa68a8f1e0a5906e072906a01b902605c90622ea88ea419417306a806e409829641b819a41a81723fb8f1e11387a637f8df606098f63d341cb2ca906a05c8fee11387a60e78e69066db1606a417301b902606a854211a93c60ec8d8e066813210a8b0205c419b06a806e40985420ec846a37f8f1e0b09c920fc83ee41b80e60668f7e0d48f4e0728142244435341a845e1e9806e40981826df90622f88baa35e9ba241942c33c781aa01b902611a83b241a82c2219887e2c08ae26f48fce2e98f4e418853e30742c33c781aa01b902615083522b982c24f09b3a2e88f4e05e898a41942c32a8806e409906e691906a1e981aa01b9026150846a36381fe0ec84c23f3853e2f28daa25c90622ea82c10d4caa241a8f1e1e981aa01b9026150846a36381fe0ec84c26f48f4e1f78ba62ea906e0b0d06a2ba90660b08fce662853e36089e23688da633e8c562c3835224b80aa02d903e63a90511f7c1aa0ec806e409846a6f48f4e3c7854241a87de6ce8ba205e90662ba898b7368fcd1f7c1aa0ec806e409846a6f48f4e418906a41b9e0a3419a1a41a8bca3f3460b68a81a90e7c5363f3437f1139aa906ad06a06a90620e7879e0df439f0b58faa402839e3d381862ba8fce14a89223229cc90e7c06e40981aa4188aea4028b2e3ea9a9a0629aca3fb8f1e0688522671844e04680e63678da236a8e6a6ba8c0a0568fce2489bca1f7903e1828bcd06ac39e419900a06a8fee6718d9e675900a0a5906e4ca8fa90e7d00a06a8fee6718da231e806e409839e11f84823df8f1e0468d423f3439f0e78fcd24ac082717439f40281aa3fb99c63688c7a3028cfa2be852201b902624a8f1e046879a3508f7e0e0906a0e7844e4fa80e6469815906ad00a01b90262628f1e691818614b81aa0b5498b01b90264029a9a3d3852e24a8fcd25cc06e4099a9a4a08f4d24ac10224a9a2e3d3492b402818641a829641b8faa2489aea36799ad017d4ce01797d9248cb2e13795711bacb2a690406f0a58fce144906e01b9062)) (q (packedGroup 6 0x16b85b60c74d371719c463804b231eb9a651f7c11a2c845c71718e0a384888e171888227e9c5a37a8dee24b89de5ca45c737987de73c8b9e22584922238b526668c121b7941e1718d3638e800e3874d371358e126688e5639484fe25c47df1f78de920fc5ae3328e95071c14207147df3808dee1ab87923798dc620f8d1a32c87de3734d1f29d8a6a2c74cff60898620bb989d19fc0aa19f4ccb0438725330c4f637d4cbb1eb9391304c7aa4e44bfb6a68ff522bd6ea22b96cd2fccdd26a68db92fbd7065a6849e5b54b3f02a88352c7c5ae16d866d2b1c8220648b1d2b0cb462a24abb1168aea03c412b04a8d1d271c9c66f94a8b20a81962c749831e58c711dec0c664446073df8fcd07cc7fe1fc8779023d98607c8606151854a023925e3fd922649492622058d35023cfda07c89820238fd20178aea15284ee2058a8a2ce9b0673995563678da21aa8fca2538cfa3028fbe63493ea046844e68b891e03999ca1c2408f07c8982151808e4888a8a48749831e5878a493408f01784ee6c18da233e8b3a2ba81f21528fd23ef8f062059556441812a3f2808e3d941f307c9bca3f2437f1779c8507cc54a3ef86063f58aba6718da233e8afa2b1837e2608d9e6758aba2b0881e07c8f91260caba2ce86064998ba62608b0f1b188512b1cac63c193b63f74ac72ae99c63688cfa2be8ac23f687871e1892e4714ac36618aba181854a49492063a18e822b09a3e4324ac32be99c63688cfa0df9255181d9a61818abb1518fc12a2c816151854a47f9a2e039810242f811a1139d466a39cf9181daca181410b0429b29289cb3a7059a1e73e49c713b84f1181cfd22ce9a2e039854a13b998618190ba48292061e69c162059ab1181cf062be8b3a1e6811a0178fda1b988161139c164ff9ce639a8d9e36886aa247894e30287421c286066728fc9260ca02152920a49992465329aae2e9951a1df87b671485de48f494b12081991f9c43e1f949471ad89de1f2439b0da83991c5c92e39a468f3ee87161a389466b28ba61008b9e3c08f9e3ed8fb214288ba2788f91251c7161a39b8a3c08fb60468402755885201786e673c8fb224b86c63e985de2c8468f1a38f9523fc44e0468aee14288b25279d691c5cfba1a388fe1ee884e4ed8f9e1008fb63cd8f962ba8fb2110871523fcfba1a384023ed8f363c08f961e7844e25188522e98b9e3e78fb2398851624b88fd251cfb61138aee10086de1c58fb124fc5de1ac89de75099f923fc7ea39a465319488111b4cace2cf468f1a39b1a3c0468f3ee86d23ed845a1a38f9222c8f363ec9b362e79c423d846d33ee8f923e78ba611a85a21668402214835613b86aa3ed88fe73c8fb11a3c68e6a68f9d1a3c68e05099f66448f921448fb202a84023e48b9e1b488521aa8f9a3e98b3a365468f1a38142644468f3e489e2283868e3e788b23ed48bb2ba845a7038a31211c512211468f2e988521a3973d22cc45a0f2485f03984c91c5dada75c47130468aee4fa98de4f846771508295172cdf268145a71429ada10f9b5d128c9f26e944036f28fa10eac5123e4439b6c28b910e5c46a6e3433f2778b89048c1221d042d327183ed075c02a2c3414b006801e052947906dc1be55b419b04082cd03dccb668b856102ec1b6029d8ce03240073ea800626b8fcd002c0a60cf867602e82d1001c0f600280060bb82fa5bb96a65b688e264f932609082a20a195325bd965e23b803e19896f21868a2634a8d3230e8bee08584065b283ce5888152009807d03dc00a00182ee0be8faa26b8fce5bb96a60a6993d03bc8ee2509d7664b400b22d80060bb82fa3ea89ae3f396a600282420a6829e0a882865b695325bd965e00a861600f88ee2c38cba3318cca30e8d322fc9d92251844e01f40cf185802a1c4400b26b8faa3f380060be82ee5a99dd677996f65c0800a58880ee5b683c25b280ce5b6802e1c088b65c1858e03d85ca7528cc103dc60e64696f103bd7021c08b0a03d85fa18580ee54c40f700b88b617288ba1288cc626d885e34c893d03bd7022c2809a02880526b5965e09891bd002c2fa779970207e886677596f60f683ce5b696ca00285fa185953204080a1002ca8a2c282fa0bb96a622d800a54c80ee03d8a0e26d839a2ae97061628d525ba8c1210040f725282624f7965d03bca8a22d85a626081d634a8c1233d840223996ea5bf83965c1400b2c288b600a82821708cc23318d5a34c8aba26d8949001cfaa58b80ee17e80f65a0800659d967a0c1966e0a687160f6961d001cfaa58b80ee17e80f65a088b60669de65a5967a7758b5a07e968a2198b0a1c5961e0f396722a28aba3548d5e30e8c12331800a59585c2001802a0ea952a0ff82391c5ddd65a2802e2b0419b03d968203b85fa3ea962e090967a0c1966e0a7828654a965600a803e4028faa58b967a0c1966e0a8968a0a1965623b80f65a0829e54a82420669695172c02e65940f73ea962e23880f654a932617240f71c596763ea962e) (q (packedGroup 6 0x454443b2969092114843a4364b9f0629bf67129429296ca5a42590924264a5b296919211391ad296c43e4249195293ca4e29686412e2c5121459145197c8d64c9865e300993e0a8864110cc4965b2422308884312c8c6c61929c21288ca222868a2a5394a235408a225374b1714e911d2c1c3fa2dc93a92b1d4ee5428b0a5224ac31018ff5298cb5a53e46f307986f61bc899a235889d294cc8230f4a1726388ce2dc89d527ecb5a4c1463f1d6874618f8662190432320081a1095c322095496b4d181524c149234d081524bd46bf1d19b0d131c5c213186bd1a4c69602e8691236c86621a89fd210c01a0304693209875a1a4881112ec01203044b712e84b520fd336007447b14584790b5d14e0b547931e58ead19fc81e19f41571e98155149c5b6149419705181951c9d32e00747134d9801d1c3cbce65342b311b82b11bad13a236467f1e29af5171ccee6f5452731f801d0e5c79236441970228ca9060c5262484173154808e158415b2858ff5052c14a59a831a595414b0c883125a4412b21b8969044c5121ba409f14f9491007c12a0448bee0078e12027814a380879632d80e63868c72056942238b415b7828d0e3028cb6039879631c889621c9bfa060815610d883e6a785421668d1e2eb414b68a8bed027cbee68a801e3848bee04481a6225888221c8c122b883962c1882205285ae16d888e66989d619b8842027974104acde60078e120448dfa386411304a81122fb94e2379412b159870e2fb4113223888227e8bee37b92e22989399007ce122f8801e05c8e2a0658ea21168dba04a8eb26668b2606287a620a8dee16b86f216c935a171875604481422138e923a38eb61429a0e03989de39a8da222e891e302815a3a945c700781720658ea23848aea1bc8dba20a818a04a8eb24d68be238a845a6668b2663084ee7058da233e85c62e78eb66aa9bca3a945c736e818a007812a05c8eb21bc882a4d68e122f88e2a0658ea2116999a2c998c213b9c163688cfa1e98aea2c58aa239a98e62e18ea6273892e382419736e801e04a81723ac818a20a86f200685c505ccbe204a8dba20a8e1205c8e324b88eea0659a9a6358e9a1d58aee11393923b69e1a32d419705c812a36e882a4b88eea3848be238c87a63b0845a0658e9a2bb867e1c48eda5b780f11c4c82a4b88eea16b87262a8980519fce323a68aee3b0845a3ba80e673d810e3b6419767d8db905ccdba67d8dba0658d5e2f88e1237b867e1d587126768ac64e4884a2c986aa2ec9d1e32d80aa03981723918e9e3bc8ee61e989de1b99c521779bca3b541732948ac205c8ce638b4ac33398e9505cc7a611389de05c8b8a1779bca3544a532ba8ff63568ede38d844e2078a512a2caae501471319f8756104467f36e801a03193a50cfccd6368893d04acdba0cf812a384801e37b867e1c48ea66a68e922bb8afe39e4713151801a0319d2919fc7122a885ae2c8867e1c48e1220a805e2ab8c291c4ccba0178712384467f384801e38a867e2a28eba32e8eaa6a691ca3a44a8b1c49c123aa47131e59a3a678467f19f9a3a0078eaa6318d0e3028e1238a87960559a9a3a4467f2a885ae2c8433f36e8be22a2801e3a88e2a37b8e1219f8796116833e20e8d066868ac10cfc79616b85b61f388162068eaa3ae8d4e0c78aa20cf8eb519fce2a3a986ae5fc8d0e3028cfa341879616b87123a48142630991213b867d1c4d3e24fa871218593792f8c12a36e4ac32ba8d9639e4a8b5088ac23748e1a0178a8a2c98be1374ce1222588722b08ae220b8bb63af8eca2ab8dd239f4be33848aae2068aea1e5883a13c9aee343856a2f84dd337b888e22089ee28298b9365c9ee1448b95354cd523b34d5f20885b61bc9149333d7f237c8d0530ad2e23864bef0078ddd06bc0b606b4b9b34299f11c3c2464b8401f0078e1106ad5be5708332573401f3338bee1c381aa6698e320078cce37b8aea7158c2a36b8b9a3a24ccf2fb870e00781aa3339a322e8849222382e2388969a0b18e25333c01e1c389f23419e0a391852e3074bef2fb870e0078dee3338d5e68c8e31357c6b66849909333da3238d4bef0078c121c3889621c8bee2b88cce2ba94fe38b8aae3914d5b3b78aae3bc409f304889621c8ae216b801a5c798e67168e765cb847e027954a3128616354caae3b54bef06a8ba6007870e37b888e22089fa2fb973d333c70e0078dee223888227e973a2fbcaea27794fe38d470f16b91260078cce6c68e02512805d007cdba1c3801e3544b2f60397ee0bf9769007c1aa2e89a9a22384920b8801e22583be2fb470f06a84921bc801a1c3882236e818a171d35a1719aad1c3cdba04a998600680c66668b261c38dee62f84ee3808b2e2ba9ce6205805d354c82a124818a1dec6f24d645c71d58779056dc3a05641ab06a85c66f28e01333ccce3744d37110857d06ace123798dee06a998e2cbc6b638241ab37985c63848d3612485ae3548e1a2cb84da6bb8aa22ab8b2206a4d53) (packedGroup 6 0x2ba8aae16f9bf11a9c64a1a9427b04182791c1c93224e9bca411427f2ab9ced09ec086640426b09e826a549827e590467f1e28a89139d42201744271e3870509bcfbe14f8f3d03ccaea1e68b2a20698862ab80f219f84e6501897a22d89ba32640f32ba8b2a2ab842603c426b09e826e09a953d355caa235550cb21087253bac3ce69e4ecf318866d363c5aa47a486f31691d91cfc3b2150846a3639a4e1cf8e811efc9e270b445f13b80e6076416707a9b81042c0e608d401304281621ef801205981fa21b845d052c14a69c47bf05a87be0264eab26880450d3c35a0d34cc33aa96a51d2c74a43244533b38ec9111c45211148a32288ee9051c14643a4cab3d883823e748af32d88ad1a4c6921a749872618ca9279c53627947cf14587cd31ec0065c444f70b18b3a13d835e278956a3678da66ba8c56330834a05e98f92f6c2e658e447b1458479103cc0a31e9a621039d462f693e1444c9ee6d489f528dc9b60d88a351f3c57a11ecca211e992a68687d21f399c1304caea14a8c121f48a25441d8c601750f36739329060c18606099b5436c0065cd50cb1d1817542ec39261c40570159915366c10e0174017005801a025401702580160128fa12fdc28a2fd4d175af8b0a5ac4ce70398ce5111c14e345844649b4ca721a9d3909ed52e5ac827a58c44ab2ce84a91e7c79e1c54c2726d83763668c261f48ca542dd13237e91f53b3c5163b3509f21e887e2d4509b27b96b9425c4fe77247131b787122908b7d424ce7a017506f2be9c364f54e7b1e28aae2078e7941ac35e3c150673458a59418d8c21d58849414db6e2124077001954100ed04a01d8f29002c03a0024463294846140fc98e65f50271859891402c18a6b44e9b16c85b63a6416f1d8816d394d9de7174bf72fd93dd0c5c3163944f7f3df977e561827a6144bf70149cbe2fd809935fcfd627b90552ffc6162ff81d5013c04e35f4fef101946525ac96a51d42f776f9a9a78541bf5ff987e0bd979506dc1be06d97d106fcfee09381be5e54fef556824a563406319280613f3cfce625861a5654fcf18386125674fab602979e0bd988d08cc23221981f9282c86621a8a062824d7b20a8d793e8dbf66444f7b35c842d0c9cf7a3c6807640e431b52e94961c093450c5c3260c683165854f7f3df955a09f97a53dfc26e09a959d3d9d6360c096f93d3c1d600a9ca53bcc0021704eeb2849d793b9c8d64c94edf1029be927ac9ea4594edb40180763db4ed73d28f5a24b8f553b3c4fe3d04ecb3d1852e4004ec33b0916a13f91613b0c51614b928d319d93a3194ebf4a292922ab92953aec0065be4eb714d9b953acc53e06b89ee72a483720d8fd53abceae27889de48b4eaf44492bd3aac58e5c147d76868d8a3f1461f2ba89de18785de1f5461f2ba892e0cf85de1874bd36f2901d088cb0208849e72ba9cd66b89105218cbd227988610d9cfd20d98f811a0c9de1a04d472368b21334c5de415493f1ac892e24f4b3714484fe3f04a3b0da8b361449ba924fc9de28e8d463349a1a24f460b18290311a8cb7e1a8443b1598439285ca422854ea732380d51f1c1921f140bb20280b9391ce463ce4ea3051821e10b4e9f1448f39387c50a3874e9b1a6801d3a5d9562754e931448fd93a3ca025ae4e833a083ed128c5161284e8b1149b613a1c4fe42d47db10f87d93a0db760fa4e7f1b19ab91d9c7666314e7b66587050e6c9e21448b2a0e6460b182907d398cfda0d78fb5395d01613d8fd9394d5f669f97e51b8c6e24ad86e24a886e21ac92ad391caea1449dd938ec74648c4aef04594c11f7caee113892e1ac9aaa1778d661f78cd27544e3738d92da278924138dc9ee277925138cc52a2894e2f26f995938acc6201146831ad86811f6c50a1e685761f68b69389c53e278930d1f6c7ce42747d71f687d5387da0e10f9bb12f7cbde47447d71f59c4d20dc53e02d8835380c9e24924dbf07781e2730826636f4df72bb99d136ec2e66074d935a5964e0b996bd2cbcb2e36e82f23644dbb36e97a137cc47e7584def1d38752246432760683265774dd32d184d136ecb2e0ba9785364d80e0b9984d347cd1e357cd5e0bc82fe59b4d5f58c82ea58b4d1f58d8cd759e82e65a940476a98cd60119861335dd120ba97912dfc5b216d869600742c30b08b7e33582ea0c19771335d78e0be97592dfc2c2605830a52149a30b689a22df4cbb32e97965ff82e66104cbb32e97e20bf975d32ec2f20ba97792a0ca8223d8a8532ad7465d282ea5d3498726197c60b997c9261c2fe0bc97c1002c9860024c7f0479b0131cc0065b84c2b001968d304cb3a0b1852a12a9cc92fbc98e28f99792f8c1921334983260805d2f7d1ce24b91b522bc3ea05981a20049319125c87e657443322b849610c849a59c4bcf2f3917e14891812f3c52a14d918d2c5d1222c5917d2d8c48211f80a114ccbb2214448b1229d5a058451b2078b2a1168aea2ab8b6203c42d745382d62f3851a14c91592f3cbde))))) (q (q (q (packedGroup 6 0x6c01a007871273c401f006801e22385b222089fe39f42a71e580fb7778d0668685126fc401b3848dce006801203e835e37940fb00783a600486ca2df8b1e28f8a4616b85b63b3801a03e8bb622588722b883aa61b987261a8c361839846354804618e82a607e43a7223887203e89d600680fa2f0801e220887210085262c780121b089660e985aa3bd929a3b143a700483a642e440300680fa2f0889621c8ae200483a64a943ab03e801a22588722b88bb61059879006c0fa0ea84a60048bae223887203e89d62258ae200785ae220801a2c786c2259840262d98aa62c852616a8ee23b48702185962a56a810202545ab03e892e354452703e8d5a3bb440326d8e090eac0fa00788261b28e9a2df8b1e210840229083a9129ce1a03ec4a603e44eb11a83bd129c05e384883e37781a61499b063688cfa1e2999a2c9801e16b9cea38284a637a87166b28db61169dae13a452713f852213acbf237944cb30383e62e144a7007888e22089fe470441729b8a462df440300785ae16c8a0629192290eac18a74d87790e9ce0a0dd8de5057cf6633f97fa0be987504bc01e1c986ca3a640fb00790ca1b2852503cc66621540af0648b46638866604b409b0648b4665b401303c8f9e0268012017810e02b9b1205e87ee3ee8ade03e40f3004805e0578f02004805e043809a02b8fb632d80f1057c10e1ec9126120894a16b816a6369b11026c09a3cd40fb2af9c6503cc09a68c886e307409b25e801302680fa67d80123e780ae05780f23e5415f0578f0103ec0123e780ae05780fa42298c60e98fba3438cfa2ae91350e9c0fa02b80123e7815e42280f244b809a32d80e634e8aa243a415f68a809b0268f99055cbba5c140fb02b8782205883a342894e03e8aa21e880e632d80ae2059c963e640fb02b878220580123e7883a3419a1a7258516069882e03e91f642d9c163ee8b262de8b822738bbd03ec0ae20587820048f9e16a80fa05590a27838d8d055c0123e7815637e90ea3ee415743a80123e780ae1e0881620e80fa42c83b23419a1a145954e2bc8af639c8e6e16a9c96172882e3ee8bb65d096d62ad83a62188f9103ec0ae0048f9e2059c961e080fa3ee8dfa0558d8d03ec0123e780ae1e0881620e8d0656280aa17289da20b8cb62d198e26a180fa4408bbe29986a20048f9e02b8782205883a341876a56241576bf91f503cc782205883a3468cb23438c0a3419a1a31d850a2be815e2e5409b0048f9e02b8782205883a3419a1a4ec8fb5004c0ae1e0881600480f2055809a0ea91f21cf86762538b9a42a409b03c97f605580ae2058402726809a05580f202b87822059c8e1cf8f923ee8ce26868bc9100c09a05580ae307853e3e4409b026815703c9a9a3cd40f33e580ae1e0881616a84161008d0e3028f9603c819232d91360399a020559089105c0f21058fba117c83e13a44173e584023419a1a3ad8f91100d8c602b41333438cfa34299d63419a1a6be40f33e680f21d980ad03cc0ae47798c62ce80124788d0668691d614a89f62e491e627691c1004c0f202b881600488323419a1a3e48d8a3e5412f196938503cc0f202b8782205801220c841634240f36a680ae205801220c8d0603c912a00480ae20588323419a9a03c9c9647640f3686956a2788c5a4c39131004c0ae1e0881603c80123cd99f249a9c963428f961058f99004c0123c040f30048f023ed818a68d8fb21598f9611380f224e8f6232a847e16885922e884ee13240f302b844e2058df60d186ae3e680f23e986ea3ee409b02b878220590b267c9c963428d8e10591f5004cfb210080123e980ae20598123419a1a68a8f9a14b9b063ed401310081a602b878220581021208fb60048aea04c86763e695121aa845d004c5fa5f384820408dc63708402069892a040809a04b86a668a88d2004445f192816a058874e7438699100daca3cd43ab72580af3eb83aa3e784021a399a63ed8fb22ba8b2a12987863598cfa686833e67e80ae3e943ab3ed845e1168fae1a384a60ea8ad5117cfae1a38c0668a8dfa3888192129868e42281a21178ea5301cfae3018cde3249aca44c4c93324868d337cfae1a390a6324c4fe1368cdd301cfae37e868d13ac5463a99a2d132cad63ee44ab5298c061324417253873d095c52e12a9b05057c79a748811a10f87da10599c615f815e13a8c920954cdf1a389721294c473118cde06c44a7129805d217ddb27318da22a88c0a2179da9129d93204384a543adcfe6384f6733f82ea0c1983d303cc0e3d997be0be97753d9c2f20c2983d3bac36227882c655a852a6d44c9b1638c9a36ecdba0bf830a5ad4dbb58c83065914d4361797ae6f88db9326cf663304c670f48ee92a2dbe20b049e72ca99bd24dc9364b549bb28095fd260c0e6043898125ed986017427b09e99fd22dcc660b8478f0229add09bc78e3ce853609b444b3bf8f8a3cc9a323db4203112820236285362798d42368478f14e826d1a9dd0e63b9b221a945bf) (packedGroup 6 0x3f39025018c056018430300486de50782ca66983021b78f2e3ca84e20c59a2e64c80e642443173cb8f2a3be906a24443031b7941e3c442b7195868e17642674d582660ba82fa513426750d82ee52a4063192883a21788422388c0d015c6de0c0805619288c60c599161a785f22958a422928a0603182b6730826601843171b78302015864a029943a12e8a562908a4a0168a060adc0c60af82b630083de50543031b787b663b85e22769d0e190420f0838d29099c0e200841830608fd908ac06600840c710487b6028874e66986de0b28852004838627a8302100865a290922a0ff8a5e031819267d86be06883422d282660c581e208a89d50ffc48e10e8cb90c5c9be27299a60e186de0b28872502872e09990523968e663928dfa397430364f81fa7588a0a11d40c70b2801266983861b784121ed89ea21480a21d387462838822100976e2cb89be19a8a4248a830268b9052418828267980c61cb805a1549b5a00d898609983fe23b82163108c9e0c588a6183861a55e82f255748a746791b613691a90c5cfce35088a625043030e180a203283020c58f7e3f39185111c3b211141bf06f8a3e5d7830a6004a3f0bc82fa5e644471fe882205d84d10c0c30240d84d6406430313884de40042ff0bf93ae4f283064ee42ff0c082fe0c2944d0c0d4aa0c0943510eca5a10e906611149f74fe94022d693e509ec7fe1fe827a29894a127ac82205d874610449e756895ae2d695a9111c44643d49db4708a4a63949d703f8021217c64a27288390d0cf8e3dc8efe3cc8f8a2179d96731405b01680210cbc02a0e9427b53c94ee204416f1d1816d025c8f609e4057025804a01541ab06a832e0d09691257d6721019675252ca9a2d4423f400852a3f14063018823d215cbda59f48371e589e51d2cb462f847431d0874a61982ea609474b0c1895d1d0d88e60282ee612473323599611c1c87a19387b117fd93e07e9d2e547447775881fa2328a7d0e9c8aa18388e648342c338e9de904dc13603885510a5cbbe33b427f7699011007c3a6007827e0e9894a00498f211d81020a59a56038858a1d2848a0958b060b0427f0e9894a09f43a70e9859f20b81210e9cbbe68a9aca3b08aa509fc1020079abe038848a0e3416b1ce98c5048c12641c902e41f8aea05a90124ec8da209f87ba1cc89d601786e61e29bca77a9b1a41190563fd85de048427f40b90124ec8da233e8aea3c98b5e404902e4ec8daa66c8f266968f5668b8e06062891e1169bca1c180160048882207886e3e184d60e4805a35f8a020ad83da620416b05a812640b907e2ba8e0641c88220648b4632d80e609f8f5667d8ff61108fd62758f260469c1e0179bca41180120e4886e17f835e35f8a022a894560e9427f32d80e60649a0214584aa3c9416b04990724208bb240b907e2f58aea3c9845a41f859e7559a2e786805d049d0721d0816a0498f2505ad08241c907e381816a64c884a01788363d58bfa215827e40448372ab8b2a04e8ff64f18d6e404416b41c90826f290462ca8e061aa86c641585de05a88363d5416b68b80d613b808e2cf8881049c1021ee894a120812605a474341f90722e99aae208874647b901241c89da2e9937631b9aae208874647b84ca1df93b63c9805e3d586e61d044cb0049a2e268866613247432ba907204599ae36886c63348741276cba66399045275daca3d545031408d35133c19232d8b4613390d231883d663844a313584a1274c49602942e74d589d20ba82e64ee49d350d82f24eb499f75982da5e0496723496a658c82da25944eb064818e13a49670bc966d0a0c19e65d42570a083e60954283758828100ec03a3e2428324d8b8607e9dd6219886a259858a638823b00482e231c8c2a3ae800631e97263c7849a46882820988076599823a0a593d1259c1fa21a801263882e2393495f0be97e924dc3da095492b16685922e8838d095c1a275881fa2379b9d061c18609548d336e96fa58d83025a9427b2678725006c01a09e48bf0068d8502fc01a02f489f0068e51225c01a3de488f0068d79220c01a3e848730068e2d21bc01a2e7448b0068489218c01a2dd485700698f5049c01a0494843006918920fc01a43b483b006919920cc01a38f40d700680d5207c01a50a47ef0068d711ecc01a70c47a3006895d1e1c01a717477b0068b411dac01a677470f006870d1d9c01a640473f00689d11c9c01a227402300680211c5cc8a0cf47133f395991bac6ea4b7893a4b446eb24c89351b0c81e4db46a70f384c11a8dd6239342735549746097975d093c30a09395920929575093c27209397d51a3c22e1af46772a280110dec60600442770de9029073d4426f3934100cc8be00c82761838c2e07345b70069bf663045b32e289e916bc28607e45ab00485275c196520bc9699129d0da00444171af8849100c2c200443ab2d191010e9d976638412f2e892f1007c01a1209a02040894a203818e22b848a07e9d626d9401b006812e6618841)) (q (packedGroup 6 0x35c03200480761998b2e196866a364847e16180920b9833a0938966035819e0f1828265584322db9a6a376976e2758a2e0308271035c032004896611a847e120809206883f613a931a04a80c211240932e8803200482e60ce807602485920fe83ee067828265584b2252409316180762978032004848211f846a0248cb60fd81a225981ea1d980c22c58855030d76e09a825a0148985024c3c61308432259844a0d68fc101dc40200cc0d606a8076002858e004803202481660309d0e78585f20ae9aba2fb8605059c606192817e2638221024c1aa0028012059838d00cc03206a800a162858e00498be6f99a9a086838e02482f629a81be06d8bcd086c58a630877203580760e085b66ae888622489fd035c01206a800a199860500cc1aa01d80321628c8e1d28be232d88060358219088c69a1a785ee29589fd086cbae2958a7663341ab00480762098c6200281a9059ca6a1814077163858a01d821a2e88a0224a800a0048166202880e067818e0fe88ae2dc8ada2b389aa1c3416709481a21818b6e2dc84b60a081662a78762088873d086c4ce6f8407701d800a0048606078d35206ac176033d38e4d3830a4da407700c8a6a2eb40332ea8ba600c80761b386c6506993235140770e7995250640332ea84122e9800a162858e0048a026f281aa62f80ce3188076199866a10e87aa0d4803200d80ea078821a38d8aae12e421b15c98360bc97b9078ca0207898826288b0a62641e313e8e3500cca02078821a0bc960a584960600c960d086d5da5758a1e57441e357b95ea28795e506ac0ca1cb85b5033c58a002882200498be181848e05d80ea4ce93220c2933101dc66621240371918f5d002c58a163800a0e08a6a29c803607e9de6174886621a823900dc38231a400b004825e0e3829e0028076163858a097838e00280ce0a1829e0a8824200481aa07882fa31c96660048c7a00f8012159821a00d41e300280120978eb906ac25e0028c2a00440cf0a8801230a80123ae80120be9725019d5a656782fa55f40371028462078400b0e382860a782a2090825e16280ce002402f1048bad002cd6226489961cc88d6077866619a81aa18e82522f8832a3a582821d980a66338036019884a0ed802e5bd953e5c3968a5ca95ca002972100bc32e548953a551802e0df43b75a096ee5c2971a12686e10cbc6163d3432b4e092e64e2937e4e5826f287832d033c8d60e382860a782a2097858a1638b6e2dc89c2094866619a865a06a826e1d280cd09bc4220ed83ba1c341ab07785b5033c32a4ac881203783be12589d209b96625c395365c281aa033432b0fc82822c69371086c2620f9801215980065b88c7a01d966630a97263c7840a00f88ee0ca84662948219098c006589425f1629be277096c5092d6e25998262097824a7689645176cba60e79981174c6a632d441320b8125098c2625b8425f5b896660979541098d666098972509cccca46e422b1d8875a1be8229019c74e1d58065093d21a2eb41bf1048fa906dc1be06d824e174827209782fa5d545d355482fa559457315c82f25928a1e58f45735a48a1e5a144bb5a582f259344b72dc8b6e1d283ee4ac8281002c49a002448f3189936506858e6f2801620b81262e98012208848e6f882de05d8cb621a888a3299bfa2b189b638094f62c29515123c58e6f2801620b812620899360b78176329948a5238a12520447726984b66f8443b0e788c1104c4120be82f25ed44135d9830a60943ff181896629a85250e9c50a15f8ca232b9a1a698910a68343875c197360c296510c7c5ce353831e1748aca193872507fc01604841ab07f81a90dfca1e0e9434321a87050a5dc1e0a543171ba8bdd0c0ccc25b642d30b88401078c2623b7405b0788059025c1e602542cb07a8a961c942b71388c25060c1660b4410b02d89ee31140ff1458e9d03ad05a5b08f59027da2e03980630768e7a15a9bc5015db1201740170b286de00599a640d90320159a2e418993203984ee076805d015d9a600582ca40d8b2a0c0814e1b78f4604580620179c1a01590220278fc5018d9a600590320c08062031c0ea3d140630c0814e03199a600590320b290362ca8f462ab813a3f9846e1bf81920ec89ea3f18b8e14f8b4a04281d9005c2ca00483021b780164218e0e2ca806268b90524189c4664c841202a84ee412805e1df86e603f80be3f68e62416911217782c641b90161538ff9018c2ca00590862ca801213883023d68b6a3fe80620609015018c3023d681160b290862ca8e0e05386de06483b227a8fda134809e2d3806241640170c082ca004845a2ba80160ad8aee3918f5d0adc4e23d78d2230640172ba83021e982ca00486de68b90524189c4664c841203984ee01786e60768e164138016135901a15380fe3ff8fde02f811a417837e365401713b80e601781da4138e161b9814e005818a2ba87a611682b61538ffe348811a15c8ca203f9a6e02f905d0add04e40682b62ce8e6a2478712) (q (packedGroup 6 0x2382262738221089c0120868f1236c85b61249be2023837a06a825604b82233c98eea02a8881086cf2a00484d63048f0506fc51233c8501060c1be3c29c9e06041b33c681d62778efa1458f2a28c8daa66c927e06c42073c886c6208864a00481d63be801604883761288f0e486875a6ae81922d1856664d8b8d075cf22005812206f8f0a3ca86021108f063628da233e9aaa6f28f15074d09600441bf05099f63c18f0e13d8011060cd060298f2e28385666318296017416f11c816203fc04a00840f31108ad5029c0f203f80a5056c04e1d940ff03f84f22068f5a7259a2a40540f303c815a3c2850a13c8f29056dbe634984ee01784f21e09d223fe40f32d5856620b8bb603c815a25f9015056c81a03c84f21ca84ee6f98f0d03cc41a029cf2a13c85123c1409741286ae416408b23a876a68b400b00286ee017400b0c8815a20087fe75883e60f3800a134899a022400b0a8824200286660258a460e440973b986ee00b8c020ca400b6f893561d180960a18ee6004802e07787fe1fe875a002838219980f21668b7a08a8732029922a02382c61b894e9056c15a0f38321056c80205681a2004890202588021ff83e62e084d2022994a64d886a31a932609081be4e386ee00b8c0205b818208941bf1d7876210b87fe2e0880209e946e0888ffd060c18206f86160758cc634c88a25458b0a52341bf4bf8b0a4c541831d7876210b81824bf92fa4bb823a09341831858bfe26d92d505bd47652594a252e94b24c18b0a2848bfd056c0126f8935605683e605b82fa4da416f02589021ff8b826f8935600486ee51c8ac652a950a12792ba1388ebe002950d056dbe24d5890202586ee00b8c02060816e06f94d6522934a51c94ee4c48616054815a12790e506fc0120be8159060dd1a0fc415b24080961bb802e300875e1d894760c6949651994a22379de674685ae632930625a842e4f9861610190d5025c8020f681a1022c8021ff82de134402f06f8182009993e06f40271d6874600b80260a8829e19086da0e4402707481de1be825e004826a00b80262d589626f2822d00bc1d20098b561bb81be07786f61d6875e0048206096807e022802e734887224682367578a4212b8595022c1be0048206096807e0b28762305802623881de1bd86fa1d18662008878e022815a2588096766821a2d6944e4d2931228881523c9425b06f88e24c982a218f420706f88e20f983ce096801207481de1be8206097c2be0228021081c1be0b2875e1d881d20f3842e0f98026258802e76689f608189b62d68fee3fd4207097944d074c28e0a2863d009c0260ae8012056c1be1bb862a0f788e21bd83e664f802e0f489620a8807e025821a074815a51341d30c1825d009c1be00981830ae82aa64f40270ae81be19a802500bc75a1bb874606f865e64f807e25686f1009c18200983b26f889020998011009c01206083ce1d881be1bb82ba18a990618886fa1bd83be23885fa07787fe64f82420a389621e8895a0a8897622f82ca009807e1bc84ae025821a288802e15b92c100bc02e165407f19a8265009c6ee4d0945a4f692f624881d200f802601f911a4378e424438be62ac8aaa33d820643342cb0b294310aec1be07782ba64f42cb51d830619a94890aec6fa1d1866209cc78e0084183004818206f81de1be875e1d1993e09a825e0c194765198662526802228a8ea21e389620a38ff610193e509ac66a06f425f06f993e0d588e207786f61be875e1d1948a51c826619880223a8878e258828e02593fa2888ac1060c1be1ff86ee1d6875e1d88746097993e09a865e06082862e0948a51c8ac610b824e4fe426b06f825e19a944d097c1be2388012056825b060932618f424f1019285056c1be64f89ae23881de1bd86fa1d78746099866251180223a8878e258828e0258d12056945508ec9fa4c542271d7876210b94da51f946a4fb94d22d684062c29285060c8ca060422352084064fc421b05b94aa50d896a52c8a1a3c941bf0c883da00483e606f86d61b681de1ff87460868b8227582220899bc208bcbc254394be0c1945d089c90217a8c69088c01206f86da1d1826624085ea0e3421b19981bf1d6874618d9da218c41b71378b6506ac47e095417f1648032166416731885aa4c29d61035c8da6584093024839259b40c30438c862b78abd024c35e0d8902d01dc07605f866a449817e05980d601d80320248b720048a5e285942219a888621f887a0b9833a2d482821c787861d387520ff891a0308226112417f01d80d629780922338b7200c80120b9833a2b8889a2a48a960a093aa161848211f8786130844a03083fd059c03201d80d6297809204388ce26f82ca3528ad20fa88722d88dbd035c03200480760248b7219a9c0626482e60ce82820d493be2eb409300c8012035807602482e60ce85920fe82822038b6e04a822e12c83ed04ace962db9975035c47e10d809200c807600486662cb80d610485da5db8a2e58c966e0bc8301) (packedGroup 6 0x4fc032004814a056813e06d9225056c0ca00d80c6496413f7778d06342992a675932a42f9bba44f404b17c86921a6898e27f88f601282bd04cc21e00c813104ec8321f088fa17d41372978a4274c887104cca020528fd1046c07637c803204285920628192158410b0e28075041d3560c682ea07340c703181060ba8165041d60257e870256d40c757895f21c095b101dc032004807631888d101dc0c601d83d668b40c707a803200480c6042833a01d82e6062997616d8a9a1618105042cc620314107151854a24540d312f82d9031c012326803210080c612b8591031c03219d40c31b687ae0c785ce25485e502cc55a6514087430852a4384057680818a0649b1a0b5900a004808601587ba034884e121851e24d899d021dd6e507808664640af0128765021c486015c19a04087ba20881a251887760568161006c092017808640a8de240c80561e58d2667f81060069ad63d18192063901e2a8900220f81ca24e8f71024c09202c8055024c056021902a1e088160248136400409311c8246021902a6318d0a253878220583b23a081020ec847237594620588bf670940870058086024813240c40932f58055016c53e0424057015805a017405740c805602181b20628de2030882a0058aea40a80c61b6901e02480ae40840c3015880603040c7378882a062809240889ce26c901e02bcafe3f140931bb86ca19285d623187b1015c092062805a015409340d802640c8f4606c902e0468bb2639901e24b9d7e1e985be755805d016d03202b8086016809102bc02640c90362ca8aae02b8f4606c80c604e813e3f940af40d903202b801668b8ce640b40af0609a2d021d03202b808602c40af40b8de2009811a02b8f46062801222080aa06e90023ba8fc506edbca407902e67d8b463f982c23ab87de40840af6f2901e24b87a62ba94fe4008b4606482c240886b20cf83a202b408740b903237881ba40a8bbe075889e0408cb6021931e3b28d5640741bb50786aa06e405b06c801667d8059075c41a01641bb1ee9dea6f29022187901d046c13240a902e0098bbe06e9002046805a3d18eca307411b2ba81322d5902a40b8fe6046844e67185220d19cee3688daa249840d06ec0266a18aa206e93c23f998d21f58d6506ed02a0098f465098fc506cc0263d1801640a9d7e307413f0098f4640b8aea04f96d240d413f32d9cfe0398fc66388e267368aa233887d2109409302c802640c8fe637881b23d1818a075813e06e886e40880923f1801627b902e1f78bd1075c1b23d1818a378881d06cd032009844e046878a2be926a14e902a0059bca40b901e24b879e77c9cce2c9902240081920b040b3378889e40c8fe668a90026718da233e8102021901e02c8dfe3dc4137124902a72595063d1805a3f9409302a90223f9818a0049a2e34f80926808025024cfc614d89ee2be8b963698c560d38f7236a9a62367894e039902a1e68d9a20589461f298121c2902e1aa901e16e9561016c136400818a40a8de2050823e3f181ba2ce80aa02f90220049a2e6f882c60168d3e02491120d5835a3dc810e11b82b201782be2b98816258867a407413340b8132400903640a81b201790f200441b3060902e04c900240a90361e58d4a09d9d4e34299d64ca8011060d036260902904cd02a40d902e508805e206879604c98c5059d61a582870256e412f40c84e2421403b75b98e600e4067279831601940db3b68f0d035ccda1a240270368f120098f2e0298f220058f267848f062788012138839226d985a0359855036cf060098f2e00480da3c88f2a2ba80163c989e21ef8da61c68a366f2892e3c540db0368f2a3c180263cb81926c4805e04b8efa14f9b16076412f03681920098f2e6c4805e3ca8f066a685463c2817e14d84362b540db3ca80263cb881a3c18e323c3402706c8f120608efa00480262e894e23c3852e03681aa3aa85823c189a260a40db2e894e204b825626881660de40273c980263bf81b23c482063c38f2a3c182027238f09009c1d606c8f120818f0e3ca8aea32d81922d18f260608efa0048db23c1853e2789cd60d88da61c690ae3c5802600c92ea6a19d02270865a1998a9603687a21af8271009c21a48c91c211f802664d82e5086c0ca49f89b9081cf2607581823be80120818f2a14b9b06369871a3c18eea27880aa49f90ae63b8f15081c0123c983623c141d706c8f120608efa3c888222e9937631b98e66768f2a3c593ce1d180161b191ee3c98f1a3c3892e24f9cce0d5843673841b30608efa00481b23c381d63c880163c9837612841d706c821a3c341b31598b4606c882e32d80e606f81d62a89b4d075cd3a13941bf2ef939e4e891ed06ccf22005820606c8f25060cf060888f0e06f874a1178f12075882a00485120d781821f189a63c9875a533943e2958a761a594c627b8f1906fc2223c3845e3c481d6004854e3c28f060d781be3ca422312482223c881d63c48ba61328c6d088c01236c821a3c485b6)))) (q (q (packedGroup 6 0x19988b60e4815d00ac00203d8bb203e853201386c6413802a0138dfa040970503ec04e00780fa040c04e4b584da4aa40fb000815603dc00201380160078bb64b5897e4aa40eb0008551034c05600940b3013839a028c4e2004407727382ee5be4053014917a1699279014c04e30688fe455404f000901d008c11248f401f000801e2838bbe03a8f4a14597160289a2a156401f03480ea028904201d801e45784fe2898816697916d007c0a2007807603a904200085160478bc61e582460409a02200818e03d82ce058877627380226e780822a89b02115804e01480b23da40f711c8fe903adaca028c0ea02840ef43988b248540eb3c58b3a13f80df0f880db1358011028d00601dd04202880766b2802501dcfca1448075034d0421e5904e03e8fc9028c0a23d240bb0f988d1028d04a4108dfa41380020648b460288aa24c098e1028ccb60399e0e0648d3a680872243e409f0008cb62d189ce6d380120f981e203440771168cf215f835e004406f0388686040816d019c51612a40470dd904500dc0020e4402b45e802a00d917213c800216c403700a904200a80360129986011404b2ab84f21e5881a20d856a5d4404743e8aea01b851248d40373499be613b803610684f24b192a2136897100ddbe613b8d26271927603c92c500ac02a40e8032116803645b801619f89de45d40371169a2e03980366da805d00dc0022d5809e49c801667d8bb238d8a024a784da6294033000805643e809e423402b0008b5677f400b10f83a5001c532000c00200480060e1800631885a9001c00a07e886a0b7800200a9d6e0029d6277581fa237802a120800605f402b00a800a07e88de7758002758804605f8036001c032150823200080120018e763e24037000800a00481fa2379dd6758825600d4047004800a07e88de7759d6209585820f084c200c803700d98e600580a2019402b00486a2002c0026498046012802a002882211d8002129404b00c80020129a86002804601d825211d40770e080020048032064800a4e890da2358e95012c1920f981a1011c47e05f403301280ba011807600c8ee65c197ce0028252235801200980da0379d620e08e964208fde06294263d740df01180ba01d8ee65f3802600480325c1804a036800a09488d613781fa0e08e964048fc206294263d040db40384de41e404b01d80320124077036847e01d40db02e9d62011c0de03680120008045037c2da02e40db02e82da00480321494007001824902ec0ba6f8803212940bb01d8002004815e11f8002004838677882e1012c9a203682560a882860a7838200c835606a824200481de07b817e13b804a158817203d83e62e1886e22089ae199866a02a863a02e830e3138c520d2983a560982e09b983102eca020b186e25f7833262b404b07786d2012931e06880de1fb83d2340866602e842e241873d012c6d207d81de0f983ce275804a21840df077931e1e183d2051876e22540db03480120008525034c0ca004839234740cb00489ce18140c720a8a8d02bc1ea0fd408f1de8bb501ec0022ec407700085a101ada5e017403f00f83e638a403f0f98b7231882e60ce88ce1969cb62a49bf900ec19e105403700d806a5f398e620b80160498012676885275587561df803a1b18c4a1b9803e64498d663080aa0368eea023403f2ba80263dd83263cc85de1c54037004882e00581260dc98e600e896e24c838e61c402b0008666214400300c800200a935e4d8817500ac0020048c6200a829205d402b4e383064da400300c8012393803619a866600096a6335963659e96f25b296ee7588df209096da00a95320ab828a5bd965e22a860e28b88ee0c48406083894100ac2425bc802a1848076597803e0c48406082807901dc61200a82420a396f622a8a2e09b84c603196fd000c0320048e4e199866a00d8d5e7588df209080020ba96865a0807654a802a18480ae595828e5a288aa28b826e1319692031c67264840af00a803e257807a2f98bea30e8cbe085885a170407709082ae0a2968a59588aa1838a2e23b895e2508d2a34b8c3a32f8ef2085400300c80123939d62090866619a96aa5ab80762838a5e29096b25ae88aa18388e60df826e250800254b8d2a0a28c3a596814a084407700c935e0048e4e37c96a24d89d6209088d6077812a01d82ae0a2965a03180ae57140c700c801239380365a784065ac88ee19996ae19a96aa18388aa59b856603b992e2878c3e5ae8c822858d161194077004803239386665ab8df219a96aa758824254b802a18480760a3965a00f8bee5ae814a30c88f101dd52e09096b20af826e40f96b9012cb023a8403701d803200489ae0f483ce37c866a2af810a034818a16484ee0128baa2e9873250680ca01780c600d86c203a404b01d8df200c810a16484ee0f380de07a9d62122818a0648022034880e1fd880205e83d22af866619a865a23589ae04683ba1fb821e10781360128a020328132065813a04f879a1e094ad) (q (packedGroup 6 0x16c08600e806611b8f8e016805e6318d1a32c8061016c06611b8f8e00e87a610d810e016879231f893a2a89942007405b016808500ec0660218026000802201a803a11c8ffd01adbe613b800241e8d2601788162899a2a406406700880863f7806a4208016019845a03340670198022021802634980ce01584423ff406b019802238580860f288b2110802601b8ffd019c0220218fde019882e005800204888b200940670218f5e145802241e80ae78380265c59a2a01940633a28fdd016c5123f7405732584ee67d800601788160158aae2899019015c05e00198c63438cfa20b80ae0388142644879634e80e601680fe01b954a00981526c0404b0128f5d001c0560008026116801601e800604898e667696e6007846e24b862e5cb405741e8dfa3d499f640380ae25f4047036900d010c01a035804211585766898ca23d489f240340433e08f6e7698f3100ecf5e010907900ccb56008805e2ab803268b80e6781894e35a8002009801620b8022024812201e845a2c498e624b801d00cc05e0008026008808e0288519008c06a0008026005859e02d80120dd80fa00c8ffa10f8afa1698f5a06286ba4058fda28e80622d182c2008905900cc01201a801602d803267d80364059be20158fd900cc06a005859e03e803241689de0118f5900cc03204386ee01a801616780b6004837600080262089a2e4ef8f5a04584a20ad9016026908500cc06a005859e02d80120dd803268b8f5a1288cb6405403301a86ce01a80162088e0e19286c600e819e1ff80322c383422d180362db82d22c881f617f40470118fd901ac01201a806202b970501ac0b639880b60208e5641d80b602780261e6808a01a907e38383ae15e881632b805e69880c200b9cea0259b71020c09e009808a41d80b61f387da0208f59027c08a41d80b61f39aca3d6408b02d84d6405806a027907d020d3c23fe406b283907602d808200980a6421806a41d80b60208026383907e02a905a0228f5a17289e23f640ab02f8f5a1a18d2602a894601740bf27786b602d85ca333805e780801d020c08205380ee41f907602a80f6416814e0318e0e0388fda50980be3d640fb3a480b503dc6b61a080f5031c02602d8ffa10f90761e680c60e940ef41f907600980fa3468cb202d80ee3fe87e63f640ef009907e41d80fa3468cb203b80b604081c633a8f59040c0b613b80c615f40fb0e59b7200786b663b905903dcd066dc40ef02d803635d405713582c60d797e5000c00201540d70008451024c002024401b0008019034c0020a540cf0008b31032c00276340c7000860902dc00240c40b30008fe5023c0023d140870009035020c0022ef4067000855900bc66a00b80661fd880205d8e4d019c002020802e203880a1fd880219a8066238993e0a693260318176064819e00a855a0988eba31e808615a8c71019c02e19a87f62008065020c66a00081de07980ca0058bb63034063000812d00bc02e19a801602081de238990e018877a0008bb64364063005866219a802e020990e023865602c890a24180b62a0800207c81de1fc87fe22387ee018921a2ed40b7000890624281f219888e207787fe4c98a562938c0231985c622387ee427855e5b140b3020993e2558016198866a238808e29f8a7a4c9997230094122b780af0008bb5023c02e1fc87fe05d8002020993e23881de00b866a198801602b80b62a18a7e02c890e02340b70008956023815d02cc00202b808264f802e19a86620058a862ed8b4602c846e1548742503801902cd93e0af86264cf8c0102bc08264f88e2077802e19a866200589020a180ae29590d902bc00237b808e29e408319a802e1ff87f2019c176181402f01980821bb802e300408319a80cd019c0021958246204406300082d61558741016c876077889a2b880ad011c05a1fa8045013dbca007404702d805a06b8eb21f88c221cd80d500cc002005853100ac42a68080821d9401f412800200c802a410801e013805603b8002011804e00a9042015803201880124258442435814213d90c5018c032013805311681d1011c04e4ec8daa66c8da233e8aea00c8a0e0118b5e6968ed5011c00200a80d2410403300a81fe410402b013882e03d401f68a8026013801200c837600a801e01180520008cb606482462d19cfe11198e248683e6033404700080fa06f801d00cc02a03e8cb6039804e45d80664b3402b000801203e801e0ea804e21b903a00880460e48a024269239008c002283837627783923a3401f000801e03e904e2ec9d5600a8022000805601390fe37e803100ac00200780fa2ec9d5600a819206880e6413804e4b380624b2402300880b2000801e03e8bb2755802a06481a2039904e013923e018923502cd04e2ca804e22c836a3879279008c02a41399f602c804e48f8dfa451401f03e904e00a804e410801e4b39a2a43f8c5e3419a1a00840fb013801603dc01e412402b00080f603e882214c8bb2676874600a80020628012) (packedGroup 4 0x3a28f39003da5e001400b000907209f8f55000c00a000802620b8016048801a0088c1a0dd8011002c002009882e0058122006802222c800a3ce8c9613b800d002c0020098022005800a3d08f3e0d19bca3b5400f0088002009800e3f089e222e804d003c0220008052009400b062802220b8016048801a03a85b641881c2372872e1aa88461b3801d001c00a0648006012803200e8f3d002c00600c804a3cf800e006800a3f89a5a64a8ca23418c5e3fc8016048898a3ef404b003801a10f850a0028b2a2be80a267b403b0039b1200e400f006800a029802600880320008f52003801900ec01a00280a2017801a012803a116802100ec03a001801a68985760488ca20059ada3fc404b00e8116002801a0ad801100ec0060068506143400700680220018022006800a37e8032012805e13c942203540330068032002803a0098d266f9805e13b80f2008403b00e80a2002403b00c80720024033002803a06281a66c4803100ec03a02c800a3ef80220a98ff100ec022006818a6c48055002c0220198436021800a41e801642083ca3f7400b00e87a60198436021882e02b805a3ff850a002879231f835605a873a2478aa20179b7204386aa28b8abe2a19081))) (q (packedGroup 3 0x5805e6318d1a32c800a1168b367618fc1005c0060348ade00b8cc9002c00200680062ce84fe6c18daa698801213583e20099a5e4414003000900e00684fe2ce800a0378025002c012000900e0068006697805e6b28f5213f9b0636b8cb21358e86128818601d8009003c00e25e802200380020069aca009801613f9b063608daa69898c60d94017006800e6b28026000900e3db98c63468cb23a28fc1003c022000801a035800e3d0900e3db847a6e1836e004400f0358022000801a6c18daa698800e01780426318045003c0d60089b0636b8cb22ba801a003802611294fe) (q (packedGroup 2 0x689a619b401b001800a0038b72000819206883e62d18a760cd82fe1944017001800a000819206883d6374400f0009a16001400b000800663889ce00180026389a8606481a22d180ca0a086ee0178c6200d8dd20b9807e0f38105000c022004800a376800e000802a00940030068002) (packedGroup 0 0x4800600d8002064800a068803e02e4007001800a0038b72005802e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19972 : (runProg 6 (evenMask 217) (s19972,get4 s19972 0) p19972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h8 h16 h63 h64 h78 h80 h87 h90 h94 h102 h124 h127
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xab:=zu 18 0 [19,22,26] (by decide)
  have Xac:=zu 21 0 [23,17,53] (by decide)
  have Xae:=zs 19 (by decide)
  have Xaf:=zl 6 1 [7,4,2,14,22] (by decide)
  have Xag:=zl 18 0 [19,16,22,2,50] (by decide)
  have Xai:=zu 19 0 [18,17,51] (by decide)
  have Xaj:=zl 3 1 [2,1,7,11,19] (by decide)
  have Xal:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Xan:=zu 18 1 [19,26,50] (by decide)
  have Xao:=zu 22 0 [23,18,54] (by decide)
  have Xaq:=zu 19 0 [18,27,51] (by decide)
  have Xar:=zl 3 1 [1,7,11,19,35] (by decide)
  have Xas:=zu 19 1 [17,23,51] (by decide)
  have Xav:=zl 18 1 [19,16,22,26,50] (by decide)
  have Xaw:=zu 22 0 [20,18,54] (by decide)
  have Xax:=zu 19 0 [17,27,3] (by decide)
  have Xay:=zl 14 0 [15,10,6,30,46] (by decide)
  have Xaz:=zl 19 1 [18,17,23,27,3] (by decide)
  have XaA:=zu 21 0 [20,17,29] (by decide)
  have XaB:=zu 21 0 [23,29,53] (by decide)
  have XaD:=zu 19 0 [18,17,23] (by decide)
  have XaE:=zu 19 1 [18,17,23] (by decide)
  have XaF:=zu 20 0 [21,22,28] (by decide)
  have XaH:=zl 18 0 [19,16,26,2,50] (by decide)
  have XaI:=zu 22 0 [23,20,6] (by decide)
  have XaJ:=zl 11 0 [10,9,15,27,43] (by decide)
  have XaK:=zu 19 0 [18,23,3] (by decide)
  have XaL:=zl 3 1 [2,1,7,11,35] (by decide)
  have XaM:=zu 19 1 [18,23,3] (by decide)
  have XaO:=zl 20 1 [21,22,16,28,4] (by decide)
  have XaP:=zu 22 0 [23,6,54] (by decide)
  have XaQ:=zl 2 1 [3,6,10,18,34] (by decide)
  have XaR:=zu 19 0 [18,3,51] (by decide)
  have XaU:=zu 21 0 [20,23,17] (by decide)
  have XaV:=zl 18 1 [19,16,22,2,50] (by decide)
  have XaW:=zu 3 0 [11,19,35] (by decide)
  have XaX:=zu 19 0 [17,27,51] (by decide)
  have XaY:=zu 6 0 [14,22,38] (by decide)
  have XaZ:=zu 21 0 [20,17,53] (by decide)
  have Xba:=zu 21 0 [17,29,53] (by decide)
  have Xbc:=zu 19 0 [18,17,27] (by decide)
  have Xbd:=zl 6 1 [7,4,14,22,38] (by decide)
  have Xbg:=zl 18 0 [16,22,26,2,50] (by decide)
  have Xbi:=zl 11 0 [10,9,3,27,43] (by decide)
  have Xbj:=zu 19 0 [18,23,51] (by decide)
  have Xbk:=zu 19 1 [17,23,27] (by decide)
  have Xbm:=zu 22 0 [20,18,30] (by decide)
  have Xbn:=zs 3 (by decide)
  have Xbo:=zu 19 0 [17,23,3] (by decide)
  have Xbp:=zs 6 (by decide)
  have Xbq:=zl 14 0 [15,12,10,30,46] (by decide)
  have Xbs:=zu 21 0 [20,23,29] (by decide)
  have Xbu:=zl 18 1 [19,16,26,2,50] (by decide)
  have Xbv:=zl 3 0 [2,1,7,19,35] (by decide)
  have Xbw:=zu 19 0 [17,3,51] (by decide)
  have Xbx:=zl 6 0 [7,4,2,22,38] (by decide)
  have Xby:=zl 19 1 [18,17,27,3,51] (by decide)
  have Xbz:=zl 17 1 [16,19,21,1,49] (by decide)
  have XbA:=zu 21 0 [20,29,53] (by decide)
  have XbB:=zu 19 0 [18,17,3] (by decide)
  have XbC:=zu 19 1 [18,17,51] (by decide)
  have XbE:=zl 20 0 [21,22,16,4,52] (by decide)
  have XbF:=zu 18 1 [19,26,2] (by decide)
  have XbG:=zl 11 0 [10,15,3,27,43] (by decide)
  have XbH:=zl 3 1 [2,1,11,19,35] (by decide)
  have XbI:=zu 19 1 [17,23,3] (by decide)
  have XbK:=zl 20 1 [21,22,16,4,52] (by decide)
  have XbL:=zu 22 0 [20,18,6] (by decide)
  have XbM:=zu 19 0 [17,23,51] (by decide)
  have XbN:=zl 14 0 [15,12,6,30,46] (by decide)
  have XbO:=zu 19 1 [17,3,51] (by decide)
  have XbP:=zs 17 (by decide)
  have XbQ:=zu 21 0 [20,23,53] (by decide)
  have XbS:=zl 18 1 [16,22,26,2,50] (by decide)
  have XbT:=zl 3 0 [2,1,11,19,35] (by decide)
  have XbU:=zu 19 0 [23,3,51] (by decide)
  have XbV:=zu 21 0 [23,17,29] (by decide)
  have XbW:=zu 9 1 [11,13,25] (by decide)
  have XbX:=zu 35 0 [34,33,3] (by decide)
  have XbY:=zu 27 0 [26,31,59] (by decide)
  have XbZ:=zu 47 1 [43,39,63] (by decide)
  have Xca:=zl 35 1 [34,39,43,51,3] (by decide)
  have Xcb:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Xcd:=zu 31 1 [30,27,23] (by decide)
  have Xce:=zl 38 0 [39,36,46,54,6] (by decide)
  have Xcf:=zu 23 1 [19,31,55] (by decide)
  have Xch:=zl 33 0 [32,35,37,49,1] (by decide)
  have Xci:=zu 39 1 [38,37,35] (by decide)
  have Xcj:=zl 43 1 [41,47,35,59,11] (by decide)
  have Xck:=zu 30 0 [31,22,62] (by decide)
  have Xcl:=zu 35 0 [33,39,3] (by decide)
  have Xcm:=zl 41 0 [40,43,33,57,9] (by decide)
  have Xcn:=zu 27 0 [31,19,11] (by decide)
  have Xco:=zl 47 1 [46,45,39,63,15] (by decide)
  have Xcr:=zu 12 1 [13,28,44] (by decide)
  have Xcs:=zl 31 1 [30,29,27,23,15] (by decide)
  have Xct:=zl 23 1 [22,21,31,7,55] (by decide)
  have Xcv:=zl 26 1 [27,24,30,18,10] (by decide)
  have Xcw:=zu 30 0 [28,26,62] (by decide)
  have Xcx:=zl 30 1 [28,26,22,14,62] (by decide)
  have Xcy:=zc 2 (by decide)
  have Xcz:=zu 23 0 [22,21,55] (by decide)
  have XcB:=zl 31 1 [29,27,23,15,63] (by decide)
  have XcC:=zl 38 1 [39,34,46,54,6] (by decide)
  have XcD:=zu 29 0 [31,21,61] (by decide)
  have XcF:=zu 39 1 [35,47,55] (by decide)
  have XcG:=zu 25 1 [27,9,57] (by decide)
  have XcI:=zl 26 1 [27,30,18,10,58] (by decide)
  have XcJ:=zl 47 0 [46,45,43,39,63] (by decide)
  have XcK:=zu 30 0 [26,22,14] (by decide)
  have XcL:=zl 35 1 [34,33,39,43,51] (by decide)
  have XcN:=zl 31 0 [30,29,27,23,63] (by decide)
  have XcP:=zu 39 0 [38,35,55] (by decide)
  have XcR:=zu 26 0 [27,24,18] (by decide)
  have XcS:=zu 30 0 [31,26,14] (by decide)
  have XcT:=zl 41 0 [40,43,45,33,57] (by decide)
  have XcU:=zu 27 0 [26,19,11] (by decide)
  have XcV:=zl 47 1 [46,45,43,39,63] (by decide)
  have XcW:=zl 35 1 [33,39,43,51,3] (by decide)
  have XcY:=zl 38 0 [39,34,46,54,6] (by decide)
  have XcZ:=zl 23 1 [22,21,19,31,7] (by decide)
  have Xdb:=zu 39 1 [38,37,47] (by decide)
  have Xdc:=zl 26 0 [27,30,18,10,58] (by decide)
  have Xde:=zu 30 0 [31,14,62] (by decide)
  have Xdf:=zu 35 0 [33,51,3] (by decide)
  have Xdg:=zu 27 0 [31,19,59] (by decide)
  have Xdh:=zl 47 1 [46,43,39,63,15] (by decide)
  have Xdi:=zl 30 1 [31,28,26,14,62] (by decide)
  have Xdj:=zs 23 (by decide)
  have Xdm:=zl 38 1 [39,36,34,46,54] (by decide)
  have Xdo:=zu 29 0 [28,31,21] (by decide)
  have Xdp:=zu 39 1 [37,35,47] (by decide)
  have Xdq:=zu 25 1 [24,9,57] (by decide)
  have Xdr:=zl 26 1 [27,24,30,18,58] (by decide)
  have Xds:=zu 30 0 [28,22,14] (by decide)
  have Xdt:=zu 35 1 [33,43,3] (by decide)
  have Xdu:=zl 27 0 [26,25,31,19,59] (by decide)
  have Xdw:=zs 31 (by decide)
  have Xdx:=zu 23 0 [22,19,31] (by decide)
  have Xdy:=zl 28 0 [29,30,24,12,60] (by decide)
  have XdA:=zl 38 1 [36,34,46,54,6] (by decide)
  have XdC:=zs 9 (by decide)
  have XdE:=zu 25 1 [17,9,57] (by decide)
  have XdF:=zs 27 (by decide)
  have XdG:=zl 47 0 [46,45,43,39,15] (by decide)
  have XdH:=zu 30 0 [26,22,62] (by decide)
  have XdI:=zl 35 1 [34,33,39,43,3] (by decide)
  have XdJ:=zu 22 0 [20,30,6] (by decide)
  have XdL:=zl 31 0 [30,29,27,15,63] (by decide)
  have XdM:=zu 38 0 [39,54,6] (by decide)
  have XdN:=zu 23 0 [21,31,55] (by decide)
  have XdQ:=zu 39 0 [38,47,55] (by decide)
  have XdS:=zu 30 0 [31,28,22] (by decide)
  have XdT:=zu 26 0 [27,30,18] (by decide)
  have XdU:=zu 30 0 [31,26,62] (by decide)
  have XdV:=zu 35 0 [34,51,3] (by decide)
  have XdW:=zl 41 0 [40,43,45,33,9] (by decide)
  have XdX:=zu 27 0 [26,19,59] (by decide)
  have XdY:=zl 47 1 [46,45,43,39,15] (by decide)
  have XdZ:=zl 22 0 [23,20,30,6,54] (by decide)
  have Xeb:=zu 12 1 [13,14,44] (by decide)
  have Xec:=zu 31 1 [30,23,63] (by decide)
  have Xed:=zl 23 1 [22,21,19,31,55] (by decide)
  have Xef:=zu 39 1 [38,37,55] (by decide)
  have Xeh:=zu 26 1 [27,30,18] (by decide)
  have Xej:=zu 30 0 [28,26,22] (by decide)
  have Xek:=zu 35 0 [39,51,3] (by decide)
  have Xel:=zu 27 0 [31,11,59] (by decide)
  have Xem:=zl 30 1 [31,28,22,14,62] (by decide)
  have Xen:=zu 28 0 [29,30,20] (by decide)
  have Xeo:=zl 31 1 [30,29,27,15,63] (by decide)
  have Xep:=zl 38 1 [39,36,34,46,6] (by decide)
  have Xer:=zu 29 0 [28,31,61] (by decide)
  have Xes:=zl 33 1 [32,35,41,49,1] (by decide)
  have Xet:=zu 39 1 [37,35,55] (by decide)
  have Xeu:=zu 25 1 [27,17,9] (by decide)
  have Xew:=zu 30 0 [28,22,62] (by decide)
  have Xey:=zu 27 1 [26,25,31] (by decide)
  have XeA:=zu 31 0 [30,29,27] (by decide)
  have XeB:=zu 23 0 [22,31,55] (by decide)
  have XeC:=zl 28 0 [29,30,20,12,60] (by decide)
  have XeE:=zs 39 (by decide)
  have XeF:=zl 29 0 [28,25,21,13,61] (by decide)
  have XeH:=zu 27 0 [26,31,19] (by decide)
  have XeI:=zl 47 0 [46,45,43,63,15] (by decide)
  have XeJ:=zu 30 0 [26,14,62] (by decide)
  have XeK:=zl 35 1 [34,33,39,51,3] (by decide)
  have XeL:=zu 22 0 [20,30,54] (by decide)
  have XeN:=zs 12 (by decide)
  have XeO:=zl 31 0 [30,29,23,15,63] (by decide)
  have XeP:=zl 38 0 [39,36,34,46,54] (by decide)
  have XeQ:=zu 23 0 [19,31,55] (by decide)
  have XeR:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have XeS:=zs 33 (by decide)
  have XeT:=zu 39 0 [35,47,55] (by decide)
  have XeU:=zu 24 1 [25,26,56] (by decide)
  have XeV:=zu 30 0 [31,28,14] (by decide)
  have XeW:=zs 35 (by decide)
  have XeX:=zu 9 1 [13,25,41] (by decide)
  have XeY:=zu 30 0 [31,22,14] (by decide)
  have XeZ:=zu 35 0 [33,39,51] (by decide)
  have Xfa:=zl 41 0 [40,43,45,57,9] (by decide)
  have Xfb:=zu 27 0 [26,11,59] (by decide)
  have Xfc:=zl 47 1 [46,45,43,63,15] (by decide)
  have Xfe:=zl 27 1 [26,31,19,11,59] (by decide)
  have Xfg:=zu 31 1 [27,23,63] (by decide)
  have Xfh:=zl 23 1 [22,21,19,7,55] (by decide)
  have Xfj:=zu 25 1 [24,17,9] (by decide)
  have Xfm:=zu 30 0 [28,26,14] (by decide)
  have Xfn:=zu 27 0 [19,11,59] (by decide)
  have Xfo:=zu 37 1 [39,33,53] (by decide)
  have Xfp:=zu 23 0 [22,21,31] (by decide)
  have Xfq:=zu 28 0 [29,24,20] (by decide)
  have Xfr:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Xfs:=zl 38 1 [39,36,46,54,6] (by decide)
  have Xft:=zs 24 (by decide)
  have Xfv:=zu 29 0 [28,21,61] (by decide)
  have Xfx:=zu 39 1 [37,47,55] (by decide)
  have Xfy:=zl 26 1 [27,24,18,10,58] (by decide)
  have Xfz:=zs 47 (by decide)
  have XfA:=zu 30 0 [28,14,62] (by decide)
  have XfB:=zu 35 1 [39,43,51] (by decide)
  have XfD:=zu 27 1 [26,25,19] (by decide)
  have XfE:=zu 31 0 [29,27,23] (by decide)
  have XfF:=zl 37 1 [36,39,33,45,53] (by decide)
  have XfG:=zu 23 0 [21,19,31] (by decide)
  have XfK:=zu 39 0 [38,35,47] (by decide)
  have XfL:=zs 30 (by decide)
  have XfN:=zl 25 1 [24,27,29,17,57] (by decide)
  have XfO:=zu 27 0 [26,31,11] (by decide)
  have XfP:=zl 47 0 [46,43,39,63,15] (by decide)
  have XfQ:=zu 30 0 [22,14,62] (by decide)
  have XfR:=zu 22 0 [20,6,54] (by decide)
  have XfT:=zu 27 1 [25,31,19] (by decide)
  have XfU:=zl 31 0 [30,27,23,15,63] (by decide)
  have XfV:=zs 43 (by decide)
  have XfW:=zu 30 0 [31,28,62] (by decide)
  have XfX:=zu 26 0 [27,24,30] (by decide)
  have XfZ:=zu 30 0 [31,26,22] (by decide)
  have Xga:=zc 4 (by decide)
  have Xgb:=zu 41 0 [33,57,9] (by decide)
  have Xgd:=zu 30 1 [31,28,26] (by decide)
  have Xge:=zc 3 (by decide)
  have Xgf:=zu 22 0 [18,6,54] (by decide)
  have Xgg:=zu 3 1 [2,11,19] (by decide)
  have Xgh:=zu 27 1 [25,31,11] (by decide)
  have Xgj:=zu 19 0 [27,3,51] (by decide)
  have Xgk:=zl 28 1 [29,30,24,20,12] (by decide)
  have Xgl:=zl 14 1 [15,12,6,30,46] (by decide)
  have Xgm:=zs 20 (by decide)
  have Xgn:=zu 25 1 [24,27,17] (by decide)
  have Xgp:=zl 26 0 [27,24,18,10,58] (by decide)
  have Xgq:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Xgr:=zs 10 (by decide)
  have Xgs:=zu 22 0 [23,20,18] (by decide)
  have Xgt:=zu 11 0 [9,3,27] (by decide)
  have Xgu:=zl 30 1 [31,28,26,22,62] (by decide)
  have Xgv:=zu 37 1 [36,39,5] (by decide)
  have Xgw:=zl 22 0 [20,18,30,6,54] (by decide)
  have Xgx:=zs 28 (by decide)
  have Xgy:=zu 19 1 [18,23,27] (by decide)
  have Xgz:=zu 38 1 [36,34,6] (by decide)
  have XgB:=zl 28 1 [29,24,20,12,60] (by decide)
  have XgC:=zu 33 1 [35,41,49] (by decide)
  have XgD:=zl 20 0 [22,16,28,4,52] (by decide)
  have XgE:=zu 39 1 [38,47,55] (by decide)
  have XgF:=zu 25 1 [24,17,57] (by decide)
  have XgI:=zu 35 1 [33,39,51] (by decide)
  have XgJ:=zl 41 1 [40,43,45,57,9] (by decide)
  have XgK:=zl 27 0 [26,25,31,19,11] (by decide)
  have XgL:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have XgM:=zl 11 1 [10,9,15,3,27] (by decide)
  have XgN:=zu 37 1 [39,33,5] (by decide)
  have XgP:=zu 28 0 [30,24,20] (by decide)
  have XgQ:=zl 13 1 [12,15,9,29,45] (by decide)
  have XgR:=zl 24 0 [25,26,28,16,8] (by decide)
  have XgT:=zl 8 1 [9,10,12,24,40] (by decide)
  have XgU:=zl 20 1 [21,16,28,4,52] (by decide)
  have XgV:=zc 11 (by decide)
  have XgY:=zu 3 0 [1,11,35] (by decide)
  have XgZ:=zu 27 1 [26,25,11] (by decide)
  have Xha:=zl 11 1 [10,15,3,27,43] (by decide)
  have Xhb:=zs 38 (by decide)
  have Xhc:=zu 23 0 [21,19,55] (by decide)
  have Xhe:=zu 6 0 [2,14,22] (by decide)
  have Xhf:=zu 28 1 [30,24,60] (by decide)
  have Xhh:=zu 24 1 [25,26,28] (by decide)
  have Xhj:=zl 9 0 [8,13,1,25,41] (by decide)
  have Xhk:=zu 30 0 [31,28,26] (by decide)
  have Xhl:=zl 17 0 [16,19,25,1,49] (by decide)
  have Xhn:=zl 25 1 [24,27,29,9,57] (by decide)
  have Xhr:=zu 9 1 [11,13,41] (by decide)
  have Xhs:=zu 18 0 [22,26,50] (by decide)
  have Xht:=zu 35 0 [34,39,51] (by decide)
  have Xhv:=zu 30 1 [31,28,14] (by decide)
  have Xhw:=zu 22 0 [30,6,54] (by decide)
  have Xhy:=zu 3 1 [2,11,35] (by decide)
  have Xhz:=zu 27 1 [25,19,11] (by decide)
  have XhB:=zu 31 1 [30,27,63] (by decide)
  have XhC:=zl 6 1 [7,4,2,22,38] (by decide)
  have XhD:=zl 28 1 [29,30,24,20,60] (by decide)
  have XhE:=zl 14 1 [15,10,6,30,46] (by decide)
  have XhF:=zl 33 0 [32,35,41,49,1] (by decide)
  have XhG:=zu 25 1 [24,27,9] (by decide)
  have XhJ:=zc 10 (by decide)
  have XhK:=zu 41 1 [33,57,9] (by decide)
  have XhM:=zu 37 1 [36,33,5] (by decide)
  have XhN:=zu 28 0 [29,30,24] (by decide)
  have XhP:=zl 31 1 [30,29,27,23,63] (by decide)
  have XhQ:=zl 23 1 [22,19,31,7,55] (by decide)
  have XhS:=zu 33 1 [37,41,49] (by decide)
  have XhX:=zu 18 1 [19,2,50] (by decide)
  have XhY:=zl 41 1 [40,45,33,57,9] (by decide)
  have XhZ:=zl 11 1 [10,9,15,3,43] (by decide)
  have Xia:=zu 37 1 [39,53,5] (by decide)
  have Xid:=zs 14 (by decide)
  have Xie:=zu 19 1 [17,27,3] (by decide)
  have Xif:=zl 24 0 [25,26,28,16,56] (by decide)
  have Xig:=zl 29 0 [28,31,25,21,13] (by decide)
  have Xij:=zs 2 (by decide)
  have Xim:=zu 27 1 [26,31,11] (by decide)
  have Xin:=zl 11 1 [9,15,3,27,43] (by decide)
  have Xio:=zu 28 1 [30,20,12] (by decide)
  have Xip:=zu 14 1 [12,6,30] (by decide)
  have Xir:=zl 19 1 [18,17,23,3,51] (by decide)
  have Xis:=zu 24 1 [25,26,8] (by decide)
  have Xit:=zl 9 0 [11,13,1,25,41] (by decide)
  have Xiu:=zu 17 1 [19,25,49] (by decide)
  have Xix:=zl 25 1 [24,29,17,9,57] (by decide)
  have XiB:=zu 9 1 [11,25,41] (by decide)
  have XiC:=zl 18 0 [19,16,22,26,2] (by decide)
  have XiD:=zl 10 1 [11,8,14,2,26] (by decide)
  have XiE:=zu 30 1 [31,26,14] (by decide)
  have XiF:=zu 36 1 [37,38,44] (by decide)
  have XiH:=zu 3 1 [2,19,35] (by decide)
  have XiI:=zu 27 1 [31,19,11] (by decide)
  have XiJ:=zu 19 1 [18,17,3] (by decide)
  have XiK:=zl 38 0 [36,34,46,54,6] (by decide)
  have XiL:=zl 28 1 [29,30,24,12,60] (by decide)
  have XiM:=zl 14 1 [12,10,6,30,46] (by decide)
  have XiN:=zl 33 0 [32,37,41,49,1] (by decide)
  have XiO:=zu 20 0 [21,4,52] (by decide)
  have XiP:=zu 25 1 [24,27,57] (by decide)
  have XiQ:=zu 22 0 [23,20,54] (by decide)
  have XiR:=zl 41 1 [40,43,45,33,57] (by decide)
  have XiT:=zu 37 1 [36,53,5] (by decide)
  have XiU:=zu 23 0 [22,21,19] (by decide)
  have XiW:=zl 3 1 [2,1,7,19,35] (by decide)
  have XiZ:=zl 23 1 [21,19,31,7,55] (by decide)
  have Xjc:=zl 20 1 [21,22,16,28,52] (by decide)
  have Xjd:=zl 26 1 [27,24,30,10,58] (by decide)
  have Xjg:=zu 18 1 [26,2,50] (by decide)
  have Xjh:=zu 35 1 [33,51,3] (by decide)
  have Xji:=zl 11 1 [10,9,15,27,43] (by decide)
  have Xjj:=zu 37 1 [33,53,5] (by decide)
  have Xjm:=zu 19 1 [17,27,51] (by decide)
  have Xjn:=zl 24 0 [25,26,16,8,56] (by decide)
  have Xjp:=zl 9 0 [8,11,13,1,25] (by decide)
  have Xjr:=zl 25 1 [24,27,29,17,9] (by decide)
  have Xjv:=zu 27 1 [26,19,11] (by decide)
  have Xjw:=zu 28 1 [30,20,60] (by decide)
  have Xjy:=zl 14 1 [15,12,10,6,46] (by decide)
  have XjA:=zu 9 1 [8,11,13] (by decide)
  have XjC:=zl 25 1 [27,29,17,9,57] (by decide)
  have XjE:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have XjF:=zl 26 0 [27,24,30,10,58] (by decide)
  have XjH:=zl 18 0 [19,16,22,26,50] (by decide)
  have XjI:=zl 21 0 [20,23,17,5,53] (by decide)
  have XjK:=zs 11 (by decide)
  have XjL:=zu 30 1 [28,26,14] (by decide)
  have XjM:=zu 36 1 [37,44,52] (by decide)
  have XjN:=zl 22 0 [23,18,30,6,54] (by decide)
  have XjO:=zu 3 1 [11,19,35] (by decide)
  have XjP:=zu 12 1 [13,8,44] (by decide)
  have XjQ:=zu 38 1 [39,54,6] (by decide)
  have XjS:=zl 28 1 [29,30,20,12,60] (by decide)
  have XjT:=zu 33 1 [35,37,41] (by decide)
  have XjU:=zu 39 1 [38,35,47] (by decide)
  have XjW:=zu 26 1 [24,30,58] (by decide)
  have XjY:=zl 35 0 [34,39,43,51,3] (by decide)
  have XjZ:=zu 22 0 [23,18,6] (by decide)
  have Xka:=zl 41 1 [40,43,45,33,9] (by decide)
  have Xkd:=zl 30 1 [31,26,22,14,62] (by decide)
  have Xke:=zu 19 0 [18,27,3] (by decide)
  have Xkg:=zc 5 (by decide)
  have Xkh:=zu 13 1 [12,9,5] (by decide)
  have Xki:=zl 31 1 [30,29,23,15,63] (by decide)
  have Xkk:=zu 25 1 [27,17,57] (by decide)
  have Xko:=zl 18 1 [19,16,22,26,2] (by decide)
  have Xkp:=zu 3 0 [2,11,35] (by decide)
  have Xkr:=zl 11 1 [10,9,3,27,43] (by decide)
  have Xks:=zu 6 0 [4,14,22] (by decide)
  have Xkt:=zu 28 1 [30,24,20] (by decide)
  have Xku:=zl 24 0 [25,28,16,8,56] (by decide)
  have Xkw:=zl 9 0 [8,11,1,25,41] (by decide)
  have Xky:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have XkA:=zl 35 1 [34,33,43,51,3] (by decide)
  have XkD:=zl 38 0 [39,36,34,46,6] (by decide)
  have XkE:=zl 23 0 [22,21,19,7,55] (by decide)
  have XkF:=zu 6 1 [2,14,38] (by decide)
  have XkG:=zu 28 1 [24,20,12] (by decide)
  have XkH:=zl 14 1 [15,12,10,30,46] (by decide)
  have XkI:=zu 33 0 [41,49,1] (by decide)
  have XkJ:=zl 19 1 [18,23,27,3,51] (by decide)
  have XkK:=zl 39 0 [38,37,35,55,7] (by decide)
  have XkL:=zl 24 1 [26,28,16,8,56] (by decide)
  have XkN:=zu 9 1 [8,13,25] (by decide)
  have XkO:=zs 18 (by decide)
  have XkP:=zu 35 0 [34,33,51] (by decide)
  have XkQ:=zs 41 (by decide)
  have XkR:=zs 26 (by decide)
  have XkT:=zl 20 1 [22,16,28,4,52] (by decide)
  have XkW:=zl 7 1 [6,5,3,15,23] (by decide)
  have XkX:=zu 19 1 [18,3,51] (by decide)
  have XkY:=zu 21 0 [20,23,5] (by decide)
  have XkZ:=zu 21 0 [17,5,53] (by decide)
  have Xla:=zl 5 0 [4,7,13,21,37] (by decide)
  have Xlc:=zu 3 1 [2,7,19] (by decide)
  have Xld:=zu 21 1 [20,17,53] (by decide)
  have Xle:=zu 11 0 [10,3,27] (by decide)
  have Xlf:=zl 17 0 [16,21,25,1,49] (by decide)
  have Xlg:=zl 21 1 [20,23,29,5,53] (by decide)
  have Xli:=zl 14 0 [12,10,6,30,46] (by decide)
  have Xlj:=zs 21 (by decide)
  have Xlk:=zu 21 0 [23,5,53] (by decide)
  have Xll:=zl 7 1 [6,5,3,15,39] (by decide)
  have Xln:=zu 21 0 [29,5,53] (by decide)
  have Xlo:=zl 5 0 [4,1,13,21,37] (by decide)
  have Xlp:=zu 19 1 [23,27,3] (by decide)
  have Xlr:=zu 21 0 [20,29,5] (by decide)
  have Xls:=zu 3 1 [2,7,35] (by decide)
  have Xlt:=zu 21 1 [23,17,53] (by decide)
  have Xlu:=zu 19 0 [23,27,51] (by decide)
  have Xlv:=zl 11 0 [10,9,15,3,43] (by decide)
  have Xlw:=zl 19 1 [18,17,23,27,51] (by decide)
  have Xlx:=zu 17 1 [19,21,25] (by decide)
  have Xly:=zu 21 0 [23,17,5] (by decide)
  have Xlz:=zl 21 1 [20,17,29,5,53] (by decide)
  have XlA:=zu 7 1 [6,3,23] (by decide)
  have XlB:=zl 14 0 [15,12,10,6,46] (by decide)
  have XlD:=zu 21 0 [17,29,5] (by decide)
  have XlE:=zl 5 0 [4,7,1,13,21] (by decide)
  have XlF:=zl 7 1 [6,5,15,23,39] (by decide)
  have XlH:=zu 21 1 [20,23,17] (by decide)
  have XlI:=zl 5 0 [7,1,13,21,37] (by decide)
  have XlJ:=zu 19 1 [23,27,51] (by decide)
  have XlK:=zl 17 0 [16,19,21,25,49] (by decide)
  have XlL:=zu 3 1 [7,19,35] (by decide)
  have XlM:=zl 21 1 [20,23,17,29,5] (by decide)
  have XlN:=zu 6 1 [7,2,38] (by decide)
  have XlO:=zu 19 0 [18,23,27] (by decide)
  have XlP:=zl 21 1 [23,17,29,5,53] (by decide)
  have XlQ:=zu 7 1 [6,23,39] (by decide)
  have XlR:=zu 19 1 [18,23,51] (by decide)
  have XlS:=zl 5 0 [4,7,1,21,37] (by decide)
  have XlT:=zu 19 0 [17,23,27] (by decide)
  have XlU:=zl 7 1 [5,3,15,23,39] (by decide)
  have XlV:=zu 21 0 [20,17,5] (by decide)
  have XlW:=zu 21 1 [20,23,53] (by decide)
  have XlX:=zu 19 1 [27,3,51] (by decide)
  have XlY:=zl 17 0 [16,19,21,1,49] (by decide)
  have XlZ:=zu 21 0 [20,5,53] (by decide)
  have Xma:=zl 21 1 [20,23,17,29,53] (by decide)
  have Xmb:=zl 19 1 [17,23,27,3,51] (by decide)
  have Xmc:=zu 21 0 [23,29,5] (by decide)
  have Xme:=zu 7 1 [3,23,39] (by decide)
  have Xmf:=zu 19 1 [18,27,51] (by decide)
  have Xmg:=zp true [7,28,31] [] 0 0 (by decide)
  have Xmh:=zp true [11,35,61] [] 0 0 (by decide)
  have Xmj:=zp true [22,26,31] [] 0 0 (by decide)
  have Xmk:=zl 54 1 [55,52,62,38,22] (by decide)
  have Xml:=zp true [7,47] [32] 0 1 (by decide)
  have Xmn:=zp true [7,11,21] [] 0 0 (by decide)
  have Xmo:=zp true [7,35,47] [] 0 0 (by decide)
  have Xmp:=zp true [14,22,31] [] 0 0 (by decide)
  have Xmq:=zp false [3,15,53] [] 0 0 (by decide)
  have Xmr:=zl 51 0 [50,49,55,35,19] (by decide)
  have Xms:=zp true [7,14,28] [] 0 0 (by decide)
  have Xmt:=zp true [7,55,61] [] 0 0 (by decide)
  have Xmu:=zb 27 3 (by decide)
  have Xmv:=zp false [3,20,63] [] 0 0 (by decide)
  have Xmx:=zc 1 (by decide)
  have Xmy:=zp false [15,20,33] [] 0 0 (by decide)
  have Xmz:=zl 61 1 [60,57,53,45,29] (by decide)
  have XmA:=zp true [7,19,47] [] 0 0 (by decide)
  have XmC:=zu 53 1 [52,61,37] (by decide)
  have XmD:=zp false [15,23,63] [] 0 0 (by decide)
  have XmE:=zp true [31,47] [32] 0 1 (by decide)
  have XmF:=zp true [7,22,28] [] 0 0 (by decide)
  have XmG:=zp true [7,28,55] [] 0 0 (by decide)
  have XmH:=zp false [20,29,51] [] 0 0 (by decide)
  have XmJ:=zb 47 4 (by decide)
  have XmK:=zp true [22,28,31] [] 0 0 (by decide)
  have XmL:=zp false [6,29,51] [] 0 0 (by decide)
  have XmM:=zu 55 0 [54,53,51] (by decide)
  have XmN:=zp true [7,59] [32] 0 1 (by decide)
  have XmO:=zl 59 0 [58,57,63,51,27] (by decide)
  have XmP:=zp true [7,11,31] [] 0 0 (by decide)
  have XmQ:=zp true [14,26,31] [] 0 0 (by decide)
  have XmR:=zp false [15,17,63] [] 0 0 (by decide)
  have XmS:=zp true [14,41] [32] 0 1 (by decide)
  have XmT:=zp false [17,18,51] [] 0 0 (by decide)
  have XmU:=zp true [7,14,47] [] 0 0 (by decide)
  have XmV:=zp true [11,19,26] [] 0 0 (by decide)
  have XmW:=zp false [29,33,39] [] 0 0 (by decide)
  have XmX:=zb 29 1 (by decide)
  have XmY:=zp true [19,26,31] [] 0 0 (by decide)
  have XmZ:=zb 61 4 (by decide)
  have Xna:=zp true [28,31,59] [] 0 0 (by decide)
  have Xnb:=zp false [15,20,54] [] 0 0 (by decide)
  have Xnc:=zp false [17,23,63] [] 0 0 (by decide)
  have Xnd:=zl 62 0 [63,60,54,46,30] (by decide)
  have Xne:=zp true [7,21,22] [] 0 0 (by decide)
  have Xnf:=zp true [11,26,31] [] 0 0 (by decide)
  have Xnh:=zb 38 0 (by decide)
  have Xni:=zu 53 1 [49,61,37] (by decide)
  have Xnj:=zp false [15,24,39] [] 0 0 (by decide)
  have Xnk:=zp true [35,59] [32] 0 1 (by decide)
  have Xnl:=zp true [7,22,47] [] 0 0 (by decide)
  have Xnm:=zp false [20,29,63] [] 0 0 (by decide)
  have Xnn:=zb 14 3 (by decide)
  have Xno:=zp true [14,19,26] [] 0 0 (by decide)
  have Xnp:=zp true [22,28,47] [] 0 0 (by decide)
  have Xnq:=zp true [11,21] [32] 0 1 (by decide)
  have Xnr:=zp false [15,39,51] [] 0 0 (by decide)
  have Xns:=zl 59 0 [57,63,51,43,27] (by decide)
  have Xnt:=zp true [7,11,47] [] 0 0 (by decide)
  have Xnu:=zp false [23,29,63] [] 0 0 (by decide)
  have Xnv:=zp true [14,28,55] [] 0 0 (by decide)
  have Xnw:=zu 51 1 [55,35,19] (by decide)
  have Xnx:=zp false [15,18,30] [] 0 0 (by decide)
  have Xny:=zu 55 1 [53,51,23] (by decide)
  have Xnz:=zp false [17,20,29] [] 0 0 (by decide)
  have XnA:=zl 61 0 [60,63,57,45,29] (by decide)
  have XnB:=zp true [11,21,26] [] 0 0 (by decide)
  have XnC:=zb 31 0 (by decide)
  have XnD:=zp true [19,28,59] [] 0 0 (by decide)
  have XnE:=zp false [3,29,63] [] 0 0 (by decide)
  have XnF:=zb 62 2 (by decide)
  have XnG:=zp true [28,35,47] [] 0 0 (by decide)
  have XnH:=zp false [15,23,27] [] 0 0 (by decide)
  have XnI:=zs 57 (by decide)
  have XnJ:=zp false [17,29,39] [] 0 0 (by decide)
  have XnK:=zu 63 1 [61,55,31] (by decide)
  have XnL:=zp true [7,21,35] [] 0 0 (by decide)
  have XnM:=zp true [11,28,31] [] 0 0 (by decide)
  have XnO:=zb 41 0 (by decide)
  have XnP:=zu 54 0 [55,62,22] (by decide)
  have XnQ:=zp false [15,27,53] [] 0 0 (by decide)
  have XnR:=zl 57 1 [56,59,61,49,41] (by decide)
  have XnS:=zp true [41,59] [32] 0 1 (by decide)
  have XnT:=zp true [7,26,28] [] 0 0 (by decide)
  have XnU:=zp true [7,31,59] [] 0 0 (by decide)
  have XnV:=zp false [20,39,63] [] 0 0 (by decide)
  have XnW:=zb 18 0 (by decide)
  have XnX:=zp true [14,21,28] [] 0 0 (by decide)
  have XnY:=zp false [3,15,29] [] 0 0 (by decide)
  have XnZ:=zu 51 0 [55,59,19] (by decide)
  have Xoa:=zb 51 4 (by decide)
  have Xob:=zp true [11,47] [32] 0 1 (by decide)
  have Xoc:=zp false [15,53,57] [] 0 0 (by decide)
  have Xod:=zp true [7,14,19] [] 0 0 (by decide)
  have Xoe:=zp true [7,47,55] [] 0 0 (by decide)
  have Xof:=zp true [14,35,47] [] 0 0 (by decide)
  have Xog:=zp false [3,18,51] [] 0 0 (by decide)
  have Xoh:=zl 51 1 [49,55,59,35,19] (by decide)
  have Xoi:=zc 8 (by decide)
  have Xoj:=zu 55 1 [51,63,23] (by decide)
  have Xok:=zp false [17,20,53] [] 0 0 (by decide)
  have Xol:=zu 61 1 [63,57,53] (by decide)
  have Xom:=zp true [11,21,59] [] 0 0 (by decide)
  have Xon:=zp false [51,53,63] [] 0 0 (by decide)
  have Xoo:=zb 31 5 (by decide)
  have Xop:=zu 57 0 [59,49,41] (by decide)
  have Xoq:=zp true [28,47] [32] 0 1 (by decide)
  have Xor:=zp false [17,29,63] [] 0 0 (by decide)
  have Xos:=zl 63 1 [62,61,59,55,31] (by decide)
  have Xot:=zp true [7,21,55] [] 0 0 (by decide)
  have Xou:=zp true [11,28,61] [] 0 0 (by decide)
  have Xow:=zb 42 0 (by decide)
  have Xox:=zp true [21,28,35] [] 0 0 (by decide)
  have Xoy:=zp false [15,29,39] [] 0 0 (by decide)
  have Xoz:=zb 3 5 (by decide)
  have XoA:=zp true [7,26,47] [] 0 0 (by decide)
  have XoB:=zp false [20,27,63] [] 0 0 (by decide)
  have XoC:=zb 11 0 (by decide)
  have XoD:=zb 47 0 (by decide)
  have XoE:=zl 54 1 [55,50,62,38,22] (by decide)
  have XoF:=zp false [15,29,63] [] 0 0 (by decide)
  have XoG:=zp true [7,11,22] [] 0 0 (by decide)
  have XoH:=zp true [7,35,55] [] 0 0 (by decide)
  have XoI:=zl 51 0 [50,49,59,35,19] (by decide)
  have XoJ:=zb 55 0 (by decide)
  have XoK:=zp false [15,17,53] [] 0 0 (by decide)
  have XoL:=zu 55 1 [54,53,23] (by decide)
  have XoM:=zp true [11,61] [32] 0 1 (by decide)
  have XoN:=zp true [7,14,31] [] 0 0 (by decide)
  have XoO:=zp true [7,59,61] [] 0 0 (by decide)
  have XoP:=zb 28 0 (by decide)
  have XoR:=zp false [15,20,39] [] 0 0 (by decide)
  have XoS:=zl 55 1 [53,51,63,39,23] (by decide)
  have XoT:=zl 61 1 [63,57,53,45,29] (by decide)
  have XoU:=zp true [11,22,35] [] 0 0 (by decide)
  have XoW:=zp true [19,47,61] [] 0 0 (by decide)
  have XoX:=zu 53 1 [55,49,61] (by decide)
  have XoY:=zp true [7,21] [32] 0 1 (by decide)
  have XoZ:=zp true [35,41,47] [] 0 0 (by decide)
  have Xpa:=zp true [31,59] [32] 0 1 (by decide)
  have Xpb:=zp true [7,22,31] [] 0 0 (by decide)
  have Xpc:=zp true [7,28,59] [] 0 0 (by decide)
  have Xpd:=zp false [20,29,53] [] 0 0 (by decide)
  have Xpe:=zb 14 0 (by decide)
  have Xpf:=zp true [11,55,61] [] 0 0 (by decide)
  have Xph:=zp true [22,28,35] [] 0 0 (by decide)
  have Xpi:=zu 55 0 [54,53,39] (by decide)
  have Xpj:=zp false [15,30,63] [] 0 0 (by decide)
  have Xpk:=zl 59 0 [58,57,63,43,27] (by decide)
  have Xpl:=zp true [7,11,35] [] 0 0 (by decide)
  have Xpm:=zp true [7,38,55] [] 0 0 (by decide)
  have Xpn:=zp false [23,29,53] [] 0 0 (by decide)
  have Xpo:=zb 22 3 (by decide)
  have Xpp:=zu 51 1 [50,55,19] (by decide)
  have Xpq:=zp false [15,18,20] [] 0 0 (by decide)
  have Xpr:=zu 55 1 [54,63,23] (by decide)
  have Xps:=zp true [14,61] [32] 0 1 (by decide)
  have Xpt:=zs 61 (by decide)
  have Xpu:=zp true [7,14,55] [] 0 0 (by decide)
  have Xpv:=zp true [11,19,31] [] 0 0 (by decide)
  have Xpw:=zp false [29,33,51] [] 0 0 (by decide)
  have Xpx:=zb 29 2 (by decide)
  have Xpy:=zp true [19,26,59] [] 0 0 (by decide)
  have Xpz:=zp false [3,29,33] [] 0 0 (by decide)
  have XpA:=zb 62 0 (by decide)
  have XpB:=zp true [28,31,61] [] 0 0 (by decide)
  have XpC:=zp false [15,20,57] [] 0 0 (by decide)
  have XpD:=zl 62 0 [63,58,54,46,30] (by decide)
  have XpE:=zp true [7,21,26] [] 0 0 (by decide)
  have XpG:=zb 38 2 (by decide)
  have XpH:=zp true [21,22,26] [] 0 0 (by decide)
  have XpI:=zl 53 1 [52,55,49,61,21] (by decide)
  have XpJ:=zp true [7,22,55] [] 0 0 (by decide)
  have XpK:=zp false [20,30,53] [] 0 0 (by decide)
  have XpL:=zb 14 4 (by decide)
  have XpM:=zu 55 0 [53,51,39] (by decide)
  have XpN:=zp true [11,22] [32] 0 1 (by decide)
  have XpO:=zp false [15,51,53] [] 0 0 (by decide)
  have XpP:=zp true [7,11,55] [] 0 0 (by decide)
  have XpQ:=zp true [14,31,35] [] 0 0 (by decide)
  have XpR:=zl 51 1 [50,49,55,59,35] (by decide)
  have XpS:=zb 59 0 (by decide)
  have XpT:=zp false [15,18,53] [] 0 0 (by decide)
  have XpU:=zp false [17,20,30] [] 0 0 (by decide)
  have XpV:=zp true [11,21,28] [] 0 0 (by decide)
  have XpW:=zp false [29,54,63] [] 0 0 (by decide)
  have XpX:=zp true [19,28,61] [] 0 0 (by decide)
  have XpY:=zb 62 3 (by decide)
  have XpZ:=zp false [15,23,29] [] 0 0 (by decide)
  have Xqa:=zp true [28,35] [32] 0 1 (by decide)
  have Xqb:=zu 63 1 [61,47,31] (by decide)
  have Xqc:=zp true [7,21,38] [] 0 0 (by decide)
  have Xqd:=zp true [11,28,35] [] 0 0 (by decide)
  have Xqf:=zb 41 1 (by decide)
  have Xqg:=zp true [7,31] [32] 0 1 (by decide)
  have Xqh:=zp false [15,27,63] [] 0 0 (by decide)
  have Xqi:=zp false [20,23,29] [] 0 0 (by decide)
  have Xqj:=zp true [7,31,61] [] 0 0 (by decide)
  have Xqk:=zb 18 1 (by decide)
  have Xql:=zp true [14,21,59] [] 0 0 (by decide)
  have Xqm:=zu 51 0 [55,35,19] (by decide)
  have Xqn:=zp false [15,17,29] [] 0 0 (by decide)
  have Xqo:=zl 55 0 [54,53,51,63,23] (by decide)
  have Xqp:=zp true [11,55] [32] 0 1 (by decide)
  have Xqq:=zp false [15,53,63] [] 0 0 (by decide)
  have Xqr:=zp true [7,14,21] [] 0 0 (by decide)
  have Xqs:=zp true [7,47,59] [] 0 0 (by decide)
  have Xqt:=zb 26 0 (by decide)
  have Xqu:=zp true [14,35,55] [] 0 0 (by decide)
  have Xqv:=zb 59 4 (by decide)
  have Xqw:=zp true [26,35,47] [] 0 0 (by decide)
  have Xqx:=zp false [15,20,27] [] 0 0 (by decide)
  have Xqy:=zu 55 1 [63,39,23] (by decide)
  have Xqz:=zp true [21,59] [32] 0 1 (by decide)
  have XqA:=zp false [17,20,63] [] 0 0 (by decide)
  have XqB:=zl 61 1 [60,63,57,53,45] (by decide)
  have XqC:=zp true [7,19,35] [] 0 0 (by decide)
  have XqD:=zp true [11,21,61] [] 0 0 (by decide)
  have XqE:=zp false [53,57,63] [] 0 0 (by decide)
  have XqF:=zu 53 0 [55,61,21] (by decide)
  have XqG:=zp true [28,47,55] [] 0 0 (by decide)
  have XqH:=zp false [15,23,53] [] 0 0 (by decide)
  have XqI:=zp true [28,55] [32] 0 1 (by decide)
  have XqJ:=zl 63 1 [62,61,59,47,31] (by decide)
  have XqK:=zp true [7,21,59] [] 0 0 (by decide)
  have XqL:=zp true [11,31,59] [] 0 0 (by decide)
  have XqN:=zb 42 2 (by decide)
  have XqO:=zp true [21,28,59] [] 0 0 (by decide)
  have XqP:=zu 54 1 [55,50,38] (by decide)
  have XqQ:=zp false [15,29,51] [] 0 0 (by decide)
  have XqR:=zp true [59,61] [32] 0 1 (by decide)
  have XqS:=zp false [20,23,53] [] 0 0 (by decide)
  have XqT:=zb 6 4 (by decide)
  have XqU:=zp true [7,28,41] [] 0 0 (by decide)
  have XqV:=zp false [20,29,30] [] 0 0 (by decide)
  have XqW:=zb 11 2 (by decide)
  have XqX:=zp true [11,41,47] [] 0 0 (by decide)
  have XqY:=zb 47 1 (by decide)
  have XqZ:=zp true [22,26,59] [] 0 0 (by decide)
  have Xra:=zp true [7,55] [32] 0 1 (by decide)
  have Xrb:=zu 59 0 [57,51,27] (by decide)
  have Xrc:=zp true [7,11,26] [] 0 0 (by decide)
  have Xrd:=zp true [7,35,59] [] 0 0 (by decide)
  have Xre:=zb 20 4 (by decide)
  have Xrf:=zp false [3,15,63] [] 0 0 (by decide)
  have Xrg:=zb 55 3 (by decide)
  have Xrh:=zu 55 1 [54,51,63] (by decide)
  have Xri:=zp false [17,18,23] [] 0 0 (by decide)
  have Xrj:=zp true [7,14,35] [] 0 0 (by decide)
  have Xrk:=zp true [11,14,21] [] 0 0 (by decide)
  have Xrl:=zp false [27,53,63] [] 0 0 (by decide)
  have Xrm:=zb 28 1 (by decide)
  have Xrn:=zb 61 1 (by decide)
  have Xro:=zp true [28,31,41] [] 0 0 (by decide)
  have Xrp:=zp false [15,20,51] [] 0 0 (by decide)
  have Xrq:=zp true [22,47] [32] 0 1 (by decide)
  have Xrr:=zp false [17,23,51] [] 0 0 (by decide)
  have Xrs:=zl 62 0 [63,60,58,54,46] (by decide)
  have Xrt:=zp true [7,19,59] [] 0 0 (by decide)
  have Xru:=zp true [11,22,41] [] 0 0 (by decide)
  have Xrw:=zb 33 5 (by decide)
  have Xrx:=zp true [7,28,61] [] 0 0 (by decide)
  have Xry:=zb 14 1 (by decide)
  have Xrz:=zp true [11,59,61] [] 0 0 (by decide)
  have XrA:=zl 50 1 [51,54,58,34,18] (by decide)
  have XrB:=zb 47 5 (by decide)
  have XrC:=zp true [7,61] [32] 0 1 (by decide)
  have XrD:=zp false [15,33,39] [] 0 0 (by decide)
  have XrE:=zp true [7,11,38] [] 0 0 (by decide)
  have XrF:=zp true [7,38,59] [] 0 0 (by decide)
  have XrG:=zp true [14,28,31] [] 0 0 (by decide)
  have XrH:=zu 51 1 [50,35,19] (by decide)
  have XrI:=zu 55 1 [54,39,23] (by decide)
  have XrJ:=zp false [17,20,23] [] 0 0 (by decide)
  have XrK:=zp true [7,14,59] [] 0 0 (by decide)
  have XrL:=zp true [11,19,59] [] 0 0 (by decide)
  have XrM:=zp false [3,29,39] [] 0 0 (by decide)
  have XrO:=zc 6 (by decide)
  have XrP:=zp false [15,20,63] [] 0 0 (by decide)
  have XrQ:=zp true [26,47] [32] 0 1 (by decide)
  have XrR:=zl 62 0 [60,58,54,46,30] (by decide)
  have XrS:=zp true [7,21,28] [] 0 0 (by decide)
  have XrT:=zp true [11,26,59] [] 0 0 (by decide)
  have XrV:=zb 38 3 (by decide)
  have XrW:=zp true [21,22,28] [] 0 0 (by decide)
  have XrX:=zs 54 (by decide)
  have XrY:=zp true [7,28] [16] 1 0 (by decide)
  have XrZ:=zp false [15,27,29] [] 0 0 (by decide)
  have Xsa:=zu 57 1 [61,49,25] (by decide)
  have Xsb:=zp true [41,47] [32] 0 1 (by decide)
  have Xsc:=zp false [18,30,63] [] 0 0 (by decide)
  have Xsd:=zp true [7,22,59] [] 0 0 (by decide)
  have Xse:=zp false [20,30,63] [] 0 0 (by decide)
  have Xsf:=zb 14 5 (by decide)
  have Xsg:=zp true [14,21,22] [] 0 0 (by decide)
  have Xsh:=zp false [3,15,20] [] 0 0 (by decide)
  have Xsi:=zu 55 0 [53,39,23] (by decide)
  have Xsj:=zp true [11,28] [32] 0 1 (by decide)
  have Xsk:=zp false [15,51,54] [] 0 0 (by decide)
  have Xsm:=zp true [7,11,59] [] 0 0 (by decide)
  have Xsn:=zp true [7,41,59] [] 0 0 (by decide)
  have Xso:=zp true [14,31,55] [] 0 0 (by decide)
  have Xsp:=zl 51 1 [50,49,55,59,19] (by decide)
  have Xsq:=zb 59 1 (by decide)
  have Xsr:=zp true [26,28,31] [] 0 0 (by decide)
  have Xss:=zp false [15,18,54] [] 0 0 (by decide)
  have Xst:=zu 55 1 [53,63,23] (by decide)
  have Xsu:=zp false [17,20,39] [] 0 0 (by decide)
  have Xsv:=zp true [7,19,26] [] 0 0 (by decide)
  have Xsw:=zp true [11,21,35] [] 0 0 (by decide)
  have Xsx:=zp false [33,53,63] [] 0 0 (by decide)
  have Xsy:=zb 31 2 (by decide)
  have Xsz:=zp false [3,53,63] [] 0 0 (by decide)
  have XsA:=zb 62 4 (by decide)
  have XsB:=zp true [28,35,59] [] 0 0 (by decide)
  have XsC:=zp true [28,41] [32] 0 1 (by decide)
  have XsD:=zp false [17,29,53] [] 0 0 (by decide)
  have XsE:=zu 63 1 [55,47,31] (by decide)
  have XsF:=zp true [11,28,41] [] 0 0 (by decide)
  have XsG:=zb 41 4 (by decide)
  have XsH:=zp true [21,26,59] [] 0 0 (by decide)
  have XsI:=zp true [7,35] [32] 0 1 (by decide)
  have XsJ:=zp false [15,29,30] [] 0 0 (by decide)
  have XsL:=zp false [20,51,63] [] 0 0 (by decide)
  have XsM:=zb 18 2 (by decide)
  have XsN:=zp true [14,22,26] [] 0 0 (by decide)
  have XsO:=zp false [3,15,39] [] 0 0 (by decide)
  have XsP:=zu 51 0 [59,35,19] (by decide)
  have XsQ:=zl 55 0 [54,51,63,39,23] (by decide)
  have XsR:=zp true [11,59] [32] 0 1 (by decide)
  have XsS:=zp false [15,54,57] [] 0 0 (by decide)
  have XsU:=zp true [7,14,22] [] 0 0 (by decide)
  have XsV:=zp true [7,47,61] [] 0 0 (by decide)
  have XsW:=zb 26 2 (by decide)
  have XsX:=zp true [14,35,59] [] 0 0 (by decide)
  have XsY:=zp false [15,20,29] [] 0 0 (by decide)
  have XsZ:=zl 55 1 [54,53,51,63,39] (by decide)
  have Xta:=zp true [22,28] [32] 0 1 (by decide)
  have Xtb:=zp false [17,23,27] [] 0 0 (by decide)
  have Xtc:=zl 61 1 [60,63,57,45,29] (by decide)
  have Xtd:=zp true [11,22,26] [] 0 0 (by decide)
  have Xte:=zb 33 0 (by decide)
  have Xtf:=zp true [7,14] [32] 0 1 (by decide)
  have Xtg:=zp true [28,59,61] [] 0 0 (by decide)
  have Xth:=zp true [28,61] [32] 0 1 (by decide)
  have Xti:=zl 63 1 [62,61,55,47,31] (by decide)
  have Xtj:=zp true [11,35,41] [] 0 0 (by decide)
  have Xtl:=zl 54 1 [55,52,50,62,38] (by decide)
  have Xtm:=zp false [15,29,53] [] 0 0 (by decide)
  have Xto:=zp true [7,11,14] [] 0 0 (by decide)
  have Xtp:=zp false [20,23,63] [] 0 0 (by decide)
  have Xtq:=zp true [7,26,59] [] 0 0 (by decide)
  have Xtr:=zp true [7,28,47] [] 0 0 (by decide)
  have Xts:=zp false [20,29,39] [] 0 0 (by decide)
  have Xtt:=zb 11 4 (by decide)
  have Xtv:=zb 47 2 (by decide)
  have Xtw:=zs 55 (by decide)
  have Xtx:=zp false [15,30,51] [] 0 0 (by decide)
  have Xty:=zl 59 0 [58,57,63,51,43] (by decide)
  have Xtz:=zp true [7,11,28] [] 0 0 (by decide)
  have XtA:=zp true [7,35,61] [] 0 0 (by decide)
  have XtB:=zp true [14,26,28] [] 0 0 (by decide)
  have XtC:=zc 9 (by decide)
  have XtD:=zp true [22,41,47] [] 0 0 (by decide)
  have XtE:=zp true [14,21] [32] 0 1 (by decide)
  have XtF:=zp true [7,14,41] [] 0 0 (by decide)
  have XtG:=zp false [29,30,53] [] 0 0 (by decide)
  have XtI:=zc 7 (by decide)
  have XtJ:=zp true [28,31,55] [] 0 0 (by decide)
  have XtK:=zp false [15,20,53] [] 0 0 (by decide)
  have XtL:=zp false [17,23,53] [] 0 0 (by decide)
  have XtM:=zl 62 0 [63,60,58,46,30] (by decide)
  have XtN:=zp true [11,22,61] [] 0 0 (by decide)
  have XtP:=zb 35 2 (by decide)
  have XtQ:=zu 53 1 [55,61,37] (by decide)
  have XtR:=zp true [7,22] [32] 0 1 (by decide)
  have XtS:=zp false [15,24,30] [] 0 0 (by decide)
  have XtT:=zu 57 1 [56,61,25] (by decide)
  have XtU:=zp true [35,41] [32] 0 1 (by decide)
  have XtV:=zp false [18,23,51] [] 0 0 (by decide)
  have XtW:=zp true [7,31,35] [] 0 0 (by decide)
  have XtX:=zb 14 2 (by decide)
  have XtY:=zs 51 (by decide)
  have XtZ:=zu 55 0 [54,51,39] (by decide)
  have Xua:=zp true [11,14] [32] 0 1 (by decide)
  have Xub:=zl 59 0 [58,63,51,43,27] (by decide)
  have Xuc:=zp true [7,11,41] [] 0 0 (by decide)
  have Xud:=zp true [7,38,61] [] 0 0 (by decide)
  have Xue:=zp true [14,28,35] [] 0 0 (by decide)
  have Xuf:=zu 51 1 [49,35,19] (by decide)
  have Xug:=zp false [15,18,29] [] 0 0 (by decide)
  have Xuh:=zl 61 0 [60,63,57,53,45] (by decide)
  have Xui:=zp true [7,14,61] [] 0 0 (by decide)
  have Xuj:=zp true [11,19,61] [] 0 0 (by decide)
  have Xuk:=zp false [29,53,63] [] 0 0 (by decide)
  have Xul:=zp false [3,29,51] [] 0 0 (by decide)
  have Xum:=zb 62 1 (by decide)
  have Xun:=zl 56 1 [57,58,60,40,24] (by decide)
  have Xuo:=zp false [17,29,30] [] 0 0 (by decide)
  have Xup:=zu 63 1 [61,55,47] (by decide)
  have Xuq:=zp true [7,21,31] [] 0 0 (by decide)
  have Xur:=zp true [11,26,61] [] 0 0 (by decide)
  have Xus:=zu 54 0 [55,62,38] (by decide)
  have Xut:=zp true [7,28] [32] 0 1 (by decide)
  have Xuu:=zp false [15,27,30] [] 0 0 (by decide)
  have Xuv:=zp true [41,55] [32] 0 1 (by decide)
  have Xuw:=zp true [7,22,61] [] 0 0 (by decide)
  have Xux:=zp true [7,31,55] [] 0 0 (by decide)
  have Xuy:=zp false [20,33,63] [] 0 0 (by decide)
  have Xuz:=zp true [14,21,26] [] 0 0 (by decide)
  have XuA:=zu 51 0 [55,59,35] (by decide)
  have XuB:=zp false [15,17,20] [] 0 0 (by decide)
  have XuC:=zp true [11,41] [32] 0 1 (by decide)
  have XuD:=zp false [15,51,63] [] 0 0 (by decide)
  have XuF:=zp true [7,11,61] [] 0 0 (by decide)
  have XuG:=zp true [14,35,41] [] 0 0 (by decide)
  have XuH:=zl 51 1 [50,55,59,35,19] (by decide)
  have XuI:=zb 59 2 (by decide)
  have XuJ:=zp true [26,31,59] [] 0 0 (by decide)
  have XuK:=zp false [15,20,23] [] 0 0 (by decide)
  have XuL:=zu 55 1 [53,39,23] (by decide)
  have XuM:=zp true [7,19,28] [] 0 0 (by decide)
  have XuN:=zp true [11,21,47] [] 0 0 (by decide)
  have XuO:=zb 31 4 (by decide)
  have XuP:=zp true [19,31,59] [] 0 0 (by decide)
  have XuQ:=zs 53 (by decide)
  have XuR:=zb 62 5 (by decide)
  have XuS:=zp false [15,23,39] [] 0 0 (by decide)
  have XuT:=zu 57 0 [59,61,41] (by decide)
  have XuU:=zl 63 1 [62,61,59,55,47] (by decide)
  have XuV:=zp true [11,28,47] [] 0 0 (by decide)
  have XuX:=zu 54 0 [62,38,22] (by decide)
  have XuY:=zp false [15,29,33] [] 0 0 (by decide)
  have Xva:=zp true [55,59] [32] 0 1 (by decide)
  have Xvb:=zb 3 4 (by decide)
  have Xvc:=zp false [20,53,63] [] 0 0 (by decide)
  have Xvd:=zb 18 3 (by decide)
  have Xve:=zp true [14,22,28] [] 0 0 (by decide)
  have Xvf:=zp false [3,15,51] [] 0 0 (by decide)
  have Xvg:=zp false [15,17,39] [] 0 0 (by decide)
  have Xvh:=zp false [15,54,63] [] 0 0 (by decide)
  have Xvi:=zp true [7,14,26] [] 0 0 (by decide)
  have Xvj:=zp true [7,55,59] [] 0 0 (by decide)
  have Xvk:=zc 0 (by decide)
  have Xvl:=zp false [15,20,30] [] 0 0 (by decide)
  have Xvm:=zl 55 1 [54,53,51,39,23] (by decide)
  have Xvn:=zp false [17,23,29] [] 0 0 (by decide)
  have Xvo:=zl 61 1 [60,63,53,45,29] (by decide)
  have Xvp:=zp true [11,22,28] [] 0 0 (by decide)
  have Xvr:=zb 33 1 (by decide)
  have Xvs:=zu 53 1 [52,55,37] (by decide)
  have Xvt:=zp false [17,53,63] [] 0 0 (by decide)
  have Xvu:=zl 63 1 [62,59,55,47,31] (by decide)
  have Xvv:=zp true [7,22,26] [] 0 0 (by decide)
  have Xvx:=zp true [22,26,28] [] 0 0 (by decide)
  have Xvy:=zl 54 1 [55,52,50,62,22] (by decide)
  have Xvz:=zp false [15,29,54] [] 0 0 (by decide)
  have XvB:=zp true [7,11,19] [] 0 0 (by decide)
  have XvC:=zp false [20,27,29] [] 0 0 (by decide)
  have XvD:=zp true [7,26,61] [] 0 0 (by decide)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (zi 0 0 (by decide))
  have u65 := (zi 0 1 (by decide))
  have u14 := (R u78 (zs 13 (by decide)) 78)
  have u26 := (R u90 (zs 25 (by decide)) 90)
  have u38 := (R u102 (zs 37 (by decide)) 102)
  have u43 := (zi 42 0 (by decide))
  have u107 := (zi 42 1 (by decide))
  have u45 := (zi 44 0 (by decide))
  have u109 := (zi 44 1 (by decide))
  have u110 := (R u109 (R u102 (R u78 (zu 45 1 [44,37,13] (by decide)) 78) 102) 109)
  have u47 := (R u63 (R u45 (R u43 (zu 46 0 [44,42,62] (by decide)) 43) 45) 63)
  have u49 := (zi 48 0 (by decide))
  have u113 := (zi 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have Xaa:=bk1.1.1.1.1.2.1
  have Xad:=bk1.2.1.1.2.1.2
  have Xah:=bk65.2.1.2.1.1
  have Xak:=bk1.1.2.2.2.2.1
  have Xam:=bk43.1.1.1.2.2.1
  have Xap:=bk65.2.1.1.1.2.2
  have Xat:=bk65.1.2.2.2.2.1
  have Xau:=bk1.1.2.1.1.2.1
  have XaC:=bk107.1.1.1.2.2.2
  have XaG:=bk43.1.1.1.1.1
  have XaN:=bk1.1.2.2.2.2.2
  have XaS:=bk1.2.2.1.2.2.2
  have XaT:=bk65.1.2.2.2.2.2
  have Xbb:=bk65.2.1.2.1.2.2
  have Xbe:=bk65.1.1.2.1.1
  have Xbf:=bk43.1.1.1.1.2.2
  have Xbh:=bk65.2.1.1.2.1.2
  have Xbl:=bk1.1.2.1.2.1.1
  have Xbr:=bk65.2.1.1.1.1
  have Xbt:=bk1.2.1.2.1.2.2
  have XbD:=bk1.1.2.2.2.1.2
  have XbJ:=bk65.1.2.2.2.1.2
  have XbR:=bk1.2.1.2.1.1
  have Xcc:=bk113.1.1.2.1.2.1
  have Xcg:=bk43.2.1.2.1.2.2
  have Xcp:=bk107.2.1.1.1.1
  have Xcq:=bk113.1.1.2.2.2.1
  have Xcu:=bk43.2.1.2.2.2.1
  have XcA:=bk49.1.2.1.2.2.2
  have XcE:=bk107.1.1.2.1.2.2
  have XcH:=bk45.1.2.1.2.2.1
  have XcM:=bk113.1.1.1.1.2.2
  have XcO:=bk65.2.1.2.2.1.2
  have XcQ:=bk107.1.1.2.2.2.1
  have XcX:=bk113.1.1.2.1.1
  have Xda:=bk43.2.1.2.1.2.1
  have Xdd:=bk45.2.2.1.1.2.1
  have Xdk:=bk107.1.2.2.2.1.1
  have Xdl:=bk113.1.2.1.1.2.2
  have Xdn:=bk43.2.1.2.2.2.2
  have Xdv:=bk113.1.1.1.2.1
  have Xdz:=bk1.2.1.2.2.1.1
  have XdB:=bk43.2.2.1.1.1
  have XdD:=bk43.1.2.1.1.2.1
  have XdK:=bk113.1.1.1.1.2.1
  have XdO:=bk107.2.1.1.2.1.2
  have XdP:=bk49.1.2.2.1.2.2
  have XdR:=bk107.2.1.2.2.2.1
  have Xea:=bk113.1.2.1.1.1
  have Xee:=bk43.2.1.2.2.1.1
  have Xeg:=bk45.1.2.2.2.1
  have Xei:=bk45.2.2.1.1.2.2
  have Xeq:=bk43.2.1.2.2.1.2
  have Xev:=bk45.1.2.2.1.2.1
  have Xex:=bk43.2.1.1.1.1
  have Xez:=bk113.1.1.1.2.2.1
  have XeD:=bk49.1.2.1.2.2.1
  have XeG:=bk107.1.1.2.2.1.1
  have XeM:=bk113.1.1.2.1.2.2
  have Xfd:=bk107.1.2.2.2.1.2
  have Xff:=bk113.1.1.2.2.2.2
  have Xfi:=bk43.2.1.2.1.1
  have Xfk:=bk45.2.1.1.1.1
  have Xfl:=bk45.2.1.2.2.2.1
  have Xfu:=bk43.2.1.1.2.2.2
  have Xfw:=bk43.1.1.2.1.2.2
  have XfC:=bk43.1.2.2.2.1.1
  have XfH:=bk107.1.2.1.2.2.2
  have XfI:=bk49.1.2.1.2.1
  have XfJ:=bk65.2.1.2.2.1.1
  have XfM:=bk107.1.1.2.2.2.2
  have XfS:=bk43.2.1.1.2.1.2
  have Xgc:=bk107.1.1.1.2.2.1
  have Xgi:=bk45.1.1.1.2.2.2
  have Xgo:=bk65.1.1.2.1.2.2
  have XgA:=bk1.2.2.2.1.2.1
  have XgG:=bk45.1.2.2.1.2.2
  have XgH:=bk107.2.2.1.2.1.2
  have XgO:=bk107.1.2.2.1.1
  have XgS:=bk43.2.1.1.2.2.1
  have XgW:=bk107.1.1.1.1.2.2
  have XgX:=bk43.1.2.2.1.1
  have Xhd:=bk107.1.2.1.2.2.1
  have Xhg:=bk49.1.2.2.2.1
  have Xhi:=bk107.2.1.2.1.1
  have Xhm:=bk107.1.2.1.1.2.2
  have Xhp:=bk1.1.1.1.2.2.1
  have Xhu:=bk1.2.1.1.2.2.1
  have Xhx:=bk107.1.2.2.2.2.1
  have XhA:=bk45.1.1.1.2.2.1
  have XhH:=bk45.1.2.2.2.2.1
  have XhI:=bk65.1.1.1.2.2.2
  have XhL:=bk65.2.1.2.1.2.1
  have XhR:=bk65.2.2.2.2.2.1
  have XhT:=bk45.1.2.2.1.1
  have XhU:=bk1.1.2.1.2.2.1
  have XhV:=bk107.2.2.1.1.2.2
  have XhW:=bk107.1.1.1.2.1.1
  have Xib:=bk107.2.1.1.2.1.1
  have Xic:=bk49.1.2.2.1.1
  have Xih:=bk107.1.1.2.2.1.2
  have Xii:=bk45.1.2.1.2.1
  have Xik:=bk107.1.1.2.1.1
  have Xil:=bk43.1.2.1.2.2.2
  have Xiq:=bk65.2.1.2.2.2.1
  have Xiv:=bk107.1.2.1.1.1
  have Xiw:=bk107.1.2.1.2.1.1
  have Xiz:=bk1.1.1.2.1.2.2
  have XiG:=bk107.1.2.2.2.2.2
  have XiS:=bk49.1.1.1.1.2.2
  have XiV:=bk107.1.2.2.1.2.1
  have XiX:=bk113.1.2.1.1.2.1
  have Xja:=bk65.2.2.2.2.1.2
  have Xjb:=bk1.2.1.1.1.1
  have Xje:=bk107.2.2.1.1.2.1
  have Xjf:=bk107.1.1.1.1.1
  have Xjk:=bk107.2.1.1.1.2.1
  have Xjl:=bk1.2.1.2.2.1.2
  have Xjo:=bk107.2.1.2.1.2.2
  have Xjq:=bk43.1.2.1.2.1.2
  have Xjs:=bk45.2.1.1.2.2.2
  have Xjt:=bk107.1.1.2.1.2.1
  have Xju:=bk43.1.2.1.2.2.1
  have Xjx:=bk49.1.2.2.2.2.2
  have Xjz:=bk107.2.1.2.2.1.2
  have XjB:=bk107.1.2.1.2.1.2
  have XjJ:=bk65.2.1.1.2.2.2
  have XjR:=bk1.2.2.2.2.1.2
  have XjV:=bk65.1.2.1.1.1
  have XjX:=bk43.1.1.2.1.1
  have Xkb:=bk65.2.1.1.1.2.1
  have Xkc:=bk49.1.1.2.1.2.2
  have Xkf:=bk107.1.2.2.1.2.2
  have Xkj:=bk65.2.2.2.2.1.1
  have Xkl:=bk45.1.2.1.2.2.2
  have Xkm:=bk1.1.2.2.2.1.1
  have Xkn:=bk107.1.1.1.1.2.1
  have Xkq:=bk113.1.1.1.2.2.2
  have Xkv:=bk107.2.1.2.1.2.1
  have Xkx:=bk107.1.2.1.1.2.1
  have Xkz:=bk107.1.1.1.2.1.2
  have XkB:=bk113.1.1.2.2.1
  have XkC:=bk45.1.1.2.1.1
  have XkM:=bk107.2.1.1.2.2.1
  have XkU:=bk65.2.1.1.2.1.1
  have XkV:=bk1.2.2.1.1.2.2
  have Xlb:=bk1.1.2.1.2.2.2
  have Xlh:=bk1.1.1.1.2.1
  have Xlm:=bk1.1.2.1.2.1.2
  have Xlq:=bk1.1.2.2.1.1
  have XlC:=bk1.1.1.2.1.2.1
  have XlG:=bk1.1.2.1.1.2.2
  have Xmd:=bk1.2.2.1.2.1.2
  by_cases h70 : (∃ i, (z i).2.val=5 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1)
  · have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
    have u6 := (R u70 (zs 5 (by decide)) 70)
    have u69 := (R u102 (R u78 (R u70 (zu 5 1 [4,13,37] (by decide)) 70) 78) 102)
    have u72 := (R u102 (R u78 (R u70 (zu 5 1 [7,13,37] (by decide)) 70) 78) 102)
    have u66 := (R u102 (R u78 (R u70 (zu 5 1 [1,13,37] (by decide)) 70) 78) 102)
    have u86 := (R u102 (R u78 (R u70 (zu 5 1 [13,21,37] (by decide)) 70) 78) 102)
    have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
    have good : Claims4 f s19972 := ⟨⟨⟨⟨⟨⟨Xaa,(R (R Xmg u8 8) u72 72),Xaa,Xaa⟩,⟨XfX,(zp false [18,57] [40] 1 0 (by decide)),XfX,XfX⟩,⟨bk109.1.2.1.2.2.1,(zp false [20,27,53] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 9 4 (by decide))⟩,⟨⟨(R u90 (R u78 XbW 78) 90),Xmh,(R u90 (R u78 XbW 78) 90),(R u90 (R u78 XbW 78) 90)⟩,⟨XfZ,(zp false [53,54] [40] 1 0 (by decide)),XfZ,XfZ⟩,bk113.2.1.2.1.1,Xga⟩,⟨⟨Xab,(R Xmj u87 87),Xab,Xab⟩,⟨XbX,(zp false [6,23,57] [] 0 0 (by decide)),XbX,XbX⟩,(R (R Xmk u87 87) u127 127),(R (R Xml u8 8) u72 72)⟩,⟨⟨Xac,(zp false [3,27] [46] 0 1 (by decide)),Xac,Xac⟩,⟨Xgb,(R (R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Xgb,Xgb⟩,bk107.2.2.1.2.2.1,(R (R (R Xmn u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨Xad,(R (R Xmo u8 8) u72 72),Xad,Xad⟩,⟨XbY,(zp false [23,33] [40] 1 0 (by decide)),XbY,XbY⟩,⟨XbZ,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),XbZ,XbZ⟩,(zb 18 5 (by decide))⟩,⟨⟨Xgc,(R Xmp u87 87),Xgc,Xgc⟩,⟨Xgd,(R (R Xmq u16 16) u80 80),Xgd,Xgd⟩,Xmr,Xge⟩,⟨⟨Xae,(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),Xae,Xae⟩,⟨Xca,(R (R (zp false [15,17,51] [] 0 0 (by decide)) u16 16) u80 80),Xca,Xca⟩,(zu 55 1 [54,53,63] (by decide)),(zp true [11,61] [32] 0 0 (by decide))⟩,⟨⟨Xgf,(zp false [9,23] [40] 1 0 (by decide)),Xgf,Xgf⟩,⟨(R (R u43 Xcb 43) u47 47),(R (R (R (zp false [15,57,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),(R (R u43 Xcb 43) u47 47),(R (R u43 Xcb 43) u47 47)⟩,bk109.2.2.2.1.1,(R (R Xms u8 8) u72 72)⟩⟩,⟨⟨⟨Xgg,(R (R Xmt u8 8) u72 72),Xgg,Xgg⟩,⟨(R u90 Xgh 90),(zp false [27,51] [40] 1 0 (by decide)),(R u90 Xgh 90),(R u90 Xgh 90)⟩,⟨Xcc,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Xcc,Xcc⟩,Xmu⟩,⟨⟨Xgi,(R (zp true [19,22,28] [] 0 0 (by decide)) u87 87),Xgi,Xgi⟩,⟨Xcd,(R Xmv u64 64),Xcd,Xcd⟩,bk49.2.1.2.2.2.2,Xmx⟩,⟨⟨Xgj,(zp true [26,38,61] [] 0 0 (by decide)),Xgj,Xgj⟩,⟨(R Xce u47 47),(R (R Xmy u16 16) u80 80),(R Xce u47 47),(R Xce u47 47)⟩,(zl 55 1 [54,53,63,39,23] (by decide)),(R (zp true [22,41] [16] 1 0 (by decide)) u87 87)⟩,⟨⟨Xcf,(R (R (zp false [15,39] [40] 1 0 (by decide)) u16 16) u80 80),Xcf,Xcf⟩,⟨Xcg,(zp false [17,23,30] [] 0 0 (by decide)),Xcg,Xcg⟩,(R (R Xmz u94 94) u110 110),(R (R XmA u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Xaf u69 69) u72 72) u87 87),(R (zp true [11,22,31] [] 0 0 (by decide)) u87 87),(R (R (R Xaf u69 69) u72 72) u87 87),(R (R (R Xaf u69 69) u72 72) u87 87)⟩,⟨(R Xgk u94 94),(R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94),(R Xgk u94 94),(R Xgk u94 94)⟩,bk113.1.2.2.1.1,(zb 33 3 (by decide))⟩,⟨⟨(R Xgl u80 80),(zp true [19,41,61] [] 0 0 (by decide)),(R Xgl u80 80),(R Xgl u80 80)⟩,⟨(R Xch u38 38),(R (R (zp false [6,15,20] [] 0 0 (by decide)) u16 16) u80 80),(R Xch u38 38),(R Xch u38 38)⟩,(R u102 XmC 102),(R (R (R (zp true [7,21] [16] 1 0 (by decide)) u8 8) u72 72) u86 86)⟩,⟨⟨Xgm,(zp true [31,55,61] [] 0 0 (by decide)),Xgm,Xgm⟩,⟨(R u102 Xci 102),(R (R (R XmD u16 16) u64 64) u80 80),(R u102 Xci 102),(R u102 Xci 102)⟩,(R (zl 57 0 [56,61,49,41,25] (by decide)) u26 26),XmE⟩,⟨⟨(R u90 Xgn 90),(zp false [17,30] [46] 0 1 (by decide)),(R u90 Xgn 90),(R u90 Xgn 90)⟩,⟨(R Xcj u124 124),(zp false [18,20,23] [] 0 0 (by decide)),(R Xcj u124 124),(R Xcj u124 124)⟩,(R (zl 63 1 [61,59,55,47,31] (by decide)) u124 124),(R (R (R XmF u8 8) u72 72) u87 87)⟩⟩⟩,⟨⟨⟨⟨Xgo,(R (R XmG u8 8) u72 72),Xgo,Xgo⟩,⟨Xgp,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Xgp,Xgp⟩,⟨(R (R u109 Xgq 109) u110 110),(R XmH u94 94),(R (R u109 Xgq 109) u110 110),(R (R u109 Xgq 109) u110 110)⟩,(zb 11 5 (by decide))⟩,⟨⟨Xgr,(zp true [11,47,61] [] 0 0 (by decide)),Xgr,Xgr⟩,⟨(R u63 Xck 63),(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),(R u63 Xck 63),(R u63 Xck 63)⟩,bk113.2.1.1.2.2.2,XmJ⟩,⟨⟨Xag,(R XmK u87 87),Xag,Xag⟩,⟨Xcl,(R XmL u94 94),Xcl,Xcl⟩,XmM,(R (R (R XmN u8 8) u72 72) u124 124)⟩,⟨⟨Xgs,(zp false [3,53] [40] 1 0 (by decide)),Xgs,Xgs⟩,⟨Xcm,(R (R (zp false [15,30,53] [] 0 0 (by decide)) u16 16) u80 80),Xcm,Xcm⟩,(R XmO u64 64),(R (R XmP u8 8) u72 72)⟩⟩,⟨⟨⟨Xah,(R (R (zp true [7,38,41] [] 0 0 (by decide)) u8 8) u72 72),Xah,Xah⟩,⟨Xcn,(zp false [23,53] [46] 0 1 (by decide)),Xcn,Xcn⟩,⟨(R (R Xco u80 80) u110 110),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R (R Xco u80 80) u110 110),(R (R Xco u80 80) u110 110)⟩,(zb 22 0 (by decide))⟩,⟨⟨Xgt,XmQ,Xgt,Xgt⟩,⟨(R (R Xgu u87 87) u127 127),(zp false [3,17,20] [] 0 0 (by decide)),(R (R Xgu u87 87) u127 127),(R (R Xgu u87 87) u127 127)⟩,(zu 51 1 [50,55,35] (by decide)),(zb 57 0 (by decide))⟩,⟨⟨Xai,(R (zp true [22,41,55] [] 0 0 (by decide)) u87 87),Xai,Xai⟩,⟨(R u102 (R u70 Xgv 70) 102),(R (R (R XmR u16 16) u64 64) u80 80),(R u102 (R u70 Xgv 70) 102),(R u102 (R u70 Xgv 70) 102)⟩,(zu 55 1 [54,63,39] (by decide)),XmS⟩,⟨⟨Xgw,(R (R (zp false [15,17] [46] 0 1 (by decide)) u16 16) u80 80),Xgw,Xgw⟩,⟨Xcp,XmT,Xcp,Xcp⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u127 127),(R (R XmU u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Xaj u66 66) u72 72),XmV,(R (R Xaj u66 66) u72 72),(R (R Xaj u66 66) u72 72)⟩,⟨Xgx,(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),Xgx,Xgx⟩,⟨Xcq,(R XmW u94 94),Xcq,Xcq⟩,XmX⟩,⟨⟨(R u109 (R u78 Xcr 78) 109),XmY,(R u109 (R u78 Xcr 78) 109),(R u109 (R u78 Xcr 78) 109)⟩,⟨(R (R Xcs u80 80) u94 94),(zp false [3,27,53] [] 0 0 (by decide)),(R (R Xcs u80 80) u94 94),(R (R Xcs u80 80) u94 94)⟩,bk113.2.2.1.1.2.2,XmZ⟩,⟨⟨Xgy,(R Xna u124 124),Xgy,Xgy⟩,⟨Xgz,(R (R Xnb u16 16) u80 80),Xgz,Xgz⟩,bk113.2.2.2.2.1.1,(zp true [26,28] [32] 0 1 (by decide))⟩,⟨⟨(R (R (R Xct u72 72) u86 86) u87 87),(R (R (zp false [15,53] [46] 0 1 (by decide)) u16 16) u80 80),(R (R (R Xct u72 72) u86 86) u87 87),(R (R (R Xct u72 72) u86 86) u87 87)⟩,⟨Xcu,(R Xnc u64 64),Xcu,Xcu⟩,(R (R u63 (R Xnd u47 47) 63) u64 64),(R (R (R (R Xne u8 8) u72 72) u86 86) u87 87)⟩⟩,⟨⟨⟨XgA,Xnf,XgA,XgA⟩,⟨(R XgB u94 94),(zp false [33,51] [40] 1 0 (by decide)),(R XgB u94 94),(R XgB u94 94)⟩,bk113.1.2.2.2.1,Xnh⟩,⟨⟨(R u49 Xak 49),(R (zp true [19,59,61] [] 0 0 (by decide)) u124 124),(R u49 Xak 49),(R u49 Xak 49)⟩,⟨XgC,(zp false [6,17,39] [] 0 0 (by decide)),XgC,XgC⟩,(R u102 Xni 102),(R (R (zp true [7,26] [32] 0 1 (by decide)) u8 8) u72 72)⟩,⟨⟨XgD,(zp true [35,55,61] [] 0 0 (by decide)),XgD,XgD⟩,⟨XgE,(R (R Xnj u16 16) u80 80),XgE,XgE⟩,(R u90 (zu 57 1 [56,41,25] (by decide)) 90),(R Xnk u124 124)⟩,⟨⟨(R u90 XgF 90),(zp false [17,54] [46] 0 1 (by decide)),(R u90 XgF 90),(R u90 XgF 90)⟩,⟨XgG,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),XgG,XgG⟩,Xge,(R (R (R Xnl u8 8) u72 72) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Xal 65) u66 66) u69 69),(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R u65 Xal 65) u66 66) u69 69),(R (R (R u65 Xal 65) u66 66) u69 69)⟩,⟨Xcv,(zp false [20,53] [46] 0 1 (by decide)),Xcv,Xcv⟩,⟨(R u109 XgH 109),(R (R Xnm u64 64) u94 94),(R u109 XgH 109),(R u109 XgH 109)⟩,Xnn⟩,⟨⟨Xam,Xno,Xam,Xam⟩,⟨(R u63 Xcw 63),(R (R (zp false [3,9,15] [] 0 0 (by decide)) u16 16) u80 80),(R u63 Xcw 63),(R u63 Xcw 63)⟩,(zu 51 0 [50,59,35] (by decide)),(zb 48 3 (by decide))⟩,⟨⟨Xan,(R Xnp u87 87),Xan,Xan⟩,⟨XgI,(R (R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),XgI,XgI⟩,(zu 55 0 [54,39,23] (by decide)),(R Xnq u86 86)⟩,⟨⟨Xao,(zp false [6,17] [40] 1 0 (by decide)),Xao,Xao⟩,⟨(R XgJ u110 110),(R (R Xnr u16 16) u80 80),(R XgJ u110 110),(R XgJ u110 110)⟩,(R Xns u64 64),(R (R Xnt u8 8) u72 72)⟩⟩,⟨⟨⟨Xap,(R (R (zp true [7,41,47] [] 0 0 (by decide)) u8 8) u72 72),Xap,Xap⟩,⟨(R XgK u26 26),(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),(R XgK u26 26),(R XgK u26 26)⟩,⟨(R u49 XgL 49),(R (R Xnu u64 64) u94 94),(R u49 XgL 49),(R u49 XgL 49)⟩,(zb 24 1 (by decide))⟩,⟨⟨(R XgM u80 80),Xnv,(R XgM u80 80),(R XgM u80 80)⟩,⟨(R (R Xcx u87 87) u127 127),(zp false [3,17,51] [] 0 0 (by decide)),(R (R Xcx u87 87) u127 127),(R (R Xcx u87 87) u127 127)⟩,Xnw,Xcy⟩,⟨⟨Xaq,(R (R (zp true [22,55,59] [] 0 0 (by decide)) u87 87) u124 124),Xaq,Xaq⟩,⟨(R u102 (R u70 XgN 70) 102),(R (R Xnx u16 16) u80 80),(R u102 (R u70 XgN 70) 102),(R u102 (R u70 XgN 70) 102)⟩,Xny,(zp true [19,61] [16] 0 0 (by decide))⟩,⟨⟨Xcz,(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u80 80),Xcz,Xcz⟩,⟨XgO,(R Xnz u94 94),XgO,XgO⟩,(R XnA u64 64),(R (R (R (zp true [7,19,21] [] 0 0 (by decide)) u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨(R (R Xar u66 66) u72 72),(R XnB u86 86),(R (R Xar u66 66) u72 72),(R (R Xar u66 66) u72 72)⟩,⟨XgP,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),XgP,XgP⟩,⟨XcA,(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),XcA,XcA⟩,XnC⟩,⟨⟨(R (R (R (R u78 XgQ 78) u80 80) u94 94) u110 110),(R XnD u124 124),(R (R (R (R u78 XgQ 78) u80 80) u94 94) u110 110),(R (R (R (R u78 XgQ 78) u80 80) u94 94) u110 110)⟩,⟨(R (R XcB u80 80) u94 94),(R (R XnE u64 64) u94 94),(R (R XcB u80 80) u94 94),(R (R XcB u80 80) u94 94)⟩,bk113.2.1.2.2.2.2,XnF⟩,⟨⟨Xas,XnG,Xas,Xas⟩,⟨XcC,(R (R XnH u16 16) u80 80),XcC,XcC⟩,XnI,(zp true [28,31] [32] 0 1 (by decide))⟩,⟨⟨(R XgR u26 26),(R (R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64) u80 80),(R XgR u26 26),(R XgR u26 26)⟩,⟨XgS,(R XnJ u94 94),XgS,XgS⟩,XnK,(R (R (R XnL u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨XgT,XnM,XgT,XgT⟩,⟨XcD,(zp false [39,53] [46] 0 1 (by decide)),XcD,XcD⟩,bk113.1.2.1.2.1,XnO⟩,⟨⟨(R u113 Xat 113),(R (zp true [21,26,35] [] 0 0 (by decide)) u86 86),(R u113 Xat 113),(R u113 Xat 113)⟩,⟨XcE,(zp false [6,20,33] [] 0 0 (by decide)),XcE,XcE⟩,(R u63 XnP 63),(R (R (zp true [7,31] [16] 1 0 (by decide)) u8 8) u72 72)⟩,⟨⟨(R (R XgU u69 69) u86 86),(zp false [3,6] [46] 0 1 (by decide)),(R (R XgU u69 69) u86 86),(R (R XgU u69 69) u86 86)⟩,⟨XcF,(R (R XnQ u16 16) u80 80),XcF,XcF⟩,(R XnR u124 124),(R XnS u124 124)⟩,⟨⟨(R u90 XcG 90),(zp false [18,27] [46] 0 1 (by decide)),(R u90 XcG 90),(R u90 XcG 90)⟩,⟨XcH,(zp false [20,23,27] [] 0 0 (by decide)),XcH,XcH⟩,XgV,(R (R XnT u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Xau,(R (R (R XnU u8 8) u72 72) u124 124),Xau,Xau⟩,⟨XcI,(zp false [23,27] [40] 1 0 (by decide)),XcI,XcI⟩,⟨(R (R XcJ u47 47) u64 64),(R XnV u64 64),(R (R XcJ u47 47) u64 64),(R (R XcJ u47 47) u64 64)⟩,XnW⟩,⟨⟨XgW,(R XnX u86 86),XgW,XgW⟩,⟨XcK,(R (R (R XnY u16 16) u80 80) u94 94),XcK,XcK⟩,XnZ,Xoa⟩,⟨⟨(R Xav u87 87),(R (zp true [22,31,55] [] 0 0 (by decide)) u87 87),(R Xav u87 87),(R Xav u87 87)⟩,⟨XcL,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u80 80),XcL,XcL⟩,(R (zl 55 0 [54,53,51,63,39] (by decide)) u64 64),Xob⟩,⟨⟨Xaw,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Xaw,Xaw⟩,⟨XgX,(R (R Xoc u16 16) u80 80),XgX,XgX⟩,(R u63 bk45.2.2.2.2.2.2 63),(R (R Xod u8 8) u72 72)⟩⟩,⟨⟨⟨XgY,(R (R Xoe u8 8) u72 72),XgY,XgY⟩,⟨(R u90 XgZ 90),(zp false [24,53] [40] 1 0 (by decide)),(R u90 XgZ 90),(R u90 XgZ 90)⟩,⟨XcM,(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),XcM,XcM⟩,(zb 24 5 (by decide))⟩,⟨⟨(R Xha u80 80),Xof,(R Xha u80 80),(R Xha u80 80)⟩,⟨(R XcN u64 64),Xog,(R XcN u64 64),(R XcN u64 64)⟩,(R Xoh u124 124),Xoi⟩,⟨⟨Xax,(zp true [26,35,41] [] 0 0 (by decide)),Xax,Xax⟩,⟨Xhb,(R (R (zp false [15,20,24] [] 0 0 (by decide)) u16 16) u80 80),Xhb,Xhb⟩,Xoj,(R (R (zp true [21,59] [32] 0 0 (by decide)) u86 86) u124 124)⟩,⟨⟨Xhc,(R (R (zp false [15,30] [40] 1 0 (by decide)) u16 16) u80 80),Xhc,Xhc⟩,⟨Xhd,Xok,Xhd,Xhd⟩,Xol,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩,⟨⟨⟨Xhe,(R (R Xom u86 86) u124 124),Xhe,Xhe⟩,⟨Xhf,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Xhf,Xhf⟩,⟨Xhg,(R Xon u64 64),Xhg,Xhg⟩,Xoo⟩,⟨⟨(R (R Xay u16 16) u47 47),(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),(R (R Xay u16 16) u47 47),(R (R Xay u16 16) u47 47)⟩,⟨(R u113 XcO 113),(zp false [6,9,20] [] 0 0 (by decide)),(R u113 XcO 113),(R u113 XcO 113)⟩,(zu 53 0 [52,61,21] (by decide)),(R (R (zp true [7,11] [16] 1 0 (by decide)) u8 8) u72 72)⟩,⟨⟨Xaz,(zp true [28,38,55] [] 0 0 (by decide)),Xaz,Xaz⟩,⟨XcP,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u80 80),XcP,XcP⟩,Xop,Xoq⟩,⟨⟨(R u90 Xhh 90),(zp false [17,23] [46] 0 1 (by decide)),(R u90 Xhh 90),(R u90 Xhh 90)⟩,⟨Xhi,(R (R Xor u64 64) u94 94),Xhi,Xhi⟩,(R (R Xos u124 124) u127 127),(R (R (R Xot u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨(R (R Xhj u14 14) u26 26),Xou,(R (R Xhj u14 14) u26 26),(R (R Xhj u14 14) u26 26)⟩,⟨Xhk,(zp false [51,53] [46] 0 1 (by decide)),Xhk,Xhk⟩,bk49.2.1.1.1.2.1,Xow⟩,⟨⟨(R Xhl u26 26),(R Xox u86 86),(R Xhl u26 26),(R Xhl u26 26)⟩,⟨XcQ,(zp false [6,20,57] [] 0 0 (by decide)),XcQ,XcQ⟩,(zu 54 1 [55,52,38] (by decide)),(R (R (zp true [7,41] [16] 0 0 (by decide)) u8 8) u72 72)⟩,⟨⟨XaA,(zp false [3,20] [46] 0 1 (by decide)),XaA,XaA⟩,⟨(R u109 Xhm 109),(R (R (R Xoy u16 16) u80 80) u94 94),(R u109 Xhm 109),(R u109 Xhm 109)⟩,(R u63 bk43.2.2.2.1.1 63),(zp true [55,61] [32] 0 1 (by decide))⟩,⟨⟨(R (R u90 Xhn 90) u94 94),(zp false [18,51] [40] 1 0 (by decide)),(R (R u90 Xhn 90) u94 94),(R (R u90 Xhn 90) u94 94)⟩,⟨bk109.2.1.1.2.2.2,(zp false [20,23,51] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,Xoz,(R (R XoA u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xhp,(R (R (zp true [7,28,35] [] 0 0 (by decide)) u8 8) u72 72),Xhp,Xhp⟩,⟨XcR,(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),XcR,XcR⟩,⟨bk109.1.2.1.2.1,(R XoB u64 64),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,XoC⟩,⟨⟨(R u78 Xhr 78),(zp true [11,38,61] [] 0 0 (by decide)),(R u78 Xhr 78),(R u78 Xhr 78)⟩,⟨XcS,(zp false [53,54] [46] 0 1 (by decide)),XcS,XcS⟩,bk113.2.1.1.2.2.1,XoD⟩,⟨⟨Xhs,(R (zp true [22,26,41] [] 0 0 (by decide)) u87 87),Xhs,Xhs⟩,⟨Xht,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),Xht,Xht⟩,(R (R XoE u87 87) u127 127),(R (R (zp true [7,55] [16] 1 0 (by decide)) u8 8) u72 72)⟩,⟨⟨XaB,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),XaB,XaB⟩,⟨XcT,(R (R (R (R XoF u16 16) u64 64) u80 80) u94 94),XcT,XcT⟩,(R (R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124) u127 127),(R (R (R XoG u8 8) u72 72) u87 87)⟩⟩,⟨⟨⟨Xhu,(R (R XoH u8 8) u72 72),Xhu,Xhu⟩,⟨XcU,(zp false [23,39] [40] 1 0 (by decide)),XcU,XcU⟩,⟨(R XcV u110 110),(R (zp false [23,27,63] [] 0 0 (by decide)) u64 64),(R XcV u110 110),(R XcV u110 110)⟩,(zb 20 2 (by decide))⟩,⟨⟨XaC,(R (zp true [14,22,35] [] 0 0 (by decide)) u87 87),XaC,XaC⟩,⟨Xhv,(R (R (zp false [3,15,54] [] 0 0 (by decide)) u16 16) u80 80),Xhv,Xhv⟩,XoI,XoJ⟩,⟨⟨XaD,(R (R (zp true [22,38,59] [] 0 0 (by decide)) u87 87) u124 124),XaD,XaD⟩,⟨XcW,(R (R XoK u16 16) u80 80),XcW,XcW⟩,XoL,XoM⟩,⟨⟨Xhw,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Xhw,Xhw⟩,⟨Xhx,(zp false [17,18,20] [] 0 0 (by decide)),Xhx,Xhx⟩,bk109.2.2.1.2.2.2,(R (R XoN u8 8) u72 72)⟩⟩,⟨⟨⟨Xhy,(R (R (R XoO u8 8) u72 72) u124 124),Xhy,Xhy⟩,⟨(R u90 Xhz 90),(zp false [27,51] [46] 0 1 (by decide)),(R u90 Xhz 90),(R u90 Xhz 90)⟩,⟨XcX,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u94 94),XcX,XcX⟩,XoP⟩,⟨⟨XhA,(R (zp true [19,22,35] [] 0 0 (by decide)) u87 87),XhA,XhA⟩,⟨XhB,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),XhB,XhB⟩,bk49.2.2.1.2.1,(zb 61 0 (by decide))⟩,⟨⟨XaE,(R (zp true [26,59,61] [] 0 0 (by decide)) u124 124),XaE,XaE⟩,⟨(R XcY u47 47),(R (R XoR u16 16) u80 80),(R XcY u47 47),(R XcY u47 47)⟩,XoS,(R (zp true [22,41] [32] 0 1 (by decide)) u87 87)⟩,⟨⟨(R (R (R XcZ u72 72) u86 86) u87 87),(R (R (zp false [15,39] [46] 0 1 (by decide)) u16 16) u80 80),(R (R (R XcZ u72 72) u86 86) u87 87),(R (R (R XcZ u72 72) u86 86) u87 87)⟩,⟨Xda,(zp false [17,23,39] [] 0 0 (by decide)),Xda,Xda⟩,(R (R XoT u94 94) u110 110),(R (R (zp true [7,19,55] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R XhC u69 69) u72 72) u87 87),(R XoU u87 87),(R (R (R XhC u69 69) u72 72) u87 87),(R (R (R XhC u69 69) u72 72) u87 87)⟩,⟨(R XhD u94 94),(zp false [30,54] [40] 1 0 (by decide)),(R XhD u94 94),(R XhD u94 94)⟩,bk113.1.2.1.2.2.2,(zb 33 4 (by decide))⟩,⟨⟨(R XhE u80 80),XoW,(R XhE u80 80),(R XhE u80 80)⟩,⟨XhF,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u80 80),XhF,XhF⟩,XoX,(R (R (R XoY u8 8) u72 72) u86 86)⟩,⟨⟨XaF,XoZ,XaF,XaF⟩,⟨(R u102 Xdb 102),(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u80 80),(R u102 Xdb 102),(R u102 Xdb 102)⟩,(R (zl 57 0 [59,61,49,41,25] (by decide)) u26 26),(R Xpa u124 124)⟩,⟨⟨(R u90 XhG 90),(zp false [17,51] [46] 0 1 (by decide)),(R u90 XhG 90),(R u90 XhG 90)⟩,⟨XhH,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),XhH,XhH⟩,(zb 0 0 (by decide)),(R (R (R Xpb u8 8) u72 72) u87 87)⟩⟩⟩,⟨⟨⟨⟨XhI,(R (R (R Xpc u8 8) u72 72) u124 124),XhI,XhI⟩,⟨Xdc,(zp false [20,30] [46] 0 1 (by decide)),Xdc,Xdc⟩,⟨Xdd,(R Xpd u94 94),Xdd,Xdd⟩,Xpe⟩,⟨⟨XaG,Xpf,XaG,XaG⟩,⟨(R u63 Xde 63),(zp false [54,57] [40] 1 0 (by decide)),(R u63 Xde 63),(R u63 Xde 63)⟩,bk113.2.1.1.1.2.1,XhJ⟩,⟨⟨XaH,(R Xph u87 87),XaH,XaH⟩,⟨Xdf,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Xdf,Xdf⟩,Xpi,(R (R (zp true [7,61] [16] 1 0 (by decide)) u8 8) u72 72)⟩,⟨⟨XaI,(zp false [3,57] [40] 1 0 (by decide)),XaI,XaI⟩,⟨XhK,(R (R (R Xpj u16 16) u64 64) u80 80),XhK,XhK⟩,(R Xpk u64 64),(R (R Xpl u8 8) u72 72)⟩⟩,⟨⟨⟨XhL,(R (R Xpm u8 8) u72 72),XhL,XhL⟩,⟨Xdg,(zp false [23,54] [40] 1 0 (by decide)),Xdg,Xdg⟩,⟨(R Xdh u80 80),(R Xpn u94 94),(R Xdh u80 80),(R Xdh u80 80)⟩,Xpo⟩,⟨⟨(R XaJ u16 16),(zp true [14,26,35] [] 0 0 (by decide)),(R XaJ u16 16),(R XaJ u16 16)⟩,⟨(R Xdi u127 127),(zp false [3,17,23] [] 0 0 (by decide)),(R Xdi u127 127),(R Xdi u127 127)⟩,Xpp,(zb 57 1 (by decide))⟩,⟨⟨XaK,(R (R (zp true [22,41,59] [] 0 0 (by decide)) u87 87) u124 124),XaK,XaK⟩,⟨(R u102 (R u70 XhM 70) 102),(R (R Xpq u16 16) u80 80),(R u102 (R u70 XhM 70) 102),(R u102 (R u70 XhM 70) 102)⟩,Xpr,Xps⟩,⟨⟨Xdj,(R (R (zp false [15,20] [40] 1 0 (by decide)) u16 16) u80 80),Xdj,Xdj⟩,⟨Xdk,(zp false [17,18,53] [] 0 0 (by decide)),Xdk,Xdk⟩,Xpt,(R (R Xpu u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R XaL u66 66) u72 72),Xpv,(R (R XaL u66 66) u72 72),(R (R XaL u66 66) u72 72)⟩,⟨XhN,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),XhN,XhN⟩,⟨Xdl,(R Xpw u94 94),Xdl,Xdl⟩,Xpx⟩,⟨⟨bk109.1.1.1.1.1,(R Xpy u124 124),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R XhP u94 94),(R Xpz u94 94),(R XhP u94 94),(R XhP u94 94)⟩,bk113.2.2.1.1.2.1,XpA⟩,⟨⟨XaM,XpB,XaM,XaM⟩,⟨Xdm,(R (R XpC u16 16) u80 80),Xdm,Xdm⟩,bk113.2.2.2.1.2.1,(zp true [26,41] [32] 0 1 (by decide))⟩,⟨⟨(R (R XhQ u72 72) u87 87),(R (R (zp false [15,54] [40] 1 0 (by decide)) u16 16) u80 80),(R (R XhQ u72 72) u87 87),(R (R XhQ u72 72) u87 87)⟩,⟨Xdn,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Xdn,Xdn⟩,(R (R u63 (R XpD u47 47) 63) u64 64),(R (R (R XpE u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨XhR,(zp true [11,26,35] [] 0 0 (by decide)),XhR,XhR⟩,⟨Xdo,(zp false [33,53] [40] 1 0 (by decide)),Xdo,Xdo⟩,bk113.1.2.2.1.2.2,XpG⟩,⟨⟨(R u49 XaN 49),(R (R XpH u86 86) u87 87),(R u49 XaN 49),(R u49 XaN 49)⟩,⟨(R u102 XhS 102),(zp false [6,17,51] [] 0 0 (by decide)),(R u102 XhS 102),(R u102 XhS 102)⟩,(R XpI u86 86),(R (R (zp true [7,28] [16] 0 0 (by decide)) u8 8) u72 72)⟩,⟨⟨(R (R (R XaO u69 69) u86 86) u87 87),(R (zp true [35,59,61] [] 0 0 (by decide)) u124 124),(R (R (R XaO u69 69) u86 86) u87 87),(R (R (R XaO u69 69) u86 86) u87 87)⟩,⟨(R u102 Xdp 102),(R (R (R (zp false [15,24,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),(R u102 Xdp 102),(R u102 Xdp 102)⟩,(zu 57 1 [61,49,41] (by decide)),(zp true [35,61] [32] 0 1 (by decide))⟩,⟨⟨(R u90 Xdq 90),(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),(R u90 Xdq 90),(R u90 Xdq 90)⟩,⟨XhT,(zp false [18,27,53] [] 0 0 (by decide)),XhT,XhT⟩,(zb 0 4 (by decide)),(R (R (R XpJ u8 8) u72 72) u87 87)⟩⟩⟩,⟨⟨⟨⟨XhU,(R (R (zp true [7,31,41] [] 0 0 (by decide)) u8 8) u72 72),XhU,XhU⟩,⟨Xdr,(zp false [20,54] [46] 0 1 (by decide)),Xdr,Xdr⟩,⟨(R u109 XhV 109),XpK,(R u109 XhV 109),(R u109 XhV 109)⟩,XpL⟩,⟨⟨XhW,(zp true [14,19,28] [] 0 0 (by decide)),XhW,XhW⟩,⟨Xds,(R (R (zp false [3,15,17] [] 0 0 (by decide)) u16 16) u80 80),Xds,Xds⟩,(zu 51 0 [49,55,59] (by decide)),(zb 48 5 (by decide))⟩,⟨⟨XhX,(R (zp true [22,28,55] [] 0 0 (by decide)) u87 87),XhX,XhX⟩,⟨Xdt,(R (R (zp false [9,15,53] [] 0 0 (by decide)) u16 16) u80 80),Xdt,Xdt⟩,XpM,(R XpN u87 87)⟩,⟨⟨XaP,(zp false [6,17] [46] 0 1 (by decide)),XaP,XaP⟩,⟨(R XhY u110 110),(R (R XpO u16 16) u80 80),(R XhY u110 110),(R XhY u110 110)⟩,(zs 60 (by decide)),(R (R XpP u8 8) u72 72)⟩⟩,⟨⟨⟨XaQ,(R (R (zp true [7,41,55] [] 0 0 (by decide)) u8 8) u72 72),XaQ,XaQ⟩,⟨(R Xdu u26 26),(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),(R Xdu u26 26),(R Xdu u26 26)⟩,⟨Xdv,(zp false [23,30,53] [] 0 0 (by decide)),Xdv,Xdv⟩,(zb 24 2 (by decide))⟩,⟨⟨(R XhZ u80 80),XpQ,(R XhZ u80 80),(R XhZ u80 80)⟩,⟨Xdw,(zp false [3,17,53] [] 0 0 (by decide)),Xdw,Xdw⟩,(R XpR u124 124),XpS⟩,⟨⟨XaR,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u87 87) u124 124),XaR,XaR⟩,⟨(R u102 (R u70 Xia 70) 102),(R (R XpT u16 16) u80 80),(R u102 (R u70 Xia 70) 102),(R u102 (R u70 Xia 70) 102)⟩,(zu 55 1 [53,63,39] (by decide)),(zp true [19,61] [16] 1 0 (by decide))⟩,⟨⟨Xdx,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u80 80),Xdx,Xdx⟩,⟨Xib,XpU,Xib,Xib⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u64 64),(R (R (R (zp true [7,19,22] [] 0 0 (by decide)) u8 8) u72 72) u87 87)⟩⟩,⟨⟨⟨XaS,(R XpV u86 86),XaS,XaS⟩,⟨Xdy,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),Xdy,Xdy⟩,⟨Xic,(R (R XpW u64 64) u94 94),Xic,Xic⟩,(zb 31 1 (by decide))⟩,⟨⟨Xid,XpX,Xid,Xid⟩,⟨(R u49 Xdz 49),(zp false [3,51,53] [] 0 0 (by decide)),(R u49 Xdz 49),(R u49 Xdz 49)⟩,bk113.2.1.2.2.2.1,XpY⟩,⟨⟨Xie,(zp true [28,35,55] [] 0 0 (by decide)),Xie,Xie⟩,⟨XdA,(R (R (R XpZ u16 16) u80 80) u94 94),XdA,XdA⟩,(zu 57 0 [56,59,61] (by decide)),Xqa⟩,⟨⟨(R Xif u26 26),(zp false [17,18] [46] 0 1 (by decide)),(R Xif u26 26),(R Xif u26 26)⟩,⟨XdB,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),XdB,XdB⟩,Xqb,(R (R (R Xqc u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨XdC,Xqd,XdC,XdC⟩,⟨(R (R Xig u14 14) u26 26),(zp false [39,54] [40] 1 0 (by decide)),(R (R Xig u14 14) u26 26),(R (R Xig u14 14) u26 26)⟩,bk49.2.1.2.1.2.1,Xqf⟩,⟨⟨(R u113 XaT 113),(R (zp true [21,26,38] [] 0 0 (by decide)) u86 86),(R u113 XaT 113),(R u113 XaT 113)⟩,⟨Xih,(zp false [6,20,39] [] 0 0 (by decide)),Xih,Xih⟩,(R u63 (zu 54 0 [52,62,22] (by decide)) 63),(R (R Xqg u8 8) u72 72)⟩,⟨⟨XaU,(R (R (zp false [3,15] [40] 1 0 (by decide)) u16 16) u80 80),XaU,XaU⟩,⟨(R u45 XdD 45),(R (R (R Xqh u16 16) u64 64) u80 80),(R u45 XdD 45),(R u45 XdD 45)⟩,(zs 58 (by decide)),(zp true [41,61] [32] 0 1 (by decide))⟩,⟨⟨(R u90 XdE 90),(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),(R u90 XdE 90),(R u90 XdE 90)⟩,⟨Xii,(R Xqi u94 94),Xii,Xii⟩,(zb 3 0 (by decide)),(R (R (zp true [7,26,31] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Xij,(R (R Xqj u8 8) u72 72),Xij,Xij⟩,⟨XdF,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),XdF,XdF⟩,⟨(R (R XdG u16 16) u47 47),(zp false [20,51,54] [] 0 0 (by decide)),(R (R XdG u16 16) u47 47),(R (R XdG u16 16) u47 47)⟩,Xqk⟩,⟨⟨Xik,(R (R Xql u86 86) u124 124),Xik,Xik⟩,⟨(R u63 XdH 63),(R (R (zp false [3,15,30] [] 0 0 (by decide)) u16 16) u80 80),(R u63 XdH 63),(R u63 XdH 63)⟩,Xqm,(zb 51 5 (by decide))⟩,⟨⟨(R XaV u87 87),(R (zp true [22,35,41] [] 0 0 (by decide)) u87 87),(R XaV u87 87),(R XaV u87 87)⟩,⟨XdI,(R (R (R Xqn u16 16) u80 80) u94 94),XdI,XdI⟩,(R Xqo u64 64),Xqp⟩,⟨⟨XdJ,(zp false [6,51] [46] 0 1 (by decide)),XdJ,XdJ⟩,⟨Xil,(R (R (R Xqq u16 16) u64 64) u80 80),Xil,Xil⟩,(R u63 bk45.2.2.2.2.2.1 63),(R (R (R Xqr u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨XaW,(R (R (R Xqs u8 8) u72 72) u124 124),XaW,XaW⟩,⟨Xim,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),Xim,Xim⟩,⟨XdK,(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),XdK,XdK⟩,Xqt⟩,⟨⟨(R Xin u80 80),Xqu,(R Xin u80 80),(R Xin u80 80)⟩,⟨(R (R XdL u16 16) u64 64),(zp false [3,18,53] [] 0 0 (by decide)),(R (R XdL u16 16) u64 64),(R (R XdL u16 16) u64 64)⟩,(zs 52 (by decide)),Xqv⟩,⟨⟨XaX,Xqw,XaX,XaX⟩,⟨XdM,(R (R Xqx u16 16) u80 80),XdM,XdM⟩,Xqy,(R (R Xqz u86 86) u124 124)⟩,⟨⟨XdN,(R (R (zp false [15,30] [46] 0 1 (by decide)) u16 16) u80 80),XdN,XdN⟩,⟨XdO,(R XqA u64 64),XdO,XdO⟩,(R XqB u110 110),(R (R XqC u8 8) u72 72)⟩⟩,⟨⟨⟨XaY,(R XqD u86 86),XaY,XaY⟩,⟨Xio,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),Xio,Xio⟩,⟨XdP,(R XqE u64 64),XdP,XdP⟩,XgV⟩,⟨⟨Xip,(zp true [19,35,61] [] 0 0 (by decide)),Xip,Xip⟩,⟨(R u113 Xiq 113),(zp false [6,9,23] [] 0 0 (by decide)),(R u113 Xiq 113),(R u113 Xiq 113)⟩,XqF,(R (R (zp true [7,11] [32] 0 1 (by decide)) u8 8) u72 72)⟩,⟨⟨Xir,XqG,Xir,Xir⟩,⟨XdQ,(R (R XqH u16 16) u80 80),XdQ,XdQ⟩,(zu 57 0 [61,49,41] (by decide)),XqI⟩,⟨⟨(R u90 Xis 90),(zp false [17,27] [46] 0 1 (by decide)),(R u90 Xis 90),(R u90 Xis 90)⟩,⟨XdR,(zp false [17,30,53] [] 0 0 (by decide)),XdR,XdR⟩,(R (R XqJ u124 124) u127 127),(R (R (R (R XqK u8 8) u72 72) u86 86) u124 124)⟩⟩,⟨⟨⟨(R (R Xit u14 14) u26 26),(R XqL u124 124),(R (R Xit u14 14) u26 26),(R (R Xit u14 14) u26 26)⟩,⟨XdS,(zp false [51,54] [40] 1 0 (by decide)),XdS,XdS⟩,bk113.2.1.2.1.2.2,XqN⟩,⟨⟨(R u90 Xiu 90),(R (R XqO u86 86) u124 124),(R u90 Xiu 90),(R u90 Xiu 90)⟩,⟨Xiv,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Xiv,Xiv⟩,XqP,(R (R (zp true [7,41] [16] 1 0 (by decide)) u8 8) u72 72)⟩,⟨⟨XaZ,(zp false [3,23] [40] 1 0 (by decide)),XaZ,XaZ⟩,⟨(R u109 Xiw 109),(R (R (R XqQ u16 16) u80 80) u94 94),(R u109 Xiw 109),(R u109 Xiw 109)⟩,(R u63 bk43.2.2.2.2.2.2 63),(R XqR u124 124)⟩,⟨⟨(R (R u90 Xix 90) u94 94),(zp false [18,51] [46] 0 1 (by decide)),(R (R u90 Xix 90) u94 94),(R (R u90 Xix 90) u94 94)⟩,⟨bk109.2.1.1.1.2,XqS,bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,XqT,(R (R (zp true [7,26,55] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xiz,(R (R XqU u8 8) u72 72),Xiz,Xiz⟩,⟨XdT,(zp false [20,23] [46] 0 1 (by decide)),XdT,XdT⟩,⟨bk109.1.2.1.1.2,(R XqV u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,XqW⟩,⟨⟨(R u90 XiB 90),XqX,(R u90 XiB 90),(R u90 XiB 90)⟩,⟨(R u63 XdU 63),(zp false [53,57] [40] 1 0 (by decide)),(R u63 XdU 63),(R u63 XdU 63)⟩,bk113.2.1.1.2.1,XqY⟩,⟨⟨XiC,(R (R XqZ u87 87) u124 124),XiC,XiC⟩,⟨XdV,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),XdV,XdV⟩,(R (R (zl 54 1 [52,50,62,38,22] (by decide)) u87 87) u127 127),(R (R Xra u8 8) u72 72)⟩,⟨⟨Xba,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Xba,Xba⟩,⟨XdW,(R (R (zp false [15,30,33] [] 0 0 (by decide)) u16 16) u80 80),XdW,XdW⟩,Xrb,(R (R Xrc u8 8) u72 72)⟩⟩,⟨⟨⟨Xbb,(R (R (R Xrd u8 8) u72 72) u124 124),Xbb,Xbb⟩,⟨XdX,(zp false [23,51] [46] 0 1 (by decide)),XdX,XdX⟩,⟨(R (R XdY u80 80) u110 110),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R (R XdY u80 80) u110 110),(R (R XdY u80 80) u110 110)⟩,Xre⟩,⟨⟨XiD,(R (zp true [14,22,38] [] 0 0 (by decide)) u87 87),XiD,XiD⟩,⟨XiE,(R (R (R Xrf u16 16) u64 64) u80 80),XiE,XiE⟩,(zl 51 0 [50,55,59,35,19] (by decide)),Xrg⟩,⟨⟨Xbc,(R (zp true [22,38,61] [] 0 0 (by decide)) u87 87),Xbc,Xbc⟩,⟨(R u109 (R u102 XiF 102) 109),(R (R (zp false [15,17,54] [] 0 0 (by decide)) u16 16) u80 80),(R u109 (R u102 XiF 102) 109),(R u109 (R u102 XiF 102) 109)⟩,Xrh,(zp true [14,19] [16] 1 0 (by decide))⟩,⟨⟨XdZ,(zp false [9,53] [40] 1 0 (by decide)),XdZ,XdZ⟩,⟨XiG,Xri,XiG,XiG⟩,bk109.2.2.1.2.2.1,(R (R Xrj u8 8) u72 72)⟩⟩,⟨⟨⟨XiH,(R Xrk u86 86),XiH,XiH⟩,⟨XiI,(zp false [27,53] [40] 1 0 (by decide)),XiI,XiI⟩,⟨Xea,(R Xrl u64 64),Xea,Xea⟩,Xrm⟩,⟨⟨(R u109 (R u78 Xeb 78) 109),(R (zp true [19,22,61] [] 0 0 (by decide)) u87 87),(R u109 (R u78 Xeb 78) 109),(R u109 (R u78 Xeb 78) 109)⟩,⟨Xec,(zp false [3,23,51] [] 0 0 (by decide)),Xec,Xec⟩,(zl 52 0 [53,54,60,36,20] (by decide)),Xrn⟩,⟨⟨XiJ,Xro,XiJ,XiJ⟩,⟨(R XiK u47 47),(R (R Xrp u16 16) u80 80),(R XiK u47 47),(R XiK u47 47)⟩,bk49.2.2.2.1.1,(R Xrq u87 87)⟩,⟨⟨(R (R Xed u86 86) u87 87),(R (R (zp false [15,51] [40] 1 0 (by decide)) u16 16) u80 80),(R (R Xed u86 86) u87 87),(R (R Xed u86 86) u87 87)⟩,⟨Xee,Xrr,Xee,Xee⟩,(R (R u63 (R Xrs u47 47) 63) u64 64),(R (R (R Xrt u8 8) u72 72) u124 124)⟩⟩,⟨⟨⟨(R (R (R Xbd u69 69) u72 72) u87 87),(R Xru u87 87),(R (R (R Xbd u69 69) u72 72) u87 87),(R (R (R Xbd u69 69) u72 72) u87 87)⟩,⟨(R XiL u94 94),(zp false [30,54] [46] 0 1 (by decide)),(R XiL u94 94),(R XiL u94 94)⟩,bk113.1.2.1.2.2.1,Xrw⟩,⟨⟨XiM,(R (zp true [19,55,59] [] 0 0 (by decide)) u124 124),XiM,XiM⟩,⟨(R XiN u38 38),(R (R (zp false [6,15,51] [] 0 0 (by decide)) u16 16) u80 80),(R XiN u38 38),(R XiN u38 38)⟩,(R u102 (zu 53 1 [55,49,37] (by decide)) 102),(R (R (R (zp true [7,22] [16] 1 0 (by decide)) u8 8) u72 72) u87 87)⟩,⟨⟨XiO,(zp true [35,41,55] [] 0 0 (by decide)),XiO,XiO⟩,⟨(R u102 Xef 102),(R (R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R u102 Xef 102),(R u102 Xef 102)⟩,(zu 57 1 [56,61,41] (by decide)),(zp true [31,61] [32] 0 1 (by decide))⟩,⟨⟨(R u90 XiP 90),(zp false [17,53] [40] 1 0 (by decide)),(R u90 XiP 90),(R u90 XiP 90)⟩,⟨Xeg,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Xeg,Xeg⟩,Xcy,(R (R (R (zp true [7,22,35] [] 0 0 (by decide)) u8 8) u72 72) u87 87)⟩⟩⟩,⟨⟨⟨⟨Xbe,(R (R Xrx u8 8) u72 72),Xbe,Xbe⟩,⟨Xeh,(zp false [20,39] [46] 0 1 (by decide)),Xeh,Xeh⟩,⟨Xei,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Xei,Xei⟩,Xry⟩,⟨⟨Xbf,(R Xrz u124 124),Xbf,Xbf⟩,⟨Xej,(R (zp false [54,63] [40] 0 0 (by decide)) u64 64),Xej,Xej⟩,XrA,XrB⟩,⟨⟨Xbg,(R (zp true [22,28,38] [] 0 0 (by decide)) u87 87),Xbg,Xbg⟩,⟨Xek,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),Xek,Xek⟩,(zu 55 0 [54,53,23] (by decide)),(R (R XrC u8 8) u72 72)⟩,⟨⟨XiQ,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),XiQ,XiQ⟩,⟨(R XiR u110 110),(R (R XrD u16 16) u80 80),(R XiR u110 110),(R XiR u110 110)⟩,(zl 59 0 [58,57,51,43,27] (by decide)),(R (R XrE u8 8) u72 72)⟩⟩,⟨⟨⟨Xbh,(R (R (R XrF u8 8) u72 72) u124 124),Xbh,Xbh⟩,⟨Xel,(zp false [23,57] [40] 1 0 (by decide)),Xel,Xel⟩,⟨XiS,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),XiS,XiS⟩,(zb 23 0 (by decide))⟩,⟨⟨Xbi,XrG,Xbi,Xbi⟩,⟨(R (R Xem u87 87) u127 127),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R (R Xem u87 87) u127 127),(R (R Xem u87 87) u127 127)⟩,XrH,(zb 57 3 (by decide))⟩,⟨⟨Xbj,(R (zp true [22,41,61] [] 0 0 (by decide)) u87 87),Xbj,Xbj⟩,⟨(R u102 (R u70 XiT 70) 102),(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u80 80),(R u102 (R u70 XiT 70) 102),(R u102 (R u70 XiT 70) 102)⟩,XrI,(zp true [19,31] [16] 1 0 (by decide))⟩,⟨⟨XiU,(R (R (zp false [15,20] [46] 0 1 (by decide)) u16 16) u80 80),XiU,XiU⟩,⟨XiV,XrJ,XiV,XiV⟩,(zu 61 0 [57,53,29] (by decide)),(R (R (R XrK u8 8) u72 72) u124 124)⟩⟩,⟨⟨⟨(R (R XiW u66 66) u72 72),(R XrL u124 124),(R (R XiW u66 66) u72 72),(R (R XiW u66 66) u72 72)⟩,⟨Xen,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Xen,Xen⟩,⟨XiX,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),XiX,XiX⟩,(zb 29 5 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [19,26,61] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R (R Xeo u80 80) u94 94),(R XrM u94 94),(R (R Xeo u80 80) u94 94),(R (R Xeo u80 80) u94 94)⟩,bk113.2.2.1.1.1,XrO⟩,⟨⟨Xbk,(zp true [28,35,38] [] 0 0 (by decide)),Xbk,Xbk⟩,⟨Xep,(R (R (R XrP u16 16) u64 64) u80 80),Xep,Xep⟩,bk113.2.2.2.2.2.2,XrQ⟩,⟨⟨(R (R XiZ u72 72) u86 86),(R (R (zp false [15,54] [46] 0 1 (by decide)) u16 16) u80 80),(R (R XiZ u72 72) u86 86),(R (R XiZ u72 72) u86 86)⟩,⟨Xeq,(zp false [17,27,53] [] 0 0 (by decide)),Xeq,Xeq⟩,(R u63 (R XrR u47 47) 63),(R (R (R XrS u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨Xja,(R XrT u124 124),Xja,Xja⟩,⟨Xer,(zp false [33,57] [40] 1 0 (by decide)),Xer,Xer⟩,bk113.2.1.1.1.1,XrV⟩,⟨⟨(R u49 Xjb 49),(R (R XrW u86 86) u87 87),(R u49 Xjb 49),(R u49 Xjb 49)⟩,⟨(R Xes u66 66),(zp false [6,17,54] [] 0 0 (by decide)),(R Xes u66 66),(R Xes u66 66)⟩,XrX,(R (R XrY u8 8) u72 72)⟩,⟨⟨(R (R Xjc u86 86) u87 87),(zp true [38,41,55] [] 0 0 (by decide)),(R (R Xjc u86 86) u87 87),(R (R Xjc u86 86) u87 87)⟩,⟨(R u102 Xet 102),(R (R (R XrZ u16 16) u80 80) u94 94),(R u102 Xet 102),(R u102 Xet 102)⟩,(R u90 Xsa 90),Xsb⟩,⟨⟨(R u90 Xeu 90),(zp false [18,23] [40] 1 0 (by decide)),(R u90 Xeu 90),(R u90 Xeu 90)⟩,⟨Xev,(R Xsc u64 64),Xev,Xev⟩,Xga,(R (R (R (R Xsd u8 8) u72 72) u87 87) u124 124)⟩⟩⟩,⟨⟨⟨⟨Xbl,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u72 72),Xbl,Xbl⟩,⟨Xjd,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),Xjd,Xjd⟩,⟨(R u109 Xje 109),(R Xse u64 64),(R u109 Xje 109),(R u109 Xje 109)⟩,Xsf⟩,⟨⟨Xjf,(R (R Xsg u86 86) u87 87),Xjf,Xjf⟩,⟨(R u63 Xew 63),(R (R Xsh u16 16) u80 80),(R u63 Xew 63),(R u63 Xew 63)⟩,(zu 51 0 [49,59,35] (by decide)),(zb 51 0 (by decide))⟩,⟨⟨Xjg,(R (zp true [22,31,35] [] 0 0 (by decide)) u87 87),Xjg,Xjg⟩,⟨Xjh,(R (zp false [9,53,63] [] 0 0 (by decide)) u64 64),Xjh,Xjh⟩,Xsi,Xsj⟩,⟨⟨Xbm,(zp false [6,20] [46] 0 1 (by decide)),Xbm,Xbm⟩,⟨Xex,(R (R Xsk u16 16) u80 80),Xex,Xex⟩,(R u63 bk45.2.2.2.2.1.1 63),(R (R (R Xsm u8 8) u72 72) u124 124)⟩⟩,⟨⟨⟨Xbn,(R (R (R Xsn u8 8) u72 72) u124 124),Xbn,Xbn⟩,⟨(R u90 Xey 90),(zp false [24,33] [40] 1 0 (by decide)),(R u90 Xey 90),(R u90 Xey 90)⟩,⟨Xez,(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),Xez,Xez⟩,(zb 24 3 (by decide))⟩,⟨⟨(R Xji u80 80),Xso,(R Xji u80 80),(R Xji u80 80)⟩,⟨XeA,(zp false [3,18,23] [] 0 0 (by decide)),XeA,XeA⟩,(R Xsp u124 124),Xsq⟩,⟨⟨Xbo,Xsr,Xbo,Xbo⟩,⟨(R u102 (R u70 Xjj 70) 102),(R (R Xss u16 16) u80 80),(R u102 (R u70 Xjj 70) 102),(R u102 (R u70 Xjj 70) 102)⟩,Xst,(zp true [19,61] [32] 0 0 (by decide))⟩,⟨⟨XeB,(R (R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u80 80) u94 94),XeB,XeB⟩,⟨Xjk,Xsu,Xjk,Xjk⟩,(zu 61 1 [60,63,57] (by decide)),(R (R Xsv u8 8) u72 72)⟩⟩,⟨⟨⟨Xbp,(R Xsw u86 86),Xbp,Xbp⟩,⟨XeC,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),XeC,XeC⟩,⟨XeD,(R Xsx u64 64),XeD,XeD⟩,Xsy⟩,⟨⟨(R (R Xbq u16 16) u47 47),(zp true [19,31,35] [] 0 0 (by decide)),(R (R Xbq u16 16) u47 47),(R (R Xbq u16 16) u47 47)⟩,⟨(R u49 Xjl 49),(R Xsz u64 64),(R u49 Xjl 49),(R u49 Xjl 49)⟩,(zl 52 1 [53,54,60,36,20] (by decide)),XsA⟩,⟨⟨Xjm,(R XsB u124 124),Xjm,Xjm⟩,⟨XeE,(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u80 80),XeE,XeE⟩,(zu 57 0 [56,59,41] (by decide)),XsC⟩,⟨⟨(R Xjn u26 26),(zp false [17,20] [46] 0 1 (by decide)),(R Xjn u26 26),(R Xjn u26 26)⟩,⟨Xjo,(R XsD u94 94),Xjo,Xjo⟩,XsE,(R (R (R (zp true [7,21,41] [] 0 0 (by decide)) u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨(R (R Xjp u14 14) u26 26),XsF,(R (R Xjp u14 14) u26 26),(R (R Xjp u14 14) u26 26)⟩,⟨(R (R XeF u14 14) u26 26),(R (zp false [39,63] [40] 1 0 (by decide)) u64 64),(R (R XeF u14 14) u26 26),(R (R XeF u14 14) u26 26)⟩,bk49.2.1.2.1.1,XsG⟩,⟨⟨(R u113 Xbr 113),(R (R XsH u86 86) u124 124),(R u113 Xbr 113),(R u113 Xbr 113)⟩,⟨XeG,(zp false [6,20,51] [] 0 0 (by decide)),XeG,XeG⟩,(R u63 (zu 54 0 [50,62,22] (by decide)) 63),(R (R XsI u8 8) u72 72)⟩,⟨⟨Xbs,(zp false [3,17] [46] 0 1 (by decide)),Xbs,Xbs⟩,⟨(R u45 Xjq 45),(R (R (R XsJ u16 16) u80 80) u94 94),(R u45 Xjq 45),(R u45 Xjq 45)⟩,(R u63 bk43.2.2.2.2.1.2 63),(zp true [47,61] [32] 0 1 (by decide))⟩,⟨⟨(R (R u90 Xjr 90) u94 94),(zp false [18,30] [46] 0 1 (by decide)),(R (R u90 Xjr 90) u94 94),(R (R u90 Xjr 90) u94 94)⟩,⟨Xjs,(zp false [20,23,30] [] 0 0 (by decide)),Xjs,Xjs⟩,(zb 3 1 (by decide)),(R (R (zp true [7,26,35] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Xbt,(R (R (zp true [7,35,38] [] 0 0 (by decide)) u8 8) u72 72),Xbt,Xbt⟩,⟨XeH,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),XeH,XeH⟩,⟨(R (R (R XeI u16 16) u47 47) u64 64),(R XsL u64 64),(R (R (R XeI u16 16) u47 47) u64 64),(R (R (R XeI u16 16) u47 47) u64 64)⟩,XsM⟩,⟨⟨Xjt,(R XsN u87 87),Xjt,Xjt⟩,⟨(R u63 XeJ 63),(R (R XsO u16 16) u80 80),(R u63 XeJ 63),(R u63 XeJ 63)⟩,XsP,(zb 52 1 (by decide))⟩,⟨⟨Xbu,(R (zp true [22,35,55] [] 0 0 (by decide)) u87 87),Xbu,Xbu⟩,⟨XeK,(R (R (zp false [15,17,30] [] 0 0 (by decide)) u16 16) u80 80),XeK,XeK⟩,(R XsQ u64 64),(R XsR u124 124)⟩,⟨⟨XeL,(zp false [6,53] [40] 1 0 (by decide)),XeL,XeL⟩,⟨Xju,(R (R XsS u16 16) u80 80),Xju,Xju⟩,(R u63 bk45.2.2.2.2.1.2 63),(R (R (R XsU u8 8) u72 72) u87 87)⟩⟩,⟨⟨⟨(R Xbv u8 8),(R (R XsV u8 8) u72 72),(R Xbv u8 8),(R Xbv u8 8)⟩,⟨Xjv,(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),Xjv,Xjv⟩,⟨XeM,(R (zp false [23,57,63] [] 0 0 (by decide)) u64 64),XeM,XeM⟩,XsW⟩,⟨⟨XeN,(R XsX u124 124),XeN,XeN⟩,⟨(R (R XeO u16 16) u64 64),(zp false [3,20,33] [] 0 0 (by decide)),(R (R XeO u16 16) u64 64),(R (R XeO u16 16) u64 64)⟩,bk49.2.2.1.1.2.2,(zb 59 5 (by decide))⟩,⟨⟨Xbw,(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),Xbw,Xbw⟩,⟨(R XeP u47 47),(R (R (R XsY u16 16) u80 80) u94 94),(R XeP u47 47),(R XeP u47 47)⟩,XsZ,(R Xta u87 87)⟩,⟨⟨XeQ,(R (R (zp false [15,33] [40] 0 0 (by decide)) u16 16) u80 80),XeQ,XeQ⟩,⟨(R u107 XeR 107),Xtb,(R u107 XeR 107),(R u107 XeR 107)⟩,(R (R Xtc u94 94) u110 110),(R (R (zp true [7,19,38] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩,⟨⟨⟨(R Xbx u8 8),(R Xtd u87 87),(R Xbx u8 8),(R Xbx u8 8)⟩,⟨Xjw,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Xjw,Xjw⟩,⟨Xjx,(R (zp false [54,57,63] [] 0 0 (by decide)) u64 64),Xjx,Xjx⟩,Xte⟩,⟨⟨(R Xjy u80 80),(zp true [19,41,55] [] 0 0 (by decide)),(R Xjy u80 80),(R Xjy u80 80)⟩,⟨XeS,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),XeS,XeS⟩,(R (zl 53 0 [52,55,49,37,21] (by decide)) u38 38),(R (R Xtf u8 8) u72 72)⟩,⟨⟨Xby,(R Xtg u124 124),Xby,Xby⟩,⟨XeT,(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u80 80),XeT,XeT⟩,(R (zl 57 0 [56,59,61,49,25] (by decide)) u26 26),Xth⟩,⟨⟨(R u90 XeU 90),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R u90 XeU 90),(R u90 XeU 90)⟩,⟨Xjz,(zp false [17,51,54] [] 0 0 (by decide)),Xjz,Xjz⟩,(R Xti u127 127),(R (R (R (zp true [7,21,61] [] 0 0 (by decide)) u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u78 XjA 78),Xtj,(R u78 XjA 78),(R u78 XjA 78)⟩,⟨XeV,(zp false [51,57] [40] 1 0 (by decide)),XeV,XeV⟩,bk113.2.1.2.2.1,(zb 42 4 (by decide))⟩,⟨⟨(R (R Xbz u66 66) u86 86),(R (zp true [21,55,61] [] 0 0 (by decide)) u86 86),(R (R Xbz u66 66) u86 86),(R (R Xbz u66 66) u86 86)⟩,⟨XeW,(zp false [6,23,33] [] 0 0 (by decide)),XeW,XeW⟩,(R Xtl u127 127),(R (R (zp true [7,41] [32] 0 0 (by decide)) u8 8) u72 72)⟩,⟨⟨XbA,(zp false [3,24] [40] 1 0 (by decide)),XbA,XbA⟩,⟨(R u109 XjB 109),(R (R (R Xtm u16 16) u80 80) u94 94),(R u109 XjB 109),(R u109 XjB 109)⟩,(R u63 bk43.2.2.2.2.2.1 63),(R (R Xto u8 8) u72 72)⟩,⟨⟨(R (R u90 XjC 90) u94 94),(zp false [18,53] [40] 1 0 (by decide)),(R (R u90 XjC 90) u94 94),(R (R u90 XjC 90) u94 94)⟩,⟨bk109.1.2.1.2.2.2,(R Xtp u64 64),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 9 0 (by decide)),(R (R (R Xtq u8 8) u72 72) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 XjE 1),(R (R Xtr u8 8) u72 72),(R u1 XjE 1),(R u1 XjE 1)⟩,⟨XjF,(zp false [20,27] [46] 0 1 (by decide)),XjF,XjF⟩,⟨bk109.2.1.2.1.1,(R Xts u94 94),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,Xtt⟩,⟨⟨(R u90 (R u78 XeX 78) 90),(zp true [11,41,61] [] 0 0 (by decide)),(R u90 (R u78 XeX 78) 90),(R u90 (R u78 XeX 78) 90)⟩,⟨XeY,(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),XeY,XeY⟩,bk113.2.1.1.1.2.2,Xtv⟩,⟨⟨XjH,(R (zp true [22,26,61] [] 0 0 (by decide)) u87 87),XjH,XjH⟩,⟨XeZ,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),XeZ,XeZ⟩,Xtw,(R (R (R (zp true [7,59] [16] 1 0 (by decide)) u8 8) u72 72) u124 124)⟩,⟨⟨(R XjI u6 6),(zp false [3,51] [46] 0 1 (by decide)),(R XjI u6 6),(R XjI u6 6)⟩,⟨Xfa,(R (R Xtx u16 16) u80 80),Xfa,Xfa⟩,(R Xty u64 64),(R (R Xtz u8 8) u72 72)⟩⟩,⟨⟨⟨XjJ,(R (R XtA u8 8) u72 72),XjJ,XjJ⟩,⟨Xfb,(zp false [23,53] [40] 1 0 (by decide)),Xfb,Xfb⟩,⟨(R (R Xfc u80 80) u110 110),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R (R Xfc u80 80) u110 110),(R (R Xfc u80 80) u110 110)⟩,(zb 21 0 (by decide))⟩,⟨⟨XjK,XtB,XjK,XjK⟩,⟨XjL,(zp false [3,17,18] [] 0 0 (by decide)),XjL,XjL⟩,(zl 51 0 [49,55,59,35,19] (by decide)),XtC⟩,⟨⟨XbB,(R XtD u87 87),XbB,XbB⟩,⟨(R u109 (R u102 XjM 102) 109),(R (R (zp false [15,17,57] [] 0 0 (by decide)) u16 16) u80 80),(R u109 (R u102 XjM 102) 109),(R u109 (R u102 XjM 102) 109)⟩,(zu 55 1 [54,51,23] (by decide)),(R XtE u86 86)⟩,⟨⟨XjN,(R (R (zp false [15,17] [40] 1 0 (by decide)) u16 16) u80 80),XjN,XjN⟩,⟨Xfd,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Xfd,Xfd⟩,bk109.2.2.1.2.1,(R (R XtF u8 8) u72 72)⟩⟩,⟨⟨⟨XjO,(zp true [11,14,35] [] 0 0 (by decide)),XjO,XjO⟩,⟨(R Xfe u124 124),(zp false [27,54] [40] 1 0 (by decide)),(R Xfe u124 124),(R Xfe u124 124)⟩,⟨Xff,(R XtG u94 94),Xff,Xff⟩,(zb 29 0 (by decide))⟩,⟨⟨(R u109 (R u78 XjP 78) 109),(zp true [19,26,28] [] 0 0 (by decide)),(R u109 (R u78 XjP 78) 109),(R u109 (R u78 XjP 78) 109)⟩,⟨Xfg,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),Xfg,Xfg⟩,bk113.2.2.1.2.1,XtI⟩,⟨⟨XbC,XtJ,XbC,XbC⟩,⟨XjQ,(R (R XtK u16 16) u80 80),XjQ,XjQ⟩,bk49.2.2.2.2.2.2,(R (zp true [22,55] [32] 0 1 (by decide)) u87 87)⟩,⟨⟨(R (R (R Xfh u72 72) u86 86) u87 87),(R (R (zp false [15,53] [40] 1 0 (by decide)) u16 16) u80 80),(R (R (R Xfh u72 72) u86 86) u87 87),(R (R (R Xfh u72 72) u86 86) u87 87)⟩,⟨Xfi,XtL,Xfi,Xfi⟩,(R (R u63 (R XtM u47 47) 63) u64 64),(R (R (zp true [7,19,61] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩,⟨⟨⟨XjR,(R XtN u87 87),XjR,XjR⟩,⟨(R XjS u94 94),(R (zp false [30,63] [40] 1 0 (by decide)) u64 64),(R XjS u94 94),(R XjS u94 94)⟩,bk113.1.2.2.2.2.1,XtP⟩,⟨⟨(R u49 XbD 49),(zp true [19,55,61] [] 0 0 (by decide)),(R u49 XbD 49),(R u49 XbD 49)⟩,⟨(R u102 XjT 102),(R (R (zp false [6,15,54] [] 0 0 (by decide)) u16 16) u80 80),(R u102 XjT 102),(R u102 XjT 102)⟩,(R u102 XtQ 102),(R (R (R XtR u8 8) u72 72) u87 87)⟩,⟨⟨XbE,(R (zp true [35,55,59] [] 0 0 (by decide)) u124 124),XbE,XbE⟩,⟨XjU,(R (R XtS u16 16) u80 80),XjU,XjU⟩,(R u90 XtT 90),XtU⟩,⟨⟨(R u90 Xfj 90),(zp false [17,53] [46] 0 1 (by decide)),(R u90 Xfj 90),(R u90 Xfj 90)⟩,⟨Xfk,XtV,Xfk,Xfk⟩,(zb 0 3 (by decide)),(R (R (R (zp true [7,22,41] [] 0 0 (by decide)) u8 8) u72 72) u87 87)⟩⟩⟩,⟨⟨⟨⟨XjV,(R (R XtW u8 8) u72 72),XjV,XjV⟩,⟨XjW,(zp false [20,51] [46] 0 1 (by decide)),XjW,XjW⟩,⟨Xfl,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Xfl,Xfl⟩,XtX⟩,⟨⟨XjX,(R (zp true [14,19,22] [] 0 0 (by decide)) u87 87),XjX,XjX⟩,⟨Xfm,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),Xfm,Xfm⟩,XtY,(zb 48 0 (by decide))⟩,⟨⟨XbF,(R (zp true [22,28,41] [] 0 0 (by decide)) u87 87),XbF,XbF⟩,⟨XjY,(R (R (zp false [9,15,20] [] 0 0 (by decide)) u16 16) u80 80),XjY,XjY⟩,XtZ,Xua⟩,⟨⟨XjZ,(R (R (zp false [6,15] [46] 0 1 (by decide)) u16 16) u80 80),XjZ,XjZ⟩,⟨(R Xka u110 110),(R (R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),(R Xka u110 110),(R Xka u110 110)⟩,(R Xub u64 64),(R (R Xuc u8 8) u72 72)⟩⟩,⟨⟨⟨Xkb,(R (R Xud u8 8) u72 72),Xkb,Xkb⟩,⟨Xfn,(R (zp false [23,63] [40] 1 0 (by decide)) u64 64),Xfn,Xfn⟩,⟨Xkc,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Xkc,Xkc⟩,(zb 24 0 (by decide))⟩,⟨⟨(R XbG u16 16),Xue,(R XbG u16 16),(R XbG u16 16)⟩,⟨(R (R Xkd u87 87) u127 127),(zp false [3,17,33] [] 0 0 (by decide)),(R (R Xkd u87 87) u127 127),(R (R Xkd u87 87) u127 127)⟩,Xuf,(zb 57 4 (by decide))⟩,⟨⟨Xke,(R (zp true [22,47,55] [] 0 0 (by decide)) u87 87),Xke,Xke⟩,⟨(R u102 Xfo 102),(R (R (R Xug u16 16) u80 80) u94 94),(R u102 Xfo 102),(R u102 Xfo 102)⟩,(zu 55 1 [53,51,63] (by decide)),(R (zp true [19,59] [16] 1 0 (by decide)) u124 124)⟩,⟨⟨Xfp,(R (R (zp false [15,23] [40] 1 0 (by decide)) u16 16) u80 80),Xfp,Xfp⟩,⟨Xkf,(zp false [17,20,27] [] 0 0 (by decide)),Xkf,Xkf⟩,(R Xuh u64 64),(R (R Xui u8 8) u72 72)⟩⟩,⟨⟨⟨(R XbH u66 66),Xuj,(R XbH u66 66),(R XbH u66 66)⟩,⟨Xfq,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),Xfq,Xfq⟩,⟨(R u113 Xfr 113),(R (R Xuk u64 64) u94 94),(R u113 Xfr 113),(R u113 Xfr 113)⟩,Xkg⟩,⟨⟨(R u78 (R u70 Xkh 70) 78),(zp true [19,28,35] [] 0 0 (by decide)),(R u78 (R u70 Xkh 70) 78),(R u78 (R u70 Xkh 70) 78)⟩,⟨(R (R Xki u80 80) u94 94),(R Xul u94 94),(R (R Xki u80 80) u94 94),(R (R Xki u80 80) u94 94)⟩,bk113.2.2.1.2.2.1,Xum⟩,⟨⟨XbI,(zp true [28,35,41] [] 0 0 (by decide)),XbI,XbI⟩,⟨Xfs,(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u80 80),Xfs,Xfs⟩,Xun,(zp true [26,61] [32] 0 1 (by decide))⟩,⟨⟨Xft,(R (R (R (zp false [15,63] [40] 1 0 (by decide)) u16 16) u64 64) u80 80),Xft,Xft⟩,⟨Xfu,(R Xuo u94 94),Xfu,Xfu⟩,Xup,(R (R (R Xuq u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨Xkj,Xur,Xkj,Xkj⟩,⟨Xfv,(zp false [39,53] [40] 1 0 (by decide)),Xfv,Xfv⟩,bk113.1.2.2.2.2.2,(zb 39 1 (by decide))⟩,⟨⟨(R u113 XbJ 113),(R (zp true [21,26,28] [] 0 0 (by decide)) u86 86),(R u113 XbJ 113),(R u113 XbJ 113)⟩,⟨Xfw,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Xfw,Xfw⟩,(R u63 Xus 63),(R (R Xut u8 8) u72 72)⟩,⟨⟨(R (R (R XbK u69 69) u86 86) u87 87),(R (zp true [55,59,61] [] 0 0 (by decide)) u124 124),(R (R (R XbK u69 69) u86 86) u87 87),(R (R (R XbK u69 69) u86 86) u87 87)⟩,⟨(R u102 Xfx 102),(R (R Xuu u16 16) u80 80),(R u102 Xfx 102),(R u102 Xfx 102)⟩,(R u90 (zu 57 1 [61,41,25] (by decide)) 90),Xuv⟩,⟨⟨(R u90 Xkk 90),(zp false [18,23] [46] 0 1 (by decide)),(R u90 Xkk 90),(R u90 Xkk 90)⟩,⟨Xkl,(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),Xkl,Xkl⟩,Xkg,(R (R (R Xuw u8 8) u72 72) u87 87)⟩⟩⟩,⟨⟨⟨⟨Xkm,(R (R Xux u8 8) u72 72),Xkm,Xkm⟩,⟨Xfy,(zp false [23,24] [40] 1 0 (by decide)),Xfy,Xfy⟩,⟨Xfz,(R Xuy u64 64),Xfz,Xfz⟩,(zb 17 5 (by decide))⟩,⟨⟨Xkn,(R Xuz u86 86),Xkn,Xkn⟩,⟨(R u63 XfA 63),(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u80 80),(R u63 XfA 63),(R u63 XfA 63)⟩,XuA,(zb 51 1 (by decide))⟩,⟨⟨(R Xko u87 87),(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),(R Xko u87 87),(R Xko u87 87)⟩,⟨XfB,(R (R XuB u16 16) u80 80),XfB,XfB⟩,(zu 55 0 [51,39,23] (by decide)),XuC⟩,⟨⟨XbL,(zp false [6,27] [46] 0 1 (by decide)),XbL,XbL⟩,⟨XfC,(R (R (R XuD u16 16) u64 64) u80 80),XfC,XfC⟩,bk45.2.2.2.1.1,(R (R XuF u8 8) u72 72)⟩⟩,⟨⟨⟨Xkp,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u8 8) u72 72),Xkp,Xkp⟩,⟨(R u90 XfD 90),(zp false [24,51] [40] 1 0 (by decide)),(R u90 XfD 90),(R u90 XfD 90)⟩,⟨Xkq,(R (zp false [23,39,63] [] 0 0 (by decide)) u64 64),Xkq,Xkq⟩,(zb 24 4 (by decide))⟩,⟨⟨Xkr,XuG,Xkr,Xkr⟩,⟨XfE,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),XfE,XfE⟩,(R XuH u124 124),XuI⟩,⟨⟨XbM,(R XuJ u124 124),XbM,XbM⟩,⟨(R (R u102 XfF 102) u110 110),(R (R XuK u16 16) u80 80),(R (R u102 XfF 102) u110 110),(R (R u102 XfF 102) u110 110)⟩,XuL,(R (R (zp true [21,59] [16] 0 0 (by decide)) u86 86) u124 124)⟩,⟨⟨XfG,(R (R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u80 80) u94 94),XfG,XfG⟩,⟨XfH,(zp false [17,20,51] [] 0 0 (by decide)),XfH,XfH⟩,(zu 61 1 [60,63,53] (by decide)),(R (R XuM u8 8) u72 72)⟩⟩,⟨⟨⟨Xks,(R XuN u86 86),Xks,Xks⟩,⟨Xkt,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Xkt,Xkt⟩,⟨XfI,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),XfI,XfI⟩,XuO⟩,⟨⟨(R (R XbN u16 16) u47 47),(R XuP u124 124),(R (R XbN u16 16) u47 47),(R (R XbN u16 16) u47 47)⟩,⟨(R u113 XfJ 113),(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),(R u113 XfJ 113),(R u113 XfJ 113)⟩,XuQ,XuR⟩,⟨⟨XbO,(zp true [28,38,47] [] 0 0 (by decide)),XbO,XbO⟩,⟨XfK,(R (R XuS u16 16) u80 80),XfK,XfK⟩,XuT,(zp true [28,47] [16] 0 0 (by decide))⟩,⟨⟨(R Xku u26 26),(zp false [17,23] [40] 1 0 (by decide)),(R Xku u26 26),(R Xku u26 26)⟩,⟨Xkv,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Xkv,Xkv⟩,(R (R XuU u124 124) u127 127),(R (R (R (zp true [7,21,47] [] 0 0 (by decide)) u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨(R Xkw u26 26),XuV,(R Xkw u26 26),(R Xkw u26 26)⟩,⟨XfL,(zp false [51,53] [40] 1 0 (by decide)),XfL,XfL⟩,bk49.2.1.1.2.2.2,(zb 41 5 (by decide))⟩,⟨⟨XbP,(R (zp true [21,26,61] [] 0 0 (by decide)) u86 86),XbP,XbP⟩,⟨XfM,(zp false [6,20,54] [] 0 0 (by decide)),XfM,XfM⟩,(R u63 XuX 63),(R (R (zp true [7,38] [32] 0 1 (by decide)) u8 8) u72 72)⟩,⟨⟨XbQ,(zp false [3,18] [40] 1 0 (by decide)),XbQ,XbQ⟩,⟨(R u109 Xkx 109),(R (R (R XuY u16 16) u80 80) u94 94),(R u109 Xkx 109),(R u109 Xkx 109)⟩,bk43.2.2.2.1.2.1,(R Xva u124 124)⟩,⟨⟨(R (R u90 XfN 90) u94 94),(zp false [18,33] [40] 1 0 (by decide)),(R (R u90 XfN 90) u94 94),(R (R u90 XfN 90) u94 94)⟩,⟨(R (R u45 Xky 45) u47 47),(zp false [20,23,39] [] 0 0 (by decide)),(R (R u45 Xky 45) u47 47),(R (R u45 Xky 45) u47 47)⟩,Xvb,(R (R (zp true [7,26,41] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨XbR,(R (R (zp true [7,35,41] [] 0 0 (by decide)) u8 8) u72 72),XbR,XbR⟩,⟨XfO,(zp false [23,30] [40] 1 0 (by decide)),XfO,XfO⟩,⟨(R (R (R XfP u16 16) u47 47) u64 64),(R Xvc u64 64),(R (R (R XfP u16 16) u47 47) u64 64),(R (R (R XfP u16 16) u47 47) u64 64)⟩,Xvd⟩,⟨⟨Xkz,(R Xve u87 87),Xkz,Xkz⟩,⟨(R u63 XfQ 63),(R (R Xvf u16 16) u80 80),(R u63 XfQ 63),(R u63 XfQ 63)⟩,(zl 51 0 [50,49,55,59,35] (by decide)),(zb 53 5 (by decide))⟩,⟨⟨(R XbS u87 87),(R (R (zp true [22,35,59] [] 0 0 (by decide)) u87 87) u124 124),(R XbS u87 87),(R XbS u87 87)⟩,⟨XkA,(R (R Xvg u16 16) u80 80),XkA,XkA⟩,(zu 55 1 [54,53,51] (by decide)),(zp true [11,61] [16] 0 0 (by decide))⟩,⟨⟨XfR,(zp false [6,54] [46] 0 1 (by decide)),XfR,XfR⟩,⟨XfS,(R (R (R Xvh u16 16) u64 64) u80 80),XfS,XfS⟩,bk109.2.2.2.1.2.1,(R (R Xvi u8 8) u72 72)⟩⟩,⟨⟨⟨XbT,(R (R (R Xvj u8 8) u72 72) u124 124),XbT,XbT⟩,⟨(R u90 XfT 90),(zp false [27,33] [40] 1 0 (by decide)),(R u90 XfT 90),(R u90 XfT 90)⟩,⟨XkB,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),XkB,XkB⟩,(zb 26 4 (by decide))⟩,⟨⟨XkC,(R (zp true [19,22,26] [] 0 0 (by decide)) u87 87),XkC,XkC⟩,⟨(R (R XfU u16 16) u64 64),(zp false [3,20,51] [] 0 0 (by decide)),(R (R XfU u16 16) u64 64),(R (R XfU u16 16) u64 64)⟩,bk49.2.2.1.1.1,Xvk⟩,⟨⟨XbU,(zp true [26,35,61] [] 0 0 (by decide)),XbU,XbU⟩,⟨(R XkD u47 47),(R (R Xvl u16 16) u80 80),(R XkD u47 47),(R XkD u47 47)⟩,Xvm,(R (zp true [22,31] [32] 0 1 (by decide)) u87 87)⟩,⟨⟨(R XkE u8 8),(R (R (zp false [15,33] [40] 1 0 (by decide)) u16 16) u80 80),(R XkE u8 8),(R XkE u8 8)⟩,⟨XfV,(R Xvn u94 94),XfV,XfV⟩,(R (R Xvo u94 94) u110 110),(R (R (zp true [7,19,41] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩,⟨⟨⟨XkF,(R Xvp u87 87),XkF,XkF⟩,⟨XkG,(R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94),XkG,XkG⟩,bk49.1.2.1.1.2.2,Xvr⟩,⟨⟨(R XkH u80 80),(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),(R XkH u80 80),(R XkH u80 80)⟩,⟨XkI,(R (R (zp false [6,15,18] [] 0 0 (by decide)) u16 16) u80 80),XkI,XkI⟩,(R u102 Xvs 102),(R (R (zp true [7,19] [16] 1 0 (by decide)) u8 8) u72 72)⟩,⟨⟨XkJ,(zp true [31,38,55] [] 0 0 (by decide)),XkJ,XkJ⟩,⟨(R (R XkK u8 8) u38 38),(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u80 80),(R (R XkK u8 8) u38 38),(R (R XkK u8 8) u38 38)⟩,(R (zl 57 0 [56,59,49,41,25] (by decide)) u26 26),(zp true [31,41] [32] 0 1 (by decide))⟩,⟨⟨XkL,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),XkL,XkL⟩,⟨XkM,(R Xvt u64 64),XkM,XkM⟩,(R (R Xvu u124 124) u127 127),(R (R (R Xvv u8 8) u72 72) u87 87)⟩⟩,⟨⟨⟨(R u90 (R u78 XkN 78) 90),(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),(R u90 (R u78 XkN 78) 90),(R u90 (R u78 XkN 78) 90)⟩,⟨(R u63 XfW 63),(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),(R u63 XfW 63),(R u63 XfW 63)⟩,bk113.2.1.2.1.2.1,(zb 44 0 (by decide))⟩,⟨⟨XkO,(R Xvx u87 87),XkO,XkO⟩,⟨XkP,(zp false [6,23,54] [] 0 0 (by decide)),XkP,XkP⟩,(R (R Xvy u87 87) u127 127),(R (R (zp true [7,41] [32] 0 1 (by decide)) u8 8) u72 72)⟩,⟨⟨XbV,(zp false [3,27] [40] 1 0 (by decide)),XbV,XbV⟩,⟨XkQ,(R (R (R Xvz u16 16) u80 80) u94 94),XkQ,XkQ⟩,bk107.2.2.1.2.2.2,(R (R XvB u8 8) u72 72)⟩,⟨⟨XkR,(zp false [18,54] [46] 0 1 (by decide)),XkR,XkR⟩,⟨bk109.1.2.2.1.1,(R XvC u94 94),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 9 3 (by decide)),(R (R XvD u8 8) u72 72)⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (init4 good) p19972 ok19972)
  · have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
    have u77 := (R (R (R (R u78 (R (zl 13 1 [12,15,5,29,45] (by decide)) u70 70) 78) u80 80) u94 94) u110 110)
    have u74 := (R (R (R (R u78 (R (zl 13 1 [15,9,5,29,45] (by decide)) u70 70) 78) u80 80) u94 94) u110 110)
    have u111 := (R u109 (R u77 (zu 44 1 [46,12] (by decide)) 77) 109)
    have u105 := (R u109 (R u77 (zu 44 1 [40,12] (by decide)) 77) 109)
    have u101 := (R u109 (R u77 (zu 44 1 [36,12] (by decide)) 77) 109)
    have u125 := (R u109 (R u77 (zu 44 1 [60,12] (by decide)) 77) 109)
    have u73 := (R u77 (R u74 (R u65 (zu 8 1 [9,12,0] (by decide)) 65) 74) 77)
    have u10 := (R u74 XdC 74)
    have u76 := (R u90 (R u78 (R u74 XbW 74) 78) 90)
    have u66 := (R u90 (R u78 (R u74 (zu 9 1 [13,1,25] (by decide)) 74) 78) 90)
    have u106 := (R u90 (R u78 (R u74 XeX 74) 78) 90)
    have u13 := (R u77 XeN 77)
    have u79 := (R u109 (R u78 (R u77 Xeb 77) 78) 109)
    have u69 := (R u109 (R u78 (R u77 (zu 12 1 [13,4,44] (by decide)) 77) 78) 109)
    have u93 := (R u109 (R u78 (R u77 Xcr 77) 78) 109)
    have good : Claims4 f s14082 := ⟨⟨⟨⟨⟨⟨Xaa,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),Xaa,Xaa⟩,(R (R (R Xdi u79 79) u93 93) u127 127),bk45.2.2.2.1.1,(R Xpm u8 8)⟩,⟨⟨(R (R Xay u16 16) u47 47),(R (R (R XrZ u16 16) u80 80) u94 94),(R (R Xay u16 16) u47 47),(R (R Xay u16 16) u47 47)⟩,XeE,Xkg,(R (R Xtj u76 76) u106 106)⟩,⟨⟨(R (R (R XkT u69 69) u87 87) u93 93),(R Xts u94 94),(R (R (R XkT u69 69) u87 87) u93 93),(R (R (R XkT u69 69) u87 87) u93 93)⟩,(R (R (R Xfc u80 80) u110 110) u111 111),(R (R Xua u76 76) u79 79),(R (zp true [19,28,47] [] 0 0 (by decide)) u93 93)⟩,⟨Xft,XqF,(R (R XvB u8 8) u76 76),(R (R Xna u93 93) u124 124)⟩⟩,⟨⟨⟨XkU,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),XkU,XkU⟩,(R (R Xcs u80 80) u94 94),Xup,(R (zp true [11,19,21] [] 0 0 (by decide)) u76 76)⟩,⟨⟨Xag,(R (R XrD u16 16) u80 80),Xag,Xag⟩,(R u102 (zu 39 1 [37,55,7] (by decide)) 102),(zb 41 2 (by decide)),(R (zp true [14,19,55] [] 0 0 (by decide)) u79 79)⟩,⟨⟨XaB,(zp false [27,30,51] [] 0 0 (by decide)),XaB,XaB⟩,XcA,(R (zp true [11,61] [16] 1 0 (by decide)) u76 76),(R (zp true [21,22,61] [] 0 0 (by decide)) u87 87)⟩,⟨Xfy,(R u63 XuX 63),(R (R Xvi u8 8) u79 79),(zp true [31,47,61] [] 0 0 (by decide))⟩⟩,⟨⟨⟨XkV,(R (zp false [6,30,63] [] 0 0 (by decide)) u64 64),XkV,XkV⟩,XbX,(zb 5 4 (by decide)),(R Xsw u76 76)⟩,⟨⟨Xbj,XrJ,Xbj,Xbj⟩,Xcp,XtC,(R (R (R (zp true [14,22,59] [] 0 0 (by decide)) u79 79) u87 87) u124 124)⟩,⟨⟨Xao,(zp false [39,51,54] [] 0 0 (by decide)),Xao,Xao⟩,bk49.2.1.2.1.2.1,(zp true [21,31] [32] 0 1 (by decide)),(zp true [21,35,55] [] 0 0 (by decide))⟩,⟨(R u90 XfT 90),Xrh,(R (R XrS u8 8) u93 93),(R (R Xmq u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R XkW u70 70) u80 80),(R (R Xvl u16 16) u80 80),(R (R XkW u70 70) u80 80),(R (R XkW u70 70) u80 80)⟩,XcW,Xqk,(R (zp true [11,26,55] [] 0 0 (by decide)) u76 76)⟩,⟨⟨XkX,(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),XkX,XkX⟩,(R (R (R Xcj u76 76) u106 106) u124 124),Xum,(R Xof u79 79)⟩,⟨XdN,Xmr,XmE,(R (zp true [22,31,61] [] 0 0 (by decide)) u87 87)⟩,⟨XcS,(R u90 XtT 90),(R XvD u8 8),(R (R (R (zp false [5,15,20] [] 0 0 (by decide)) u16 16) u70 70) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Xal 65) u66 66) u69 69) u73 73),(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),(R (R (R (R u65 Xal 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Xal 65) u66 66) u69 69) u73 73)⟩,XeA,(R XnA u64 64),(R Xoe u8 8)⟩,⟨⟨(R u49 XaN 49),(R (R (R Xqh u16 16) u64 64) u80 80),(R u49 XaN 49),(R u49 XaN 49)⟩,XeT,Xoo,(R (R (zp true [11,38,41] [] 0 0 (by decide)) u76 76) u106 106)⟩,⟨⟨XkY,(zp false [20,30,33] [] 0 0 (by decide)),XkY,XkY⟩,Xdv,(R (R XpN u76 76) u87 87),(R XuP u124 124)⟩,⟨(R u90 (R u74 Xeu 74) 90),XoX,(R (R (R Xtz u8 8) u76 76) u93 93),(R (R (zp true [28,41,47] [] 0 0 (by decide)) u93 93) u106 106)⟩⟩,⟨⟨⟨Xbn,(R (R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u70 70) u94 94),Xbn,Xbn⟩,(R u113 XfJ 113),(R (R XuU u124 124) u127 127),(R Xpv u76 76)⟩,⟨⟨Xan,(R (R (zp false [15,39,57] [] 0 0 (by decide)) u16 16) u80 80),Xan,Xan⟩,(zu 39 1 [47,55,7] (by decide)),Xga,(R (R XnX u79 79) u93 93)⟩,⟨⟨XkZ,(R XtG u94 94),XkZ,XkZ⟩,bk49.1.2.2.1.2.1,(R (R (zp true [14,28] [32] 0 1 (by decide)) u79 79) u93 93),(R Xox u93 93)⟩,⟨XfO,(R (R Xmk u87 87) u127 127),(R (R (R XtF u8 8) u79 79) u106 106),(R (zp true [38,41,47] [] 0 0 (by decide)) u106 106)⟩⟩,⟨⟨⟨(R (R (R Xla u8 8) u14 14) u38 38),(R (R XoK u16 16) u80 80),(R (R (R Xla u8 8) u14 14) u38 38),(R (R (R Xla u8 8) u14 14) u38 38)⟩,Xdf,XqW,(R (R Xom u76 76) u124 124)⟩,⟨⟨Xbo,Xok,Xbo,Xbo⟩,(R (R u107 (R XeR u105 105) 107) u111 111),Xsq,(R (zp true [14,26,61] [] 0 0 (by decide)) u79 79)⟩,⟨⟨Xaw,(R XqE u64 64),Xaw,Xaw⟩,bk113.2.1.2.2.1,(R (R (zp true [22,59] [32] 0 1 (by decide)) u87 87) u124 124),(R (R (zp true [21,41,59] [] 0 0 (by decide)) u106 106) u124 124)⟩,⟨(R Xdy u13 13),Xny,(R Xot u8 8),(R Xmv u64 64)⟩⟩,⟨⟨⟨XaG,(R (R XtK u16 16) u80 80),XaG,XaG⟩,(R (R u102 (R (R (zl 37 1 [36,39,45,53,5] (by decide)) u70 70) u101 101) 102) u110 110),(zb 20 0 (by decide)),(R (R Xqd u76 76) u93 93)⟩,⟨⟨XbO,XtV,XbO,XbO⟩,XcH,XuR,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u79 79) u106 106)⟩,⟨(zu 23 1 [21,19,55] (by decide)),Xuf,(zp true [35,55] [32] 0 1 (by decide)),(R (zp true [26,28,55] [] 0 0 (by decide)) u93 93)⟩,⟨(R u63 Xde 63),bk43.2.2.2.1.2.1,(R (R Xtr u8 8) u93 93),(R (R (R (zp false [5,15,30] [] 0 0 (by decide)) u16 16) u70 70) u80 80)⟩⟩⟩,⟨⟨⟨⟨Xlb,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),Xlb,Xlb⟩,(R XcN u64 64),(R (R (R Xvo u94 94) u110 110) u125 125),(R Xmt u8 8)⟩,⟨⟨(R u113 Xbr 113),(R (R (R XqQ u16 16) u80 80) u94 94),(R u113 Xbr 113),(R u113 Xbr 113)⟩,(R u102 (zu 39 1 [38,37,7] (by decide)) 102),Xrw,(R (zp true [11,47,55] [] 0 0 (by decide)) u76 76)⟩,⟨⟨XaZ,(R Xuy u64 64),XaZ,XaZ⟩,XeM,(R (zp true [11,35] [32] 0 1 (by decide)) u76 76),(R XpH u87 87)⟩,⟨XcR,(R u102 Xni 102),(R (R (R Xuc u8 8) u76 76) u106 106),(R (zp true [28,47,61] [] 0 0 (by decide)) u93 93)⟩⟩,⟨⟨⟨Xlc,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u64 64) u70 70),Xlc,Xlc⟩,(R (R Xes u66 66) u106 106),(R (R Xvu u124 124) u127 127),(R (zp true [11,19,47] [] 0 0 (by decide)) u76 76)⟩,⟨⟨(R XbS u87 87),(R (R (R XuD u16 16) u64 64) u80 80),(R XbS u87 87),(R XbS u87 87)⟩,(R Xfa u10 10),(zb 47 3 (by decide)),(R (R (zp true [14,21,41] [] 0 0 (by decide)) u79 79) u106 106)⟩,⟨⟨Xld,(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),Xld,Xld⟩,bk113.1.2.2.1.2.1,(R (R XmS u79 79) u106 106),(R (zp true [21,28,61] [] 0 0 (by decide)) u93 93)⟩,⟨Xfb,Xpi,(R (R Xui u8 8) u79 79),(R (R (zp true [41,59,61] [] 0 0 (by decide)) u106 106) u124 124)⟩⟩,⟨⟨⟨XaY,(R (R Xnx u16 16) u80 80),XaY,XaY⟩,(zu 35 1 [33,43,51] (by decide)),XtX,(R (R XoU u76 76) u87 87)⟩,⟨⟨Xbw,Xrr,Xbw,Xbw⟩,Xee,Xvk,(R (R (zp true [14,28,47] [] 0 0 (by decide)) u79 79) u93 93)⟩,⟨XdZ,bk113.2.1.1.2.2.2,(R (zp true [28,38] [32] 0 1 (by decide)) u93 93),(R Xmj u87 87)⟩,⟨Xfv,Xqy,(R (R Xpb u8 8) u87 87),(R Xul u94 94)⟩⟩,⟨⟨⟨Xle,(R (R XnH u16 16) u80 80),Xle,Xle⟩,(R XeP u47 47),Xqt,(R (R (zp true [11,28,55] [] 0 0 (by decide)) u76 76) u93 93)⟩,⟨⟨Xaz,(R Xsc u64 64),Xaz,Xaz⟩,Xfz,(R (R XrY u8 8) u93 93),(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124)⟩,⟨(zu 23 1 [19,31,7] (by decide)),(zl 51 1 [50,49,55,35,19] (by decide)),(R Xsb u106 106),(R XuJ u124 124)⟩,⟨Xds,(zu 59 0 [58,57,27] (by decide)),(R XtW u8 8),(R (R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u70 70) u80 80)⟩⟩⟩,⟨⟨⟨⟨XbR,(R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u70 70),XbR,XbR⟩,(R (R (zl 31 0 [29,27,23,15,63] (by decide)) u16 16) u64 64),(R (R u63 (R XtM u47 47) 63) u64 64),(R (R (R (zp true [11,14,28] [] 0 0 (by decide)) u76 76) u79 79) u93 93)⟩,⟨⟨(R Xlf u26 26),(R (R (zp false [15,30,39] [] 0 0 (by decide)) u16 16) u80 80),(R Xlf u26 26),(R Xlf u26 26)⟩,(R u102 Xet 102),XrV,(R (zp true [14,19,21] [] 0 0 (by decide)) u79 79)⟩,⟨⟨XbV,(zp false [23,27,51] [] 0 0 (by decide)),XbV,XbV⟩,Xff,(R Xob u76 76),(R (R (zp true [21,22,41] [] 0 0 (by decide)) u87 87) u106 106)⟩,⟨(zu 26 1 [30,18,10] (by decide)),XrX,(R (R XuF u8 8) u76 76),(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124)⟩⟩,⟨⟨⟨(R (R XaL u66 66) u76 76),(R (R (zp false [6,15,39] [] 0 0 (by decide)) u16 16) u80 80),(R (R XaL u66 66) u76 76),(R (R XaL u66 66) u76 76)⟩,XfM,Xvb,(R (R (zp true [11,21,22] [] 0 0 (by decide)) u76 76) u87 87)⟩,⟨⟨XbB,(R (R (R Xvh u16 16) u64 64) u80 80),XbB,XbB⟩,XfC,Xoa,(R (zp true [14,21,61] [] 0 0 (by decide)) u79 79)⟩,⟨⟨(R (R Xlg u70 70) u94 94),(R (R XpW u64 64) u94 94),(R (R Xlg u70 70) u94 94),(R (R Xlg u70 70) u94 94)⟩,bk113.1.2.2.2.1,(R Xps u79 79),(zp true [21,31,47] [] 0 0 (by decide))⟩,⟨Xfn,Xsi,(R XmA u8 8),(R (R Xsh u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R (R Xbd u69 69) u79 79) u87 87),(R (R (R (zp false [15,18,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),(R (R (R Xbd u69 69) u79 79) u87 87),(R (R (R Xbd u69 69) u79 79) u87 87)⟩,XcL,(zb 17 0 (by decide)),(R (R (zp true [11,26,28] [] 0 0 (by decide)) u76 76) u93 93)⟩,⟨⟨XbC,(R Xuo u94 94),XbC,XbC⟩,Xeq,(zb 61 2 (by decide)),(R XpQ u79 79)⟩,⟨Xdx,XuA,(R XqI u93 93),(R (R Xnp u87 87) u93 93)⟩,⟨XfL,(R (R Xun u105 105) u125 125),(R (R Xuw u8 8) u87 87),(R Xsz u64 64)⟩⟩,⟨⟨⟨(R XbG u16 16),(R (R XqH u16 16) u80 80),(R XbG u16 16),(R XbG u16 16)⟩,(R (R Xep u101 101) u111 111),XoP,(R (zp true [11,31,47] [] 0 0 (by decide)) u76 76)⟩,⟨⟨XaF,(R Xtp u64 64),XaF,XaF⟩,(R (R (R XfP u16 16) u47 47) u64 64),(R Xml u8 8),(R (zp true [19,26,41] [] 0 0 (by decide)) u106 106)⟩,⟨(R XcZ u87 87),bk49.2.2.1.2.1,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),(R (zp true [26,55,59] [] 0 0 (by decide)) u124 124)⟩,⟨(R u63 XdH 63),(R Xpk u64 64),(R Xmo u8 8),(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xlh,(R (R (zp false [5,17,63] [] 0 0 (by decide)) u64 64) u70 70),Xlh,Xlh⟩,(R (R (R (R Xem u79 79) u87 87) u93 93) u127 127),(R u63 bk45.2.2.2.2.1.2 63),(R (R XrF u8 8) u124 124)⟩,⟨⟨(R (R Xli u13 13) u47 47),(R (R Xuu u16 16) u80 80),(R (R Xli u13 13) u47 47),(R (R Xli u13 13) u47 47)⟩,XfK,XnC,(R (zp true [11,35,47] [] 0 0 (by decide)) u76 76)⟩,⟨⟨Xlj,(R XmH u94 94),Xlj,Xlj⟩,(R (R (R Xco u80 80) u110 110) u111 111),(R (zp true [11,19] [16] 1 0 (by decide)) u76 76),(R (R XnD u93 93) u124 124)⟩,⟨(R u90 XeU 90),(zu 53 1 [52,55,61] (by decide)),(R (R Xmn u8 8) u76 76),(R XpB u93 93)⟩⟩,⟨⟨⟨Xbh,(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u94 94),Xbh,Xbh⟩,(R (R Xeo u80 80) u94 94),XnK,(R (R (zp true [11,19,22] [] 0 0 (by decide)) u76 76) u87 87)⟩,⟨⟨XaH,(R (R Xnr u16 16) u80 80),XaH,XaH⟩,XcF,XsG,(R (R (zp true [14,19,59] [] 0 0 (by decide)) u79 79) u124 124)⟩,⟨⟨Xlk,(R (zp false [27,30,63] [] 0 0 (by decide)) u64 64),Xlk,Xlk⟩,XeD,(R XoM u76 76),(zp true [21,26,31] [] 0 0 (by decide))⟩,⟨XcI,XqP,(R (R (R Xms u8 8) u79 79) u93 93),(R XoZ u106 106)⟩⟩,⟨⟨⟨XaS,(R (R XuB u16 16) u80 80),XaS,XaS⟩,XdV,XqT,(R (R (zp true [11,21,41] [] 0 0 (by decide)) u76 76) u106 106)⟩,⟨⟨Xaq,(R Xnz u94 94),Xaq,Xaq⟩,Xdk,(zb 55 4 (by decide)),(R (R XtB u79 79) u93 93)⟩,⟨⟨XaP,(R Xon u64 64),XaP,XaP⟩,bk49.2.1.1.2.2.2,(R Xqz u124 124),(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124)⟩,⟨(R (R Xfe u76 76) u124 124),Xpr,(R Xuq u8 8),(R (R (R Xrf u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨(R (R Xll u70 70) u80 80),(R (R Xmy u16 16) u80 80),(R (R Xll u70 70) u80 80),(R (R Xll u70 70) u80 80)⟩,(R u102 Xfo 102),XsM,(R (R XrT u76 76) u124 124)⟩,⟨⟨Xbk,(R Xvt u64 64),Xbk,Xbk⟩,Xeg,XnF,(R Xqu u79 79)⟩,⟨XeQ,XoI,(R Xpa u124 124),(R (R XtD u87 87) u106 106)⟩,⟨(R u63 XdU 63),(R u90 Xsa 90),(R (R Xmg u8 8) u93 93),(R (R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u70 70) u80 80)⟩⟩⟩,⟨⟨⟨⟨Xlm,(R (R (zp false [5,20,29] [] 0 0 (by decide)) u70 70) u94 94),Xlm,Xlm⟩,(zu 31 0 [30,29,23] (by decide)),Xol,(R (R Xqs u8 8) u124 124)⟩,⟨⟨(R u113 XbJ 113),(R (R (R XsJ u16 16) u80 80) u94 94),(R u113 XbJ 113),(R u113 XbJ 113)⟩,(R u102 Xci 102),XgV,(R (R XqX u76 76) u106 106)⟩,⟨⟨XbQ,(zp false [20,30,51] [] 0 0 (by decide)),XbQ,XbQ⟩,Xez,(R (R (zp true [11,28] [16] 1 0 (by decide)) u76 76) u93 93),(R (zp true [19,41,47] [] 0 0 (by decide)) u106 106)⟩,⟨(R u90 (R u74 XcG 74) 90),(R u102 XtQ 102),(R (R XmP u8 8) u76 76),(R (R (zp true [28,41,55] [] 0 0 (by decide)) u93 93) u106 106)⟩⟩,⟨⟨⟨XaW,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),XaW,XaW⟩,(R u113 XcO 113),(R (R Xos u124 124) u127 127),(R (zp true [11,19,35] [] 0 0 (by decide)) u76 76)⟩,⟨⟨(R Xav u87 87),(R (R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),(R Xav u87 87),(R Xav u87 87)⟩,(R u45 XdD 45),XoD,(R (zp true [14,21,31] [] 0 0 (by decide)) u79 79)⟩,⟨⟨Xln,(R XmW u94 94),Xln,Xln⟩,bk49.1.2.2.2.2.1,(R (zp true [14,31] [32] 0 1 (by decide)) u79 79),(R (zp true [21,28,47] [] 0 0 (by decide)) u93 93)⟩,⟨XbY,(R (R XoE u87 87) u127 127),(R (R XmU u8 8) u79 79),(R (zp true [41,47,55] [] 0 0 (by decide)) u106 106)⟩⟩,⟨⟨⟨(R (R Xlo u14 14) u38 38),(R (R (R XmR u16 16) u64 64) u80 80),(R (R Xlo u14 14) u38 38),(R (R Xlo u14 14) u38 38)⟩,Xek,Xtt,(R XqD u76 76)⟩,⟨⟨XbM,(R XqA u64 64),XbM,XbM⟩,XfV,XuI,(R (R XrG u79 79) u93 93)⟩,⟨XdJ,bk113.2.1.2.1.2.1,(zp true [26,47] [16] 1 0 (by decide)),(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124)⟩,⟨(R XeC u13 13),Xst,(R (R XqK u8 8) u124 124),(zp false [3,27,51] [] 0 0 (by decide))⟩⟩,⟨⟨⟨Xbf,(R (R Xnb u16 16) u80 80),Xbf,Xbf⟩,(R (R u102 (R (R (zl 37 1 [36,33,45,53,5] (by decide)) u70 70) u101 101) 102) u110 110),(zb 20 1 (by decide)),(R (R (zp true [11,28,38] [] 0 0 (by decide)) u76 76) u93 93)⟩,⟨⟨Xlp,(zp false [18,27,51] [] 0 0 (by decide)),Xlp,Xlp⟩,Xdd,(R (R Xtf u8 8) u79 79),(R (zp true [14,47,55] [] 0 0 (by decide)) u79 79)⟩,⟨(zu 23 1 [21,31,7] (by decide)),Xnw,(R Xnk u124 124),(R (R (zp true [26,28,59] [] 0 0 (by decide)) u93 93) u124 124)⟩,⟨Xej,(R u63 bk43.2.2.2.2.2.1 63),(R (R XmG u8 8) u93 93),(R (R (R (zp false [5,15,33] [] 0 0 (by decide)) u16 16) u70 70) u80 80)⟩⟩⟩,⟨⟨⟨⟨Xlq,(R (R (zp false [5,20,63] [] 0 0 (by decide)) u64 64) u70 70),Xlq,Xlq⟩,(R (R XdL u16 16) u64 64),(R (R (R Xmz u94 94) u110 110) u125 125),(R (R XoO u8 8) u124 124)⟩,⟨⟨XbP,(R (R (R Xtm u16 16) u80 80) u94 94),XbP,XbP⟩,(zu 39 1 [38,35,7] (by decide)),XtP,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u76 76) u124 124)⟩,⟨⟨Xlr,(R XnV u64 64),Xlr,Xlr⟩,Xcc,(R (zp true [11,38] [32] 0 1 (by decide)) u76 76),(R (R XrW u87 87) u93 93)⟩,⟨XdT,(R u102 (zu 53 1 [49,37,21] (by decide)) 102),(R (R Xnt u8 8) u76 76),(R (R (zp true [28,55,59] [] 0 0 (by decide)) u93 93) u124 124)⟩⟩,⟨⟨⟨Xls,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u70 70),Xls,Xls⟩,Xfw,Xcy,(R (zp true [11,19,55] [] 0 0 (by decide)) u76 76)⟩,⟨⟨Xae,(R (R Xoc u16 16) u80 80),Xae,Xae⟩,(R Xcm u10 10),XmJ,(R (zp true [14,21,47] [] 0 0 (by decide)) u79 79)⟩,⟨⟨Xlt,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Xlt,Xlt⟩,bk113.1.2.1.2.2.2,(R (zp true [14,47] [32] 0 1 (by decide)) u79 79),(zp true [21,31,35] [] 0 0 (by decide))⟩,⟨Xcn,XtZ,(R Xsv u8 8),(R (zp true [47,55,59] [] 0 0 (by decide)) u124 124)⟩⟩,⟨⟨⟨(R Xbx u8 8),(R (R (zp false [15,18,39] [] 0 0 (by decide)) u16 16) u80 80),(R Xbx u8 8),(R Xbx u8 8)⟩,Xdt,Xnn,(R (R (R Xru u76 76) u87 87) u106 106)⟩,⟨⟨Xlu,XtL,Xlu,Xlu⟩,Xfi,Xmx,(R (R Xnv u79 79) u93 93)⟩,⟨Xdj,bk113.2.1.1.1.2.1,(R (R XsC u93 93) u106 106),(R (R XqZ u87 87) u124 124)⟩,⟨XcD,XsZ,(R (R Xnl u8 8) u87 87),(R (R XnE u64 64) u94 94)⟩⟩,⟨⟨⟨(R (R Xlv u10 10) u16 16),(R (R (R XpZ u16 16) u80 80) u94 94),(R (R Xlv u10 10) u16 16),(R (R Xlv u10 10) u16 16)⟩,(R Xce u47 47),XsW,(R (R (R (zp true [11,28,59] [] 0 0 (by decide)) u76 76) u93 93) u124 124)⟩,⟨⟨Xlw,(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),Xlw,Xlw⟩,(R (R XcJ u47 47) u64 64),(R (R Xut u8 8) u93 93),(R (R (zp true [19,22,41] [] 0 0 (by decide)) u87 87) u106 106)⟩,⟨Xcf,(R XuH u124 124),(R Xuv u106 106),Xqw⟩,⟨(R u63 Xew 63),Xrb,(R Xux u8 8),(R (R (R (zp false [5,15,54] [] 0 0 (by decide)) u16 16) u70 70) u80 80)⟩⟩⟩,⟨⟨⟨⟨Xad,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u70 70),Xad,Xad⟩,Xcd,(R (R u63 (R Xnd u47 47) 63) u64 64),(R (R (zp true [11,14,55] [] 0 0 (by decide)) u76 76) u79 79)⟩,⟨⟨(R u90 Xlx 90),(R (R Xtx u16 16) u80 80),(R u90 Xlx 90),(R u90 Xlx 90)⟩,(R u102 (zu 39 1 [37,35,7] (by decide)) 102),(zb 38 4 (by decide)),(R Xno u79 79)⟩,⟨⟨Xly,(R Xpn u94 94),Xly,Xly⟩,Xcq,(R (zp true [11,55] [16] 1 0 (by decide)) u76 76),(R (zp true [21,22,47] [] 0 0 (by decide)) u87 87)⟩,⟨(zu 26 1 [30,18,58] (by decide)),(R u63 Xus 63),(R (R Xod u8 8) u79 79),(zp true [31,38,61] [] 0 0 (by decide))⟩⟩,⟨⟨⟨(R (R XbH u66 66) u76 76),(R (R (R (zp false [6,15,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),(R (R XbH u66 66) u76 76),(R (R XbH u66 66) u76 76)⟩,XcQ,Xoz,(R XnB u76 76)⟩,⟨⟨Xai,Xri,Xai,Xai⟩,XfS,Xge,(R (R XsN u79 79) u87 87)⟩,⟨⟨(R (R Xlz u70 70) u94 94),(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),(R (R Xlz u70 70) u94 94),(R (R Xlz u70 70) u94 94)⟩,bk113.1.2.2.1.2.2,(zp true [19,47] [32] 0 1 (by decide)),(zp true [21,31,55] [] 0 0 (by decide))⟩,⟨(R Xdu u26 26),(R Xqo u64 64),(R (R Xrt u8 8) u124 124),(R (R (R XnY u16 16) u80 80) u94 94)⟩⟩,⟨⟨⟨XlA,(R (R XuK u16 16) u80 80),XlA,XlA⟩,XdI,(zb 17 2 (by decide)),(R Xnf u76 76)⟩,⟨⟨XaM,(R XnJ u94 94),XaM,XaM⟩,Xfu,XmZ,(R Xso u79 79)⟩,⟨(zu 23 0 [22,19,55] (by decide)),XnZ,(R (R (zp true [28,59] [32] 0 1 (by decide)) u93 93) u124 124),(R (R (R (zp true [22,28,59] [] 0 0 (by decide)) u87 87) u93 93) u124 124)⟩,⟨XdS,XnI,(R (R XnT u8 8) u93 93),(R (R (zp false [5,6,29] [] 0 0 (by decide)) u70 70) u94 94)⟩⟩,⟨⟨⟨(R (R (R XlB u13 13) u16 16) u47 47),(R (R (R XmD u16 16) u64 64) u80 80),(R (R (R XlB u13 13) u16 16) u47 47),(R (R (R XlB u13 13) u16 16) u47 47)⟩,(R (R Xfs u101 101) u111 111),Xrm,(R (zp true [11,31,55] [] 0 0 (by decide)) u76 76)⟩,⟨⟨XbE,(R XvC u94 94),XbE,XbE⟩,XbZ,(R Xra u8 8),(zp true [19,26,47] [] 0 0 (by decide))⟩,⟨(R Xed u87 87),bk113.2.2.1.2.1,(R Xva u124 124),(R (R Xro u93 93) u106 106)⟩,⟨(R u63 XeJ 63),(R Xub u64 64),(R XoH u8 8),(R (R (zp false [5,17,29] [] 0 0 (by decide)) u70 70) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨XlC,(R (R (zp false [5,18,29] [] 0 0 (by decide)) u70 70) u94 94),XlC,XlC⟩,(R (R (R (R Xcx u79 79) u87 87) u93 93) u127 127),Xpt,(R Xud u8 8)⟩,⟨⟨(R u49 XbD 49),(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u80 80),(R u49 XbD 49),(R u49 XbD 49)⟩,XcP,Xsy,(R (zp true [11,35,55] [] 0 0 (by decide)) u76 76)⟩,⟨⟨XaU,(R Xpd u94 94),XaU,XaU⟩,(R (R Xdh u80 80) u111 111),(R (zp true [11,19] [32] 0 1 (by decide)) u76 76),(R XpX u93 93)⟩,⟨(R u90 (R u74 Xfj 74) 90),(R u102 Xvs 102),(R (R (R XoG u8 8) u76 76) u87 87),(R XnG u93 93)⟩⟩,⟨⟨⟨Xap,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u94 94),Xap,Xap⟩,(R (R XcB u80 80) u94 94),Xqb,(R XmV u76 76)⟩,⟨⟨Xbg,(R (R (zp false [15,39,53] [] 0 0 (by decide)) u16 16) u80 80),Xbg,Xbg⟩,(zu 39 1 [35,47,7] (by decide)),Xow,(R (R Xsg u79 79) u87 87)⟩,⟨⟨XlD,(R (zp false [27,51,63] [] 0 0 (by decide)) u64 64),XlD,XlD⟩,XfI,(R (zp true [14,19] [32] 0 1 (by decide)) u79 79),(R XsH u124 124)⟩,⟨XdF,(R Xtl u127 127),(R (R XoN u8 8) u79 79),(R (R (zp true [35,41,59] [] 0 0 (by decide)) u106 106) u124 124)⟩⟩,⟨⟨⟨(R (R XlE u8 8) u14 14),(R (R (R Xqn u16 16) u80 80) u94 94),(R (R XlE u8 8) u14 14),(R (R XlE u8 8) u14 14)⟩,XeZ,XoC,(R XuN u76 76)⟩,⟨⟨XaR,XpU,XaR,XaR⟩,XfH,Xcy,(R XmQ u79 79)⟩,⟨⟨Xbm,(zp false [51,54,57] [] 0 0 (by decide)),Xbm,Xbm⟩,bk49.2.1.1.1.2.1,(R (R Xta u87 87) u93 93),(zp true [21,35,61] [] 0 0 (by decide))⟩,⟨Xen,XrI,(R XnL u8 8),Xog⟩⟩,⟨⟨⟨(R (R XlF u70 70) u80 80),(R (R XoR u16 16) u80 80),(R (R XlF u70 70) u80 80),(R (R XlF u70 70) u80 80)⟩,(R (R u102 (R XfF u101 101) 102) u110 110),Xvd,(R Xur u76 76)⟩,⟨⟨XbI,(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),XbI,XbI⟩,Xfk,XpY,(R (R XsX u79 79) u124 124)⟩,⟨(zu 23 1 [21,19,31] (by decide)),Xpp,(R XtU u106 106),(R Xsr u93 93)⟩,⟨XeY,(R (R XnR u106 106) u124 124),(R (R (zp true [7,28,38] [] 0 0 (by decide)) u8 8) u93 93),(R (R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u70 70) u80 80)⟩⟩⟩,⟨⟨⟨⟨XlG,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),XlG,XlG⟩,(zu 31 0 [30,27,23] (by decide)),(R (R XqB u110 110) u125 125),(R XsV u8 8)⟩,⟨⟨(R u113 Xat 113),(R (R (R XuY u16 16) u80 80) u94 94),(R u113 Xat 113),(R u113 Xat 113)⟩,(R u102 Xdb 102),Xte,(R (R (zp true [11,41,55] [] 0 0 (by decide)) u76 76) u106 106)⟩,⟨⟨XaA,XpK,XaA,XaA⟩,XcM,(R (R Xsj u76 76) u93 93),(zp true [19,47,55] [] 0 0 (by decide))⟩,⟨(R u90 (R u74 XdE 74) 90),(zu 53 1 [55,61,21] (by decide)),(R (R Xpl u8 8) u76 76),(R XqG u93 93)⟩⟩,⟨⟨⟨(R Xbv u8 8),(R (R (zp false [5,30,63] [] 0 0 (by decide)) u64 64) u70 70),(R Xbv u8 8),(R Xbv u8 8)⟩,XeS,(R (R XqJ u124 124) u127 127),(R (zp true [11,19,38] [] 0 0 (by decide)) u76 76)⟩,⟨⟨(R XaV u87 87),(R (R XpO u16 16) u80 80),(R XaV u87 87),(R XaV u87 87)⟩,XcT,XqY,(R (zp true [14,21,35] [] 0 0 (by decide)) u79 79)⟩,⟨⟨XlH,(R Xpw u94 94),XlH,XlH⟩,bk49.1.2.1.1.2.2,(R (zp true [14,35] [32] 0 1 (by decide)) u79 79),(R (zp true [21,28,55] [] 0 0 (by decide)) u93 93)⟩,⟨XcU,Xtw,(R (R Xpu u8 8) u79 79),(R (R (zp true [41,47,59] [] 0 0 (by decide)) u106 106) u124 124)⟩⟩,⟨⟨⟨(R (R (R XlI u8 8) u14 14) u38 38),(R (R Xpq u16 16) u80 80),(R (R (R XlI u8 8) u14 14) u38 38),(R (R (R XlI u8 8) u14 14) u38 38)⟩,(zl 35 0 [34,33,39,43,51] (by decide)),Xpe,(R (R Xtd u76 76) u87 87)⟩,⟨⟨Xax,Xtb,Xax,Xax⟩,Xcg,Xoi,(R (R Xue u79 79) u93 93)⟩,⟨XeL,bk113.2.1.2.1.1,XrQ,(R (zp true [21,59,61] [] 0 0 (by decide)) u124 124)⟩,⟨Xdo,XuL,(R (R Xvv u8 8) u87 87),(R Xpz u94 94)⟩⟩,⟨⟨⟨Xam,(R (R XpC u16 16) u80 80),Xam,Xam⟩,(R (R u102 (R (zl 37 1 [39,33,45,53,5] (by decide)) u70 70) 102) u110 110),Xre,(R (R (R XsF u76 76) u93 93) u106 106)⟩,⟨⟨XlJ,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),XlJ,XlJ⟩,Xei,(R XoY u8 8),(R (R (zp true [14,55,59] [] 0 0 (by decide)) u79 79) u124 124)⟩,⟨(zu 23 1 [21,31,55] (by decide)),(R XpR u124 124),(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),(R (zp true [26,28,61] [] 0 0 (by decide)) u93 93)⟩,⟨Xfm,bk107.2.2.1.2.2.2,(R (R (R Xpc u8 8) u93 93) u124 124),(R (R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u70 70) u80 80)⟩⟩⟩,⟨⟨⟨⟨Xau,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u94 94),Xau,Xau⟩,(R (R XeO u16 16) u64 64),(R (R XoT u94 94) u110 110),(R (R Xrk u76 76) u79 79)⟩,⟨⟨(R XlK u26 26),(R (R (R Xvz u16 16) u80 80) u94 94),(R XlK u26 26),(R XlK u26 26)⟩,(zu 39 1 [38,55,7] (by decide)),Xnh,(R Xpf u76 76)⟩,⟨⟨XbA,(R XsL u64 64),XbA,XbA⟩,XcX,(R (R (zp true [11,41] [16] 1 0 (by decide)) u76 76) u106 106),(R (zp true [21,22,31] [] 0 0 (by decide)) u87 87)⟩,⟨Xdc,(R u102 (zu 53 1 [61,37,21] (by decide)) 102),(R (R XpP u8 8) u76 76),(R (R Xtg u93 93) u124 124)⟩⟩,⟨⟨⟨XlL,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u64 64) u70 70),XlL,XlL⟩,XcE,XhJ,(R (R XrL u76 76) u124 124)⟩,⟨⟨XaD,(R (R (R Xqq u16 16) u64 64) u80 80),XaD,XaD⟩,bk43.1.2.2.2.1.2,XhJ,(R (zp true [14,21,55] [] 0 0 (by decide)) u79 79)⟩,⟨⟨(R (R XlM u70 70) u94 94),(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),(R (R XlM u70 70) u94 94),(R (R XlM u70 70) u94 94)⟩,bk113.1.2.1.2.2.1,(R (zp true [14,55] [32] 0 1 (by decide)) u79 79),(zp true [21,31,38] [] 0 0 (by decide))⟩,⟨Xdg,XpM,(R (R XuM u8 8) u93 93),(R (R (R (zp false [3,5,15] [] 0 0 (by decide)) u16 16) u70 70) u80 80)⟩⟩,⟨⟨⟨XlN,(R (R XpT u16 16) u80 80),XlN,XlN⟩,XfB,XpL,(R (R (zp true [11,22,47] [] 0 0 (by decide)) u76 76) u87 87)⟩,⟨⟨XbU,(R Xnc u64 64),XbU,XbU⟩,Xcu,Xrn,(R (R (R (zp true [14,28,59] [] 0 0 (by decide)) u79 79) u93 93) u124 124)⟩,⟨Xfp,XrA,(R (zp true [28,47] [16] 1 0 (by decide)) u93 93),(R (R XmK u87 87) u93 93)⟩,⟨(R (R XeF u14 14) u26 26),Xvm,(R (R XpJ u8 8) u87 87),(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64)⟩⟩,⟨⟨⟨(R (R XaJ u10 10) u16 16),(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u80 80),(R (R XaJ u10 10) u16 16),(R (R XaJ u10 10) u16 16)⟩,(R XcY u47 47),(zb 26 5 (by decide)),(R (R Xou u76 76) u93 93)⟩,⟨⟨Xby,(R Xqi u94 94),Xby,Xby⟩,(R (R XdG u16 16) u47 47),(R Xqg u8 8),(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87)⟩,⟨(zu 23 1 [19,7,55] (by decide)),(R Xoh u124 124),(R (R XnS u106 106) u124 124),(R (zp true [26,41,47] [] 0 0 (by decide)) u106 106)⟩,⟨(R u63 XfA 63),(R Xty u64 64),(R (R XnU u8 8) u124 124),(R (R (R (R (zp false [5,15,63] [] 0 0 (by decide)) u16 16) u64 64) u70 70) u80 80)⟩⟩⟩,⟨⟨⟨⟨Xbb,(R (R (zp false [5,29,30] [] 0 0 (by decide)) u70 70) u94 94),Xbb,Xbb⟩,Xec,(R (R u63 (R XpD u47 47) 63) u64 64),(R (R (R (zp true [11,14,59] [] 0 0 (by decide)) u76 76) u79 79) u124 124)⟩,⟨⟨(R Xbz u66 66),(R (R (zp false [15,30,54] [] 0 0 (by decide)) u16 16) u80 80),(R Xbz u66 66),(R Xbz u66 66)⟩,(R u102 Xfx 102),XnO,(R (zp true [14,19,31] [] 0 0 (by decide)) u79 79)⟩,⟨⟨Xac,(R (R Xnu u64 64) u94 94),Xac,Xac⟩,Xdl,(R Xqp u76 76),(R (zp true [21,22,55] [] 0 0 (by decide)) u87 87)⟩,⟨Xcv,(R u63 XnP 63),(R (R Xqr u8 8) u79 79),(R (zp true [31,41,47] [] 0 0 (by decide)) u106 106)⟩⟩,⟨⟨⟨(R (R Xar u66 66) u76 76),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R (R Xar u66 66) u76 76),(R (R Xar u66 66) u76 76)⟩,(zl 34 1 [35,32,38,50,2] (by decide)),(zb 5 0 (by decide)),(R (R XpV u76 76) u93 93)⟩,⟨⟨XlO,(zp false [17,18,27] [] 0 0 (by decide)),XlO,XlO⟩,(R (R u43 Xcb 43) u47 47),XoJ,(R (R (R Xve u79 79) u87 87) u93 93)⟩,⟨⟨(R (R XlP u70 70) u94 94),(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),(R (R XlP u70 70) u94 94),(R (R XlP u70 70) u94 94)⟩,bk113.2.1.1.1.1,(zp true [21,31] [16] 0 0 (by decide)),(R (zp true [21,31,59] [] 0 0 (by decide)) u124 124)⟩,⟨(R u90 Xey 90),(R XsQ u64 64),(R (R Xne u8 8) u87 87),(R (R XsO u16 16) u80 80)⟩⟩,⟨⟨⟨XlQ,(R (R Xqx u16 16) u80 80),XlQ,XlQ⟩,XeK,(zb 17 4 (by decide)),(R (R (zp true [11,26,41] [] 0 0 (by decide)) u76 76) u106 106)⟩,⟨⟨XlR,(R XsD u94 94),XlR,XlR⟩,XdB,XpA,(R (zp true [14,31,61] [] 0 0 (by decide)) u79 79)⟩,⟨XeB,Xqm,(R Xth u93 93),(R (R (zp true [22,31,41] [] 0 0 (by decide)) u87 87) u106 106)⟩,⟨XeV,XuT,(R XoA u8 8),(R (R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u70 70) u80 80)⟩⟩,⟨⟨⟨(R (R (R Xbq u13 13) u16 16) u47 47),(R (R XtS u16 16) u80 80),(R (R (R Xbq u13 13) u16 16) u47 47),(R (R (R Xbq u13 13) u16 16) u47 47)⟩,(R XcC u111 111),XmX,(R (R XqL u76 76) u124 124)⟩,⟨⟨(R (R (R XaO u69 69) u87 87) u93 93),(R XoB u64 64),(R (R (R XaO u69 69) u87 87) u93 93),(R (R (R XaO u69 69) u87 87) u93 93)⟩,(R (R XcV u110 110) u111 111),(R (R XmN u8 8) u124 124),(R Xpy u124 124)⟩,⟨(R Xfh u87 87),bk113.2.2.1.1.1,(R XqR u124 124),(R (zp true [28,31,47] [] 0 0 (by decide)) u93 93)⟩,⟨(R u63 XfQ 63),(R Xns u64 64),(R (R Xrd u8 8) u124 124),(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xbe,(R (R (zp false [5,18,63] [] 0 0 (by decide)) u64 64) u70 70),Xbe,Xbe⟩,Xdw,(R Xuh u64 64),(R (R (R Xsn u8 8) u106 106) u124 124)⟩,⟨⟨(R u49 Xak 49),(R (R XnQ u16 16) u80 80),(R u49 Xak 49),(R u49 Xak 49)⟩,XdQ,XuO,(R Xmh u76 76)⟩,⟨⟨Xbs,(R (R Xnm u64 64) u94 94),Xbs,Xbs⟩,bk49.1.1.2.1.2.1,(R Xnq u76 76),(zp true [19,31,47] [] 0 0 (by decide))⟩,⟨(R u90 (R u74 Xdq 74) 90),(R u102 XmC 102),(R (R Xrc u8 8) u76 76),(R (R XsB u93 93) u124 124)⟩⟩,⟨⟨⟨XaQ,(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),XaQ,XaQ⟩,(R u49 Xdz 49),XsE,(R (R (zp true [11,19,28] [] 0 0 (by decide)) u76 76) u93 93)⟩,⟨⟨XbF,(R (R (zp false [15,39,54] [] 0 0 (by decide)) u16 16) u80 80),XbF,XbF⟩,(zu 39 1 [35,55,7] (by decide)),XqN,(R Xuz u79 79)⟩,⟨⟨Xba,(R Xrl u64 64),Xba,Xba⟩,XdP,(R XtE u79 79),(R (zp true [21,28,31] [] 0 0 (by decide)) u93 93)⟩,⟨XeH,(R (R Xvy u87 87) u127 127),(R (R Xrj u8 8) u79 79),(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124)⟩⟩,⟨⟨⟨(R (R XlS u8 8) u38 38),(R (R Xvg u16 16) u80 80),(R (R XlS u8 8) u38 38),(R (R XlS u8 8) u38 38)⟩,Xcl,(zb 11 1 (by decide)),(R (zp true [11,21,55] [] 0 0 (by decide)) u76 76)⟩,⟨⟨XlT,Xsu,XlT,XlT⟩,XdO,XpS,(R (zp true [14,26,55] [] 0 0 (by decide)) u79 79)⟩,⟨⟨XbL,(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),XbL,XbL⟩,bk113.2.1.2.1.2.2,(R Xrq u87 87),(R (zp true [21,41,47] [] 0 0 (by decide)) u106 106)⟩,⟨Xfq,(zu 55 1 [53,51,39] (by decide)),(R Xqc u8 8),(zp false [3,20,30] [] 0 0 (by decide))⟩⟩,⟨⟨⟨(R (R XlU u70 70) u80 80),(R (R Xrp u16 16) u80 80),(R (R XlU u70 70) u80 80),(R (R XlU u70 70) u80 80)⟩,(R (R u102 (R (R (zl 37 1 [36,39,33,45,5] (by decide)) u70 70) u101 101) 102) u110 110),(zb 18 4 (by decide)),(R (R XnM u76 76) u93 93)⟩,⟨⟨Xas,(zp false [18,23,27] [] 0 0 (by decide)),Xas,Xas⟩,Xev,XsA,(R (R (zp true [14,41,55] [] 0 0 (by decide)) u79 79) u106 106)⟩,⟨(zu 23 1 [21,19,7] (by decide)),XrH,(zp true [35,47] [32] 0 1 (by decide)),(R (zp true [26,28,47] [] 0 0 (by decide)) u93 93)⟩,⟨(R u63 Xck 63),(R u63 bk43.2.2.2.2.1.2 63),(R (R (R XqU u8 8) u93 93) u106 106),(R (R (R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u70 70) u80 80) u94 94)⟩⟩⟩,⟨⟨⟨⟨Xbl,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),Xbl,Xbl⟩,XfE,(R (R (R Xtc u94 94) u110 110) u125 125),(R (R Xvj u8 8) u124 124)⟩,⟨⟨(R u113 XaT 113),(R (R (R Xoy u16 16) u80 80) u94 94),(R u113 XaT 113),(R u113 XaT 113)⟩,(R u102 Xef 102),Xvr,(R (R (R (zp true [11,41,59] [] 0 0 (by decide)) u76 76) u106 106) u124 124)⟩,⟨⟨XlV,(R Xse u64 64),XlV,XlV⟩,XdK,(R (zp true [11,35] [16] 1 0 (by decide)) u76 76),XoW⟩,⟨(R (R u90 XfN 90) u94 94),(R u102 (zu 53 1 [55,37,21] (by decide)) 102),(R (R XrE u8 8) u76 76),(R (R (zp true [28,47,59] [] 0 0 (by decide)) u93 93) u124 124)⟩⟩,⟨⟨⟨XbT,(R (R (zp false [5,33,63] [] 0 0 (by decide)) u64 64) u70 70),XbT,XbT⟩,(R Xch u38 38),(R Xti u127 127),(R (R (zp true [11,19,41] [] 0 0 (by decide)) u76 76) u106 106)⟩,⟨⟨Xbu,(R (R Xsk u16 16) u80 80),Xbu,Xbu⟩,(R XdW u10 10),Xtv,(R (zp true [14,21,38] [] 0 0 (by decide)) u79 79)⟩,⟨⟨XlW,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),XlW,XlW⟩,bk113.1.2.2.1.1,(R (zp true [14,38] [32] 0 1 (by decide)) u79 79),(R (R XqO u93 93) u124 124)⟩,⟨XdX,XmM,(R (R (R XrK u8 8) u79 79) u124 124),(R (R (zp true [41,55,59] [] 0 0 (by decide)) u106 106) u124 124)⟩⟩,⟨⟨⟨Xbp,(R (R (R Xug u16 16) u80 80) u94 94),Xbp,Xbp⟩,(zu 35 1 [34,33,51] (by decide)),Xry,(R (R (R Xvp u76 76) u87 87) u93 93)⟩,⟨⟨XaX,(R Xvn u94 94),XaX,XaX⟩,Xda,Xqv,(R (R (R (zp true [14,28,41] [] 0 0 (by decide)) u79 79) u93 93) u106 106)⟩,⟨XfR,bk113.2.1.1.1.2.2,(R Xqa u93 93),(R (R Xvx u87 87) u93 93)⟩,⟨Xer,Xoj,(R (R (R XmF u8 8) u87 87) u93 93),(R XrM u94 94)⟩⟩,⟨⟨⟨XaC,(R (R (R XrP u16 16) u64 64) u80 80),XaC,XaC⟩,XdM,Xpo,(R (R XuV u76 76) u93 93)⟩,⟨⟨XlX,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),XlX,XlX⟩,Xfl,(R (R XtR u8 8) u87 87),(R (zp true [19,21,28] [] 0 0 (by decide)) u93 93)⟩,⟨(zu 23 1 [21,7,55] (by decide)),(R Xsp u124 124),(R (zp true [41,47] [16] 1 0 (by decide)) u106 106),(zp true [26,31,47] [] 0 0 (by decide))⟩,⟨(R u63 Xcw 63),bk107.2.2.1.2.2.1,(R (R Xrx u8 8) u93 93),(R (R (R (zp false [5,15,51] [] 0 0 (by decide)) u16 16) u70 70) u80 80)⟩⟩⟩,⟨⟨⟨⟨Xbt,(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),Xbt,Xbt⟩,(R (R XfU u16 16) u64 64),(R (R u63 (R Xrs u47 47) 63) u64 64),(R (R (zp true [11,14,26] [] 0 0 (by decide)) u76 76) u79 79)⟩,⟨⟨XlY,(R (R (R (R XoF u16 16) u64 64) u80 80) u94 94),XlY,XlY⟩,(R u102 Xdp 102),XpG,(R (R Xrz u76 76) u124 124)⟩,⟨⟨XlZ,(R Xvc u64 64),XlZ,XlZ⟩,Xea,(R (R XuC u76 76) u106 106),(R (zp true [21,22,35] [] 0 0 (by decide)) u87 87)⟩,⟨Xeh,XpI,(R (R (R Xsm u8 8) u76 76) u124 124),(zp true [31,35,47] [] 0 0 (by decide))⟩⟩,⟨⟨⟨(R (R Xaj u66 66) u76 76),(R (R (zp false [5,57,63] [] 0 0 (by decide)) u64 64) u70 70),(R (R Xaj u66 66) u76 76),(R (R Xaj u66 66) u76 76)⟩,XeG,(zb 3 2 (by decide)),(R Xuj u76 76)⟩,⟨⟨Xbc,(R (R XsS u16 16) u80 80),Xbc,Xbc⟩,Xex,XrB,(R (R Xql u79 79) u124 124)⟩,⟨⟨(R Xma u94 94),(R (R Xuk u64 64) u94 94),(R Xma u94 94),(R Xma u94 94)⟩,bk113.1.2.2.2.2.1,(R (R (zp true [14,59] [32] 0 1 (by decide)) u79 79) u124 124),(R (zp true [21,31,41] [] 0 0 (by decide)) u106 106)⟩,⟨Xel,(zu 55 0 [53,51,23] (by decide)),(R XqC u8 8),(R (R (zp false [3,5,63] [] 0 0 (by decide)) u64 64) u70 70)⟩⟩,⟨⟨⟨(R (R (R Xaf u69 69) u79 79) u87 87),(R (R Xss u16 16) u80 80),(R (R (R Xaf u69 69) u79 79) u87 87),(R (R (R Xaf u69 69) u79 79) u87 87)⟩,(zu 35 1 [39,51,3] (by decide)),Xsf,(R (R XtN u76 76) u87 87)⟩,⟨⟨XaE,(zp false [17,27,51] [] 0 0 (by decide)),XaE,XaE⟩,Xdn,XtI,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u79 79) u93 93)⟩,⟨Xcz,XtY,(R Xoq u93 93),(R (R Xph u87 87) u93 93)⟩,⟨(R (R (zl 29 0 [31,25,21,13,61] (by decide)) u14 14) u26 26),XoS,(R (R (R Xsd u8 8) u87 87) u124 124),(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64)⟩⟩,⟨⟨⟨(R Xbi u10 10),(R (R XuS u16 16) u80 80),(R Xbi u10 10),(R Xbi u10 10)⟩,(R (R Xdm u101 101) u111 111),Xmu,(R (R (zp true [11,31,41] [] 0 0 (by decide)) u76 76) u106 106)⟩,⟨⟨Xmb,XqS,Xmb,Xmb⟩,(R (R (R XeI u16 16) u47 47) u64 64),(R XsI u8 8),XmY⟩,⟨(zu 23 1 [31,7,55] (by decide)),bk49.2.1.2.2.2.2,(zp true [47,55] [32] 0 1 (by decide)),(zp true [26,47,55] [] 0 0 (by decide))⟩,⟨XcK,(R XmO u64 64),(R Xqj u8 8),(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70)⟩⟩⟩,⟨⟨⟨⟨Xah,(R (R (zp false [5,29,33] [] 0 0 (by decide)) u70 70) u94 94),Xah,Xah⟩,Xfg,(R u63 (R XrR u47 47) 63),(R (R (zp true [11,14,61] [] 0 0 (by decide)) u76 76) u79 79)⟩,⟨⟨Xab,(R (R (R Xpj u16 16) u64 64) u80 80),Xab,Xab⟩,(R u102 (zu 39 1 [37,47,7] (by decide)) 102),Xqf,(R (zp true [14,19,35] [] 0 0 (by decide)) u79 79)⟩,⟨⟨Xmc,(R (zp false [23,30,63] [] 0 0 (by decide)) u64 64),Xmc,Xmc⟩,(R u113 Xfr 113),(R (R XsR u76 76) u124 124),(R (R (zp true [21,22,59] [] 0 0 (by decide)) u87 87) u124 124)⟩,⟨Xdr,(zu 54 0 [55,38,22] (by decide)),(R (R (R XsU u8 8) u79 79) u87 87),(zp true [31,47,55] [] 0 0 (by decide))⟩⟩,⟨⟨⟨Xmd,(R XmL u94 94),Xmd,Xmd⟩,XeW,(zb 5 2 (by decide)),(R (zp true [11,21,31] [] 0 0 (by decide)) u76 76)⟩,⟨⟨XaK,XmT,XaK,XaK⟩,Xfd,Xrg,(R (R Xmp u79 79) u87 87)⟩,⟨⟨XaI,(R Xsx u64 64),XaI,XaI⟩,bk113.1.2.1.2.1,(zp true [21,31] [16] 1 0 (by decide)),(zp true [21,31,61] [] 0 0 (by decide))⟩,⟨(R u90 XfD 90),XoL,(R XpE u8 8),(R (R Xvf u16 16) u80 80)⟩⟩,⟨⟨⟨Xme,(R (R (R XsY u16 16) u80 80) u94 94),Xme,Xme⟩,Xca,XnW,(R (zp true [11,26,47] [] 0 0 (by decide)) u76 76)⟩,⟨⟨Xmf,(R (R Xor u64 64) u94 94),Xmf,Xmf⟩,XdR,XrO,(R (R XuG u79 79) u106 106)⟩,⟨XfG,XsP,(zp true [31,47] [16] 1 0 (by decide)),(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87)⟩,⟨(R u63 XfW 63),Xop,(R (R Xtq u8 8) u124 124),(R (R (R (zp false [5,15,18] [] 0 0 (by decide)) u16 16) u70 70) u80 80)⟩⟩,⟨⟨⟨(R (R (R XbN u13 13) u16 16) u47 47),(R (R Xnj u16 16) u80 80),(R (R (R XbN u13 13) u16 16) u47 47),(R (R (R XbN u13 13) u16 16) u47 47)⟩,(R (R XdA u101 101) u111 111),Xpx,(R (zp true [11,31,61] [] 0 0 (by decide)) u76 76)⟩,⟨⟨(R (R XbK u69 69) u87 87),(R XqV u94 94),(R (R XbK u69 69) u87 87),(R (R XbK u69 69) u87 87)⟩,(R (R (R XdY u80 80) u110 110) u111 111),(R XrC u8 8),(R (R (zp true [19,28,41] [] 0 0 (by decide)) u93 93) u106 106)⟩,⟨(R Xct u87 87),XuQ,(R (R (R Xto u8 8) u76 76) u79 79),(R XtJ u93 93)⟩,⟨(R (R (R (zl 30 1 [31,28,26,22,14] (by decide)) u79 79) u87 87) u93 93),(R u63 bk45.2.2.2.2.1.1 63),(R XtA u8 8),(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70)⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (init4 good) p14082 ok14082)
