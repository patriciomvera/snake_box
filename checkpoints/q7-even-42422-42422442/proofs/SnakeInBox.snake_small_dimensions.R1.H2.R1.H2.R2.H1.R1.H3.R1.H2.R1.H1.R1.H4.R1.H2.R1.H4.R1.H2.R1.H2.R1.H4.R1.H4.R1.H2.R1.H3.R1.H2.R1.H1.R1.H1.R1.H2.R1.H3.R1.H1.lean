import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s38198 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293449) (lf 7674692286165279014920) (lf 57349)) (node (lf 10478164998020038557708) (lf 13087244334) (lf 1044925280483213348) (lf 10478164998020038557708)) (node (lf 68723570810909) (lf 9371783745845017919518) (lf 68723570810909) (lf 68723570810909)) (node (lf 2056347) (lf 14228095060) (lf 2056347) (lf 2056347))) (node (node (lf 40134926082057) (lf 3178809) (lf 7231916387398939181068) (lf 40134926082057)) (node (lf 31338833174537) (lf 9371657637358869921808) (lf 1044931877552980016) (lf 31338833174537)) (node (lf 99135754527527676485877768) (lf 98959536537644) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564549) (lf 950352989393338382) (lf 7852564549) (lf 7852564549))) (node (node (lf 87420906365067) (lf 3162467) (lf 6567779561946705330196) (lf 87420906365067)) (node (lf 26941189349415) (lf 810731499300421656) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929465358) (lf 1008916274136809518) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224444023324234301610) (lf 846767994981285926) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 83418980840614172431630340) (lf 13087473688) (lf 96767761121328) (lf 83418980840614172431630340)) (node (lf 134702322573477) (lf 139646432804892) (lf 134702322573477) (lf 134702322573477)) (node (lf 974937) (lf 123157516910646) (lf 974937) (lf 974937)) (node (lf 16712130791) (lf 1062957271447396420) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597575) (lf 3293461) (lf 8707502790911056789516) (lf 1597575)) (node (lf 10805780625) (lf 900827140340645946) (lf 6936768496512700645414) (lf 10805780625)) (node (lf 1548465) (lf 136350046027806) (lf 1548465) (lf 1548465)) (node (lf 123160135106764) (lf 116009215262728) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 6198790635083801870468) (lf 3547567) (lf 9002857861673805905932) (lf 6198790635083801870468)) (node (lf 97318121824393) (lf 98965710602256) (lf 1071954575231483954) (lf 97318121824393)) (node (lf 8560262138234951729288) (lf 12214255660) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274535) (lf 950352989795991572) (lf 7047274535) (lf 7047274535))) (node (node (lf 44531361898505) (lf 3162479) (lf 6936768486617095995412) (lf 44531361898505)) (node (lf 11215841098488869093392) (lf 9150395792063801491480) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53331750412361) (lf 1144030862041055278) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438324303) (lf 1004406082405629994) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1677910035) (lf 13087244316) (lf 114359947362360) (lf 1677910035)) (node (lf 11437512781245968695318) (lf 1116994970222805020) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 2023623) (lf 954865383906115642) (lf 2023623) (lf 2023623)) (node (lf 136905775554793) (lf 6493884492663606050824) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4630683653) (lf 3522847) (lf 846764700271607820) (lf 4630683653)) (node (lf 88255274414894044227608610) (lf 1117004870861127756) (lf 9002857875967457067046) (lf 88255274414894044227608610)) (node (lf 97926681115941660810297348) (lf 1008898681950552104) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013431976714764448) (lf 1044951121154342920) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 11476787339) (lf 3539277) (lf 6936714440123032567822) (lf 11476787339)) (node (lf 90067113590792198824411146) (lf 113259361976336) (lf 1099005860212703288) (lf 90067113590792198824411146)) (node (lf 100344237589254090412032012) (lf 1117009263874179116) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282196222757368004648) (lf 14161281080) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 97316511015049) (lf 3219847) (lf 765702107344224292) (lf 97316511015049)) (node (lf 6863008549520194945170) (lf 918817895189413912) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912724066449) (lf 8264979113515059462196) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443662515) (lf 1004406082808283184) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330428896601853558792) (lf 878301994170105896) (lf 1099005863165591656) (lf 10330428896601853558792)) (node (lf 66524279119897) (lf 136347764326428) (lf 66524279119897) (lf 66524279119897)) (node (lf 14564368585) (lf 927851482723237960) (lf 14564368585) (lf 14564368585)) (node (lf 1144052310303654074) (lf 747685508200841224) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 4764803079) (lf 3326251) (lf 747674507715854348) (lf 4764803079)) (node (lf 88859811084653856798556166) (lf 1597564) (lf 1062942977796014122) (lf 88859811084653856798556166)) (node (lf 15503843527) (lf 9150485872852442087464) (lf 15503843527) (lf 15503843527)) (node (lf 1892547) (lf 1004399483322499084) (lf 1892547) (lf 1892547))) (node (node (lf 112709673787525) (lf 3473751) (lf 8707709957593427836942) (lf 112709673787525)) (node (lf 24741897609229) (lf 83571205439512) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 900819985864507438) (lf 121509793800333) (lf 121509793800333)) (node (lf 1117020816129196200) (lf 116009483042852) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7674638256168252833928) (lf 878288798419763216) (lf 936839992696242214) (lf 7674638256168252833928)) (node (lf 33538930286629) (lf 10603446300) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972254741) (lf 1008905280899776564) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905641074869) (lf 116011630624824) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1946378251) (lf 102265520603182) (lf 8560054952304818077732) (lf 1946378251)) (node (lf 103916399648939) (lf 6715425577628246376478) (lf 103916399648939) (lf 103916399648939)) (node (lf 1007691) (lf 123158993305676) (lf 1007691) (lf 1007691)) (node (lf 8523849849) (lf 6936723444023752441864) (lf 8523849849) (lf 8523849849))))) (node (node (node (node (lf 90119) (lf 3293453) (lf 9002857859474782650376) (lf 90119)) (node (lf 1288081172555055118) (lf 954870335466537012) (lf 7231970443788607258660) (lf 1288081172555055118)) (node (lf 11658900734476825231388) (lf 9371846796239801221150) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 6510321741) (lf 15033401440) (lf 6510321741) (lf 6510321741))) (node (node (lf 79791760605869320014209030) (lf 3309881) (lf 6936777489418304241676) (lf 79791760605869320014209030)) (node (lf 26940786647049) (lf 79167924568080) (lf 7674692308155511570480) (lf 26940786647049)) (node (lf 128106595147913) (lf 376876) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443580645) (lf 116008006647822) (lf 16443580645) (lf 16443580645))) (node (node (lf 113810124955783) (lf 3178857) (lf 9002749779680795328532) (lf 113810124955783)) (node (lf 61026184060967) (lf 954846689523761176) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405666967751) (lf 1144024264971190318) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788191944845590604) (lf 950367284655325222) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 117110136283283) (lf 10939121692) (lf 1044931881311469616) (lf 117110136283283)) (node (lf 134702859460757) (lf 123151745138716) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038938879508502) (lf 139650191573046) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114783927) (lf 1071979320820219984) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1335443) (lf 3424537) (lf 6567707499954620760076) (lf 1335443)) (node (lf 1008894837821472912) (lf 13087752250) (lf 6936777503711955402790) (lf 1008894837821472912)) (node (lf 12617908384) (lf 1144001175227432990) (lf 12617908384) (lf 12617908384)) (node (lf 778271) (lf 1004393985495842824) (lf 778271) (lf 778271))) (node (node (lf 7379454317793767399558) (lf 3260741) (lf 8707908114877520871436) (lf 7379454317793767399558)) (node (lf 128104984289445) (lf 100065222246416) (lf 9002857882564526833714) (lf 128104984289445)) (node (lf 5302231115) (lf 109959484866604) (lf 5302231115) (lf 5302231115)) (node (lf 16577798375) (lf 950367283447365652) (lf 16577798375) (lf 16577798375))) (node (node (lf 44533509398541) (lf 3482023) (lf 801722101290909716) (lf 44533509398541)) (node (lf 1369121227708629008) (lf 8264961083723387158552) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 44535388905489) (lf 16643981358) (lf 44535388905489) (lf 44535388905489)) (node (lf 13503584176538450182190) (lf 1044951123436044330) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 3691241495) (lf 837759151492251678) (lf 134151156957240) (lf 3691241495)) (node (lf 100617327796375) (lf 13690830876) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 9371954898024021098554) (lf 1777753) (lf 1777753)) (node (lf 1121531563521933528) (lf 8707493781512778776584) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 11074084997) (lf 3260709) (lf 1062937482385784844) (lf 11074084997)) (node (lf 99517145063557) (lf 1008922877850550356) (lf 6567833617236861780010) (lf 99517145063557)) (node (lf 125908377247941) (lf 7379508369780556333096) (lf 125908377247941) (lf 125908377247941)) (node (lf 876645) (lf 1071972718918615048) (lf 876645) (lf 876645))) (node (node (lf 1155085) (lf 3457359) (lf 8781397854696597929998) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 954842294161932304) (lf 8781532987974186729532) (lf 90068884532267569981440010)) (node (lf 100344827939109294114897932) (lf 1015852) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282196222757233557544) (lf 116011631378500) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 114910844559503) (lf 3441021) (lf 846766900637040676) (lf 114910844559503)) (node (lf 8929061901273685835922) (lf 9371873814539030609944) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1008921229322190992) (lf 9150485879449511854132) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 68727597867093) (lf 1062972119417978928) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10330573028832560971784) (lf 13087604776) (lf 6272640672762163413028) (lf 10330573028832560971784)) (node (lf 11511308765289750364184) (lf 810734797835304990) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 16711950553) (lf 123158724870216) (lf 16711950553) (lf 16711950553)) (node (lf 8389566525) (lf 87970057486344) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 11208302727) (lf 3211569) (lf 6494019602851450667020) (lf 11208302727)) (node (lf 1035927981128999074) (lf 684626310076760080) (lf 8560136020396645777450) (lf 1035927981128999074)) (node (lf 44535120453701) (lf 918826691282436136) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925283) (lf 950362884863918092) (lf 1925283) (lf 1925283))) (node (node (lf 112159850864778) (lf 3391835) (lf 747685509006147604) (lf 112159850864778)) (node (lf 59926403964941) (lf 8264852997332330070040) (lf 59926403964941) (lf 59926403964941)) (node (lf 8117504253868195217548) (lf 12214255662) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742795) (lf 1044951123033391140) (lf 7315742795) (lf 7315742795))) (node (node (lf 10134659219) (lf 918841536031588368) (lf 1098969579281874982) (lf 10134659219)) (node (lf 64325255864357) (lf 900812289282998300) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762089264516544363790356) (lf 1116991671956865076) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1117027414004367540) (lf 129757338239032) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 10671579283) (lf 112161125400622) (lf 792723698129174564) (lf 10671579283)) (node (lf 12550824091) (lf 9150395795362336374814) (lf 12550824091) (lf 12550824091)) (node (lf 1827037) (lf 1117004866096398412) (lf 1827037) (lf 1827037)) (node (lf 211114689265784) (lf 7674611221371986198536) (lf 211114689265784) (lf 211114689265784))))) (node (node (node (node (lf 1106053) (lf 3375377) (lf 8781587002582412951560) (lf 1106053)) (node (lf 10671546511) (lf 878304194132918326) (lf 8781496945983028166692) (lf 10671546511)) (node (lf 1532063) (lf 113260301500446) (lf 1532063) (lf 1532063)) (node (lf 8389369941) (lf 139654620758136) (lf 8389369941) (lf 8389369941))) (node (node (lf 110511187370119) (lf 3440955) (lf 882782497342423052) (lf 110511187370119)) (node (lf 57727112224777) (lf 927820693310373904) (lf 9002857881465015205936) (lf 57727112224777)) (node (lf 128106595131529) (lf 900818886352863276) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676933) (lf 846754801647058958) (lf 15906676933) (lf 15906676933))) (node (node (lf 927828394321764490) (lf 3309929) (lf 6494019607249497178132) (lf 927828394321764490)) (node (lf 61026049810447) (lf 83571205570584) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092566125297862) (lf 13825065006) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788191944442740780) (lf 1071979318001647654) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 117110136283269) (lf 112163272884252) (lf 846774597218435122) (lf 117110136283269)) (node (lf 1098981675319574676) (lf 819754091852234780) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2023641) (lf 900822188377571386) (lf 2023641) (lf 2023641)) (node (lf 8121147497) (lf 1099005866588143720) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 872488965) (lf 3473693) (lf 8707529812508821061644) (lf 872488965)) (node (lf 417827) (lf 918844288233209928) (lf 1044926379994841126) (lf 417827)) (node (lf 1630403) (lf 1116985074618040360) (lf 1630403) (lf 1630403)) (node (lf 1826975) (lf 950357387037261832) (lf 1826975) (lf 1826975))) (node (node (lf 1812045835) (lf 3375433) (lf 747685508603494414) (lf 1812045835)) (node (lf 1044931881915957412) (lf 9371783738148436525072) (lf 936852081955274808) (lf 1044931881915957412)) (node (lf 13893197963) (lf 1117004865827602476) (lf 13893197963) (lf 13893197963)) (node (lf 16040911047) (lf 1098994317488193556) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389090457605750796) (lf 3277173) (lf 1062930883168108564) (lf 10035389090457605750796)) (node (lf 32439284441139) (lf 102264782405656) (lf 32439284441139) (lf 32439284441139)) (node (lf 12396576851988690042896) (lf 1144050653250650158) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1144045712696983758) (lf 1071979318270083114) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12282175639) (lf 1008895937332641822) (lf 1062952876890751036) (lf 12282175639)) (node (lf 31339772813353) (lf 13825064988) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973385241) (lf 1116994970491748410) (lf 5973385241) (lf 5973385241)) (node (lf 8523849851) (lf 6567680476157833232392) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13221601413) (lf 3211559) (lf 6493992581253686394892) (lf 13221601413)) (node (lf 1026919682362613922) (lf 116561319788628) (lf 8560081977201117233194) (lf 1026919682362613922)) (node (lf 8412634141899923931268) (lf 9150395800859894513704) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 950340894631034892) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42333143965709) (lf 3391829) (lf 6936768483318561112078) (lf 42333143965709)) (node (lf 128654337392778) (lf 139647641436176) (lf 8781695117560772362300) (lf 128654337392778)) (node (lf 112713566560397) (lf 837768490630152238) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835899593) (lf 129757338665068) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 97317584773261) (lf 3383707) (lf 1062939682751217700) (lf 97317584773261)) (node (lf 31339638579221) (lf 123155503644696) (lf 31339638579221) (lf 31339638579221)) (node (lf 696403) (lf 9371864822732938641460) (lf 696403) (lf 696403)) (node (lf 112434676557187077582389300) (lf 950362887414054962) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 119307817394313) (lf 112163272884268) (lf 7674593222366639472676) (lf 119307817394313)) (node (lf 1531963) (lf 927828389891768350) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 1117002667073142856) (lf 16711884953) (lf 16711884953)) (node (lf 2089087) (lf 1062937482117349384) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355835527) (lf 3227955) (lf 7231889365801174908940) (lf 13355835527)) (node (lf 1384489) (lf 9371630615761105649680) (lf 8707800044979138199594) (lf 1384489)) (node (lf 44535120437257) (lf 9150539916047970631720) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 1062965519932293132) (lf 1876069) (lf 1876069))) (node (node (lf 25840603766799) (lf 3539291) (lf 87970862792724) (lf 25840603766799)) (node (lf 33538393350157) (lf 756688303369289752) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854109071898083468) (lf 900822184887795758) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846266603) (lf 1071979317867429924) (lf 16846266603) (lf 16846266603))) (node (node (lf 1220629) (lf 878288798956634136) (lf 846770199171924010) (lf 1220629)) (node (lf 64325524299797) (lf 92367298560028) (lf 64325524299797) (lf 64325524299797)) (node (lf 134705007206597) (lf 7527172402059630149686) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 950367286131720252) (lf 2023543) (lf 2023543))) (node (node (lf 12550627467) (lf 116559171977262) (lf 8707655926492527198244) (lf 12550627467)) (node (lf 1548349) (lf 100066161770526) (lf 1548349) (lf 1548349)) (node (lf 1810587) (lf 123159127523406) (lf 1810587) (lf 1810587)) (node (lf 3252619) (lf 7674638242969750470664) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 3358995) (lf 6051171644292049518604) (lf 1597573)) (node (lf 123705863954585) (lf 12215148598) (lf 6494019617145101828134) (lf 123705863954585)) (node (lf 2089119) (lf 9150539910550412492830) (lf 2089119) (lf 2089119)) (node (lf 8389369885) (lf 950336496316022792) (lf 8389369885) (lf 8389369885))) (node (node (lf 92919001391241) (lf 3178813) (lf 7674692288364302270476) (lf 92919001391241)) (node (lf 57728185999369) (lf 1008885487811018768) (lf 9003074054247129382960) (lf 57728185999369)) (node (lf 128107668906121) (lf 98964368425004) (lf 128107668906121) (lf 128107668906121)) (node (lf 15369543845) (lf 1071979316391034894) (lf 15369543845) (lf 15369543845))) (node (node (lf 9346855575561) (lf 3244397) (lf 8707628896098669903892) (lf 9346855575561)) (node (lf 26941189365801) (lf 7379508360984463310872) (lf 26941189365801) (lf 26941189365801)) (node (lf 1712209) (lf 1008922871206674478) (lf 1712209) (lf 1712209)) (node (lf 15906717900) (lf 950357389318963242) (lf 15906717900) (lf 15906717900))) (node (node (lf 7822230218758660702340) (lf 123158389325852) (lf 1071954578587369522) (lf 7822230218758660702340)) (node (lf 31339772796967) (lf 918834384642424860) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728663) (lf 9371864826031473524794) (lf 1728663) (lf 1728663)) (node (lf 66528306077753) (lf 1099009165123027054) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1409392645) (lf 3408159) (lf 765699906978791436) (lf 1409392645)) (node (lf 1466531) (lf 1144024269602144328) (lf 7674692302657953431590) (lf 1466531)) (node (lf 55530505183301) (lf 900812289283047464) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709890896033) (lf 1004406080123928584) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 9597722763) (lf 3391821) (lf 846764700405825550) (lf 9597722763)) (node (lf 1400875) (lf 112159850332176) (lf 1098981670956531768) (lf 1400875)) (node (lf 44535388872717) (lf 113258019799084) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266164902) (lf 122606553661476) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 88520417992845) (lf 3375481) (lf 9002893894868871446548) (lf 88520417992845)) (node (lf 92487031301390908245950482) (lf 109961363914776) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085573321) (lf 7600878312461798129716) (lf 123709085573321) (lf 123709085573321)) (node (lf 139654017630414) (lf 122607358115888) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 6715326495144419672198) (lf 107212987924510) (lf 1044949473497514064) (lf 6715326495144419672198)) (node (lf 66524279136297) (lf 123153624596508) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901705) (lf 918844283468480584) (lf 8120901705) (lf 8120901705)) (node (lf 17114816747) (lf 720657313366704136) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 7231862348606289805445) (lf 3326247) (lf 7674584201973245181964) (lf 7231862348606289805445)) (node (lf 1368103) (lf 123156242071648) (lf 6936777505910978658346) (lf 1368103)) (node (lf 5302198343) (lf 9150404808059149271080) (lf 5302198343) (lf 5302198343)) (node (lf 1876163) (lf 1004392886252634124) (lf 1876163) (lf 1876163))) (node (node (lf 81000834017446539126980612) (lf 3539285) (lf 846754799298215950) (lf 81000834017446539126980612)) (node (lf 33538393350187) (lf 819738698689249304) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912724033677) (lf 12080021550) (lf 114912724033677) (lf 114912724033677)) (node (lf 1117020816129425608) (lf 1004393987374891044) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 114910844559497) (lf 3506559) (lf 792724804620124198) (lf 114910844559497)) (node (lf 64325524299827) (lf 139648178307096) (lf 64325524299827) (lf 64325524299827)) (node (lf 1728707) (lf 116560312827956) (lf 1728707) (lf 1728707)) (node (lf 136905641320661) (lf 1062965522482430002) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 972861642219094152) (lf 98966985670702) (lf 6567806592340562624548) (lf 972861642219094152)) (node (lf 12685107379) (lf 86869740453918) (lf 12685107379) (lf 12685107379)) (node (lf 761883) (lf 927853681746493516) (lf 761883) (lf 761883)) (node (lf 17114816759) (lf 6936714436824497684488) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 1122313) (lf 3506485) (lf 9002776796880513089548) (lf 1122313)) (node (lf 57727112241189) (lf 1116971880478375952) (lf 8707664940288851722288) (lf 57727112241189)) (node (lf 57729796874249) (lf 136350717116456) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258149) (lf 950340894765252622) (lf 7047258149) (lf 7047258149))) (node (node (lf 43432789794823) (lf 3440993) (lf 1062937482922655764) (lf 43432789794823)) (node (lf 59927477723173) (lf 8264898033328603856920) (lf 59927477723173) (lf 59927477723173)) (node (lf 61028197556239) (lf 1116994970222805038) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040943819) (lf 1004399485067329574) (lf 16040943819) (lf 16040943819))) (node (node (lf 46731190542357) (lf 900827138058944536) (lf 1062942981286101034) (lf 46731190542357)) (node (lf 103915996995749) (lf 113254932512796) (lf 103915996995749) (lf 103915996995749)) (node (lf 9003002018649834406036) (lf 918834387863830582) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986896951) (lf 1071972722408276028) (lf 7986896951) (lf 7986896951))) (node (node (lf 10478164980977407000588) (lf 1335342) (lf 8781451909986754379812) (lf 10478164980977407000588)) (node (lf 68723570860077) (lf 7822257243650597011486) (lf 68723570860077) (lf 68723570860077)) (node (lf 2056403) (lf 1117005965608026190) (lf 2056403) (lf 2056403)) (node (lf 3326211) (lf 936823494652919816) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90117) (lf 3326217) (lf 8560136001704948105224) (lf 90117)) (node (lf 1302559) (lf 139648916504622) (lf 1062939679261130788) (lf 1302559)) (node (lf 68723570745373) (lf 109961766567966) (lf 68723570745373) (lf 68723570745373)) (node (lf 9224371956932425629850) (lf 139652204838996) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 79790579942186610048679940) (lf 3211577) (lf 8560081960708442816524) (lf 79790579942186610048679940)) (node (lf 57728185999399) (lf 7379454313390888255504) (lf 1062946276330897456) (lf 57728185999399)) (node (lf 99135754527527676485861384) (lf 100059182383148) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852564517) (lf 1004396184921784334) (lf 7852564517) (lf 7852564517))) (node (node (lf 113809185431691) (lf 3195235) (lf 738671706507608084) (lf 113809185431691)) (node (lf 26941189349391) (lf 819738698689380376) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929432590) (lf 13422362670) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941613) (lf 950362886608748582) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840616371454885892) (lf 89620399226904) (lf 846773497706807344) (lf 83418980840616371454885892)) (node (lf 134702322573461) (lf 109955994992668) (lf 134702322573461) (lf 134702322573461)) (node (lf 729111) (lf 1008906380411404342) (lf 729111) (lf 729111)) (node (lf 16712130743) (lf 1062965523690389572) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1204363) (lf 3326229) (lf 720657313635139596) (lf 1204363)) (node (lf 123705863905425) (lf 918841538850160698) (lf 7674638259462424887334) (lf 123705863905425)) (node (lf 1548449) (lf 10604216350) (lf 1548449) (lf 1548449)) (node (lf 794719) (lf 122606285029384) (lf 794719) (lf 794719))) (node (node (lf 7379382255801213173892) (lf 3178821) (lf 8707745985290935238668) (lf 7379382255801213173892)) (node (lf 128104984289447) (lf 9150395787665754980368) (lf 1098976173398360114) (lf 128104984289447)) (node (lf 8560262142083443769480) (lf 900822184887795756) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927719) (lf 950356288330924052) (lf 7449927719) (lf 7449927719))) (node (node (lf 44533509398543) (lf 3211631) (lf 8560081965106489327636) (lf 44533509398543)) (node (lf 1369121227842879528) (lf 810731504132325400) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 44535523123217) (lf 15033172014) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826438291535) (lf 950367284923760682) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2080579607) (lf 139651063988252) (lf 127554087092280) (lf 2080579607)) (node (lf 11437512781245968597014) (lf 102262903357468) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1630359) (lf 123157785346106) (lf 1630359) (lf 1630359)) (node (lf 136905641238745) (lf 6936606350433440595976) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 882793497290637324) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 112163273277516) (lf 8560226090190170095654) (lf 88255274378863047984037892)) (node (lf 97926681115943859833552900) (lf 11274666024) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1013431976714698912) (lf 1044957718224109576) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 11476885643) (lf 3359055) (lf 8707601871202370748430) (lf 11476885643)) (node (lf 90068884532267570048622626) (lf 927820696397660176) (lf 1099008059235991608) (lf 90068884532267570048622626)) (node (lf 100344827885064449117683724) (lf 116556554731564) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13282128667113555558440) (lf 14966587448) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 114908697059465) (lf 3375485) (lf 792723705108496420) (lf 114908697059465)) (node (lf 8929061901273753084066) (lf 9371864807339775852568) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 123709085556881) (lf 102266661453876) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577880243) (lf 950367285326413872) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573011789929414664) (lf 837761900606865448) (lf 1071986464424575084) (lf 10330573011789929414664)) (node (lf 66524279021593) (lf 756691601904173086) (lf 66524279021593) (lf 66524279021593)) (node (lf 16711885013) (lf 9371873840927309676616) (lf 16711885013) (lf 16711885013)) (node (lf 8389615733) (lf 765699906710355976) (lf 8389615733) (lf 8389615733)))) (node (node (node (lf 2617368583) (lf 3457325) (lf 6936723446222775697420) (lf 2617368583)) (node (lf 88859811120682653817520134) (lf 17046986878) (lf 1098971775351849002) (lf 88859811120682653817520134)) (node (lf 13893165191) (lf 900812292772921384) (lf 13893165191) (lf 13893165191)) (node (lf 1892515) (lf 950357387305697292) (lf 1892515) (lf 1892515))) (node (node (lf 79174300680324) (lf 3490135) (lf 8781496933888400261134) (lf 79174300680324)) (node (lf 59926403964965) (lf 1143997876691763224) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886822541) (lf 927841584031383598) (lf 130305886822541) (lf 130305886822541)) (node (lf 1117020815994978472) (lf 122606552809508) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1204243) (lf 878301992559493136) (lf 1044926383753330726) (lf 1204243)) (node (lf 33538930286613) (lf 86869740339228) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327672045637) (lf 136351522422836) (lf 64327672045637) (lf 64327672045637)) (node (lf 134705544077493) (lf 127557509644344) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3959660571) (lf 107214866432046) (lf 8707628904894762926116) (lf 3959660571)) (node (lf 103916399583387) (lf 7527082316872943042590) (lf 103916399583387) (lf 103916399583387)) (node (lf 614427) (lf 136353133035596) (lf 614427) (lf 614427)) (node (lf 8523849825) (lf 7674593206973476683784) (lf 8523849825) (lf 8523849825))))) (node (node (node (node (lf 155655) (lf 3326221) (lf 7674728314962298044424) (lf 155655)) (node (lf 1288081172555022350) (lf 12080930868) (lf 7674692301558441803812) (lf 1288081172555022350)) (node (lf 12685107381) (lf 112160789856286) (lf 12685107381) (lf 12685107381)) (node (lf 8389402717) (lf 139653010145376) (lf 8389402717) (lf 8389402717))) (node (node (lf 79791760605869320014209028) (lf 3326265) (lf 7231925394598193938444) (lf 79791760605869320014209028)) (node (lf 57727649128485) (lf 810727101253910544) (lf 8560136023695180660784) (lf 57727649128485)) (node (lf 128107132035269) (lf 136347495284780) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 122605076414478) (lf 15638241477) (lf 15638241477))) (node (node (lf 711647915559436422) (lf 3211625) (lf 6272640663966070390804) (lf 711647915559436422)) (node (lf 61026184060943) (lf 1008889885857513496) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912858267791) (lf 13690830894) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429788191944845590572) (lf 1044926379995062310) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 99516071190661) (lf 13086605340) (lf 1062946279820984368) (lf 99516071190661)) (node (lf 134702322458773) (lf 376860) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777875) (lf 1116992771468492854) (lf 1777875) (lf 1777875)) (node (lf 9372063017957968363702) (lf 1062977069569114216) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1597587) (lf 3375389) (lf 666609714423037964) (lf 1597587)) (node (lf 303139) (lf 102265521143866) (lf 7674647266661679644710) (lf 303139)) (node (lf 565315) (lf 92362064101416) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 950352988990685192) (lf 1843423) (lf 1843423))) (node (node (lf 7379454317793767399556) (lf 3293509) (lf 9003074034455920082956) (lf 7379454317793767399556)) (node (lf 128104447385737) (lf 9150404794865009737744) (lf 7674728338052042227762) (lf 128104447385737)) (node (lf 13893214411) (lf 1144024264971190316) (lf 13893214411) (lf 13893214411)) (node (lf 15638257863) (lf 1044951121959649300) (lf 15638257863) (lf 15638257863))) (node (node (lf 44533509398537) (lf 3178869) (lf 8707664924895688933396) (lf 44533509398537)) (node (lf 11879653521) (lf 100065759117336) (lf 11879653521) (lf 11879653521)) (node (lf 53331750395921) (lf 1015854) (lf 53331750395921) (lf 53331750395921)) (node (lf 13503516619794991923246) (lf 1044957720505810986) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10268893331) (lf 900827138461597726) (lf 882808891795603516) (lf 10268893331)) (node (lf 12282290327) (lf 1117004865827602460) (lf 12282290327) (lf 12282290327)) (node (lf 6510288981) (lf 136351925076026) (lf 6510288981) (lf 6510288981)) (node (lf 136905708339416) (lf 720654014831771656) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 13221568645) (lf 3309861) (lf 1098966279404814348) (lf 13221568645)) (node (lf 125906229469349) (lf 14227767331) (lf 792726996664057898) (lf 125906229469349)) (node (lf 117111747289221) (lf 7822230227550390878248) (lf 117111747289221) (lf 117111747289221)) (node (lf 876647) (lf 1071979315988381704) (lf 876647) (lf 876647))) (node (node (lf 15944059559947) (lf 3539279) (lf 6936741461720796839950) (lf 15944059559947)) (node (lf 129205167022219) (lf 123154966773776) (lf 8707800054874742849596) (lf 129205167022219)) (node (lf 130306155323595) (lf 17046683692) (lf 130306155323595) (lf 130306155323595)) (node (lf 136904835915977) (lf 122609506451536) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 88520417976457) (lf 3506557) (lf 882795697656070180) (lf 88520417976457)) (node (lf 1482805) (lf 116558433779736) (lf 1482805) (lf 1482805)) (node (lf 1008921229322158224) (lf 112162266251316) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 68727597867061) (lf 1071972721602969648) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 88520954929289) (lf 92369916493864) (lf 6494001601647080685604) (lf 88520954929289)) (node (lf 94300641405253634983526424) (lf 837756396002181150) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 15101272217) (lf 136352864600136) (lf 15101272217) (lf 15101272217)) (node (lf 8389500989) (lf 846764700003172360) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 13355786375) (lf 3244337) (lf 6567806579146423091212) (lf 13355786375)) (node (lf 1035920284480454790) (lf 684626311150501904) (lf 8707709972986590625834) (lf 1035920284480454790)) (node (lf 57729259987013) (lf 113260972589096) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990851) (lf 1004406080392364044) (lf 1990851) (lf 1990851))) (node (node (lf 112159649513604) (lf 3440987) (lf 765699907515662356) (lf 112159649513604)) (node (lf 33538393350181) (lf 86871619387416) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707800064226900869260) (lf 1116992771199516718) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742763) (lf 1044957720103157796) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403094675) (lf 1008913528579162128) (lf 792727003643379754) (lf 10403094675)) (node (lf 64325255864341) (lf 918826688060915740) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632852) (lf 1144013269855338548) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9150688575524852891828) (lf 130856044576824) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10671579275) (lf 112163272884270) (lf 6936768495413189017636) (lf 10671579275)) (node (lf 12550758555) (lf 810734802667208734) (lf 12550758555) (lf 12550758555)) (node (lf 1810643) (lf 1144026463994871884) (lf 1810643) (lf 1810643)) (node (lf 3162371) (lf 8560054936911655288840) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3408145) (lf 9002947931467330224136) (lf 1138821)) (node (lf 8191075032088930599054) (lf 954870335600754742) (lf 9002857874867945439268) (lf 8191075032088930599054)) (node (lf 2089147) (lf 9150512888952648220702) (lf 2089147) (lf 2089147)) (node (lf 6241820701) (lf 17046683772) (lf 6241820701) (lf 6241820701))) (node (node (lf 110512261111943) (lf 3473723) (lf 1044912086343680012) (lf 110512261111943)) (node (lf 31339370061833) (lf 9664036880) (lf 8707746005082144538672) (lf 31339370061833)) (node (lf 128107668971721) (lf 918833285130780716) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676901) (lf 1004417075643023374) (lf 15906676901) (lf 15906676901))) (node (node (lf 927828394321764486) (lf 3342697) (lf 6567806583544469602324) (lf 927828394321764486)) (node (lf 61026049777679) (lf 1143997876691894296) (lf 61026049777679) (lf 61026049777679)) (node (lf 8191291231262545068174) (lf 1117005965339246638) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307833233612) (lf 1098994318696153126) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 810731505810817156) (lf 116559171977244) (lf 936846589766008882) (lf 810731505810817156)) (node (lf 1098977826827436180) (lf 12080021532) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777815) (lf 9371846811632964010042) (lf 1777815) (lf 1777815)) (node (lf 66528440295481) (lf 1071986467847127148) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 9002677717688710758412) (lf 1409359877)) (node (lf 1351843) (lf 954873085252239432) (lf 1062940778772758566) (lf 1351843)) (node (lf 1663171) (lf 810740295393460264) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 116007603994632) (lf 1843297) (lf 1843297))) (node (node (lf 2885787659) (lf 3408201) (lf 765699907113009166) (lf 2885787659)) (node (lf 1044928033423917192) (lf 109960827043856) (lf 1044938474622779448) (lf 1044928033423917192)) (node (lf 1679437) (lf 1144026463994478636) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 90170691575844) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090457605750792) (lf 3309941) (lf 1098959680723943444) (lf 10035389090457605750792)) (node (lf 63225610002451) (lf 9150422813661565763608) (lf 63225610002451) (lf 63225610002451)) (node (lf 114912858317001) (lf 139646433460270) (lf 114912858317001) (lf 114912858317001)) (node (lf 139654017663206) (lf 1098994318964588586) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10671546515) (lf 10940039198) (lf 1071960076145508412) (lf 10671546515)) (node (lf 31339772813337) (lf 1117005965339246620) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288969) (lf 9372062984415078187066) (lf 6510288969) (lf 6510288969)) (node (lf 8389615675) (lf 639585917635510280) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11074183301) (lf 3227943) (lf 6567779557548658819084) (lf 11074183301)) (node (lf 1026913085091496068) (lf 1144030866671910996) (lf 8707655929791062081578) (lf 1026913085091496068)) (node (lf 8412670170696942895236) (lf 810740300225347624) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 87970326142988) (lf 1892581) (lf 1892581))) (node (node (lf 42334217707533) (lf 3424597) (lf 8781442890692871716878) (lf 42334217707533)) (node (lf 1053944578863022218) (lf 1116971880747565072) (lf 8781713131959281877052) (lf 1053944578863022218)) (node (lf 130305886871693) (lf 900818886352863278) (lf 130305886871693) (lf 130305886871693)) (node (lf 136904835899561) (lf 130856850292846) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 114909770817677) (lf 3408255) (lf 1071946882005975076) (lf 114909770817677)) (node (lf 64325255864371) (lf 1008889887736987672) (lf 64325255864371) (lf 64325255864371)) (node (lf 942163) (lf 113261777895476) (lf 942163) (lf 942163)) (node (lf 112434528969722038816768052) (lf 950367285460631602) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 720660063086346376) (lf 1335340) (lf 8560036937906308562980) (lf 720660063086346376)) (node (lf 33539064487979) (lf 1008893184392396830) (lf 33539064487979) (lf 33539064487979)) (node (lf 9150593986187708924056) (lf 9372062992111659581512) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 8523833455) (lf 1098966279136378888) (lf 8523833455) (lf 8523833455)))) (node (node (node (lf 11208417415) (lf 3277107) (lf 7674611223571009454092) (lf 11208417415)) (node (lf 26940786663461) (lf 756683904920027152) (lf 9003074050948594499626) (lf 26940786663461)) (node (lf 57730333745221) (lf 9371900844932887904296) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315726437) (lf 1062972117002059788) (lf 7315726437) (lf 7315726437))) (node (node (lf 43432789811215) (lf 3318163) (lf 846764700808478740) (lf 43432789811215)) (node (lf 59927477755949) (lf 6641584554839210524696) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695823) (lf 927843783054671918) (lf 1695823) (lf 1695823)) (node (lf 15906726091) (lf 950352991003951142) (lf 15906726091) (lf 15906726091))) (node (node (lf 46730922074131) (lf 878301993096364056) (lf 882798996190953514) (lf 46730922074131)) (node (lf 64324987297813) (lf 3087368220) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 109963377180726) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523817079) (lf 1044951124644003900) (lf 8523817079) (lf 8523817079))) (node (node (lf 837756402512576650) (lf 116561319460910) (lf 9002803831672416895012) (lf 837756402512576650)) (node (lf 33539064504349) (lf 9150404802561591132190) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827019) (lf 136353267253326) (lf 1827019) (lf 1827019)) (node (lf 3285391) (lf 6936777487219280986120) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3178773) (lf 6272532573176966791180) (lf 1138823)) (node (lf 10805829777) (lf 12214362166) (lf 6936741474914936373286) (lf 10805829777)) (node (lf 17114292407) (lf 954849990743326750) (lf 17114292407) (lf 17114292407)) (node (lf 15101305045) (lf 1004379691844468744) (lf 15101305045) (lf 15101305045))) (node (node (lf 110511187435657) (lf 3244349) (lf 8560136003903971360780) (lf 110511187435657)) (node (lf 97318121824421) (lf 9664053264) (lf 846774590507515954) (lf 97318121824421)) (node (lf 8560262142083443769540) (lf 1144013269854748716) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9003074085041038983332) (lf 116009215361044) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 26939175854093) (lf 3260781) (lf 9002776801278559600660) (lf 26939175854093)) (node (lf 26941189365777) (lf 7527082313574408159256) (lf 26941189365777) (lf 26941189365777)) (node (lf 44535523156041) (lf 14227767342) (lf 44535523156041) (lf 44535523156041)) (node (lf 130307833233612) (lf 116009885696042) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 954862087049461892) (lf 1335324) (lf 1098976176351641650) (lf 954862087049461892)) (node (lf 65424767508531) (lf 12214255644) (lf 65424767508531) (lf 65424767508531)) (node (lf 1827015) (lf 113262180548666) (lf 1827015) (lf 1827015)) (node (lf 8121032761) (lf 720652915320127496) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 2483134469) (lf 3440927) (lf 792721504743063564) (lf 2483134469)) (node (lf 1351717) (lf 954875282128011340) (lf 8560136018197622521894) (lf 1351717)) (node (lf 42336097181701) (lf 918826688060964904) (lf 42336097181701) (lf 42336097181701)) (node (lf 123709622460577) (lf 950367282642059272) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 10403029131) (lf 3440973) (lf 1071944681774759950) (lf 10403029131)) (node (lf 32438747504683) (lf 9150503874056812068880) (lf 1044942872669356088) (lf 32438747504683)) (node (lf 59928820162573) (lf 1144027563506122796) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 122606687879206) (lf 1908841) (lf 1908841))) (node (node (lf 97316511015053) (lf 3408249) (lf 9003056024455457079316) (lf 97316511015053)) (node (lf 92487031319405306755432466) (lf 9150485864056349065240) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912858284177) (lf 7822239241346715402292) (lf 114912858284177) (lf 114912858284177)) (node (lf 1144045712696983758) (lf 846773492539424816) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1253401) (lf 1144021518340046878) (lf 1098992669026058320) (lf 1253401)) (node (lf 66524279136281) (lf 16643981340) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973286937) (lf 9371864833728054919240) (lf 5973286937) (lf 5973286937)) (node (lf 17114816699) (lf 6936642379230459625480) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1006706695) (lf 3162411) (lf 8560027917512914272268) (lf 1006706695)) (node (lf 30239724216359) (lf 123158389555296) (lf 8707664936990316838954) (lf 30239724216359)) (node (lf 98531217785703672605851654) (lf 819747499480105000) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876131) (lf 950350790235832332) (lf 1876131) (lf 1876131))) (node (node (lf 81000834017453136196747268) (lf 3359063) (lf 7231970431693979353102) (lf 81000834017453136196747268)) (node (lf 26941055131661) (lf 918817891967795224) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306960662733) (lf 98964368425006) (lf 130306960662733) (lf 130306960662733)) (node (lf 1117020816129425576) (lf 950352990869733412) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 114910844690577) (lf 3244417) (lf 801732003874881574) (lf 114910844690577)) (node (lf 29140480991253) (lf 1116976278794076184) (lf 29140480991253) (lf 29140480991253)) (node (lf 1990867) (lf 9150539922645040398388) (lf 1990867) (lf 1990867)) (node (lf 136905641320629) (lf 1098994319501459506) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 972865490711134344) (lf 100066497314862) (lf 765702100364902436) (lf 972865490711134344)) (node (lf 12685107371) (lf 1144001175226777630) (lf 12685107371) (lf 12685107371)) (node (lf 778267) (lf 9371873843126332932172) (lf 778267) (lf 778267)) (node (lf 17114816751) (lf 7674584199774221926408) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 22541666230281) (lf 3408183) (lf 6567833600744187363340) (lf 22541666230281)) (node (lf 31339370061863) (lf 711647908914774032) (lf 9002812845468741419056) (lf 31339370061863)) (node (lf 57730333745161) (lf 11275305000) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852630117) (lf 122606285078542) (lf 7852630117) (lf 7852630117))) (node (node (lf 43433863667727) (lf 3473761) (lf 1098966279941685268) (lf 43433863667727)) (node (lf 59926403915789) (lf 92369177608216) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197523471) (lf 102262903357486) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943787) (lf 950357389050527782) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801155093) (lf 918841536568459288) (lf 1071950180540858410) (lf 46732801155093)) (node (lf 103915996995733) (lf 116553870049308) (lf 103915996995733) (lf 103915996995733)) (node (lf 9002984002601856041108) (lf 9371864823832450269238) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800631) (lf 1071979319478042684) (lf 8523800631) (lf 8523800631))) (node (node (lf 10478164998020038606868) (lf 1597486) (lf 9002812838871671652388) (lf 10478164998020038606868)) (node (lf 68723570860061) (lf 102265185058846) (lf 68723570860061) (lf 68723570860061)) (node (lf 1728667) (lf 1144027563506499662) (lf 1728667) (lf 1728667)) (node (lf 3350935) (lf 1062924286098341896) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3195149) (lf 8707709954294892953608) (lf 155653)) (node (lf 10551960965571011592206) (lf 139651063988270) (lf 1071946878650089508) (lf 10551960965571011592206)) (node (lf 11658617006051033448476) (lf 9150485867354883948574) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1810525) (lf 1117009264142909524) (lf 1810525) (lf 1810525))) (node (node (lf 79791760605864921497911300) (lf 3227961) (lf 8707655913298387664908) (lf 79791760605864921497911300)) (node (lf 57727112241161) (lf 7527028265980833103888) (lf 1098975073886732336) (lf 57727112241161)) (node (lf 128106595147973) (lf 102258474074156) (lf 128106595147973) (lf 128106595147973)) (node (lf 6778560549) (lf 950356287928270862) (lf 6778560549) (lf 6778560549))) (node (node (lf 113809185431687) (lf 3309923) (lf 6936714443421567451156) (lf 113809185431687)) (node (lf 61026184060971) (lf 837753097467297816) (lf 61026184060971) (lf 61026184060971)) (node (lf 131405666967755) (lf 1117002666804314158) (lf 131405666967755) (lf 131405666967755)) (node (lf 68726792429645) (lf 846767995786592294) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 99516071190675) (lf 107212585271320) (lf 882802294725836848) (lf 99516071190675)) (node (lf 103915996881045) (lf 112155286683676) (lf 103915996881045) (lf 103915996881045)) (node (lf 680007) (lf 136351656640566) (lf 680007) (lf 680007)) (node (lf 17114783987) (lf 1071972722945146948) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1335435) (lf 3375385) (lf 6272559594774731063308) (lf 1335435)) (node (lf 15100813465) (lf 954870335869190202) (lf 8560081975002093977638) (lf 15100813465)) (node (lf 1450145) (lf 139648580960286) (lf 1450145) (lf 1450145)) (node (lf 778319) (lf 950349690455752712) (lf 778319) (lf 778319))) (node (node (lf 7379454313395251101828) (lf 3195205) (lf 8781532961585907662860) (lf 7379454313395251101828)) (node (lf 128104447402121) (lf 810727106085814288) (lf 8707709977384637136946) (lf 128104447402121)) (node (lf 8560262142083443753096) (lf 12482723884) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7986798631) (lf 116008409301012) (lf 7986798631) (lf 7986798631))) (node (node (lf 26939175837705) (lf 3285391) (lf 8707655917696434176020) (lf 26939175837705)) (node (lf 11215841098488869093392) (lf 7379517368183718068248) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53331750412305) (lf 123153624596526) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826438094895) (lf 950373881993625642) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1677910023) (lf 756694358199435294) (lf 129753110380600) (lf 1677910023)) (node (lf 12282388647) (lf 13422362652) (lf 12282388647) (lf 12282388647)) (node (lf 2023575) (lf 9150593969139103825978) (lf 2023575) (lf 2023575)) (node (lf 136905708437736) (lf 7674476113383164837896) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 9463472261) (lf 3195173) (lf 936836692819181580) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 1144026468625399884) (lf 8707908129171172032550) (lf 88255274414891845003001860)) (node (lf 117111747322053) (lf 92367298609192) (lf 117111747322053) (lf 117111747322053)) (node (lf 1013431976446263456) (lf 1062965519663857672) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 13624500363) (lf 3408207) (lf 6936723447322287325198) (lf 13624500363)) (node (lf 90068884478223274941366282) (lf 9371873810140984098832) (lf 7674728343549600366652) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947084) (lf 15033172012) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807751456828358694338600) (lf 116011094507580) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 97317584773263) (lf 3391869) (lf 801730904363253796) (lf 97317584773263)) (node (lf 8929043885775664726162) (lf 113259898847256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085524113) (lf 837768495059386420) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007157) (lf 1044957720908464176) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832560988180) (lf 900827139132686376) (lf 1099008062188847212) (lf 10330573028832560988180)) (node (lf 11511025036863824265240) (lf 92369580261406) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564368537) (lf 116561655005256) (lf 14564368537) (lf 14564368537)) (node (lf 8389615725) (lf 792721504474628104) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 9597689991) (lf 3457327) (lf 7231871351402665394188) (lf 9597689991)) (node (lf 88859811120685952352403462) (lf 17047249022) (lf 7231970447087142141994) (lf 88859811120685952352403462)) (node (lf 8486430125394151096454) (lf 112161460944936) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990891) (lf 116007872430092) (lf 1990891) (lf 1990891))) (node (node (lf 918813498284261508) (lf 3539287) (lf 8781713106670514438158) (lf 918813498284261508)) (node (lf 33538124898317) (lf 711652306961285144) (lf 33538124898317) (lf 33538124898317)) (node (lf 130306960629901) (lf 954863182198259758) (lf 130306960629901) (lf 130306960629901)) (node (lf 1925227) (lf 950362886474530852) (lf 1925227) (lf 1925227))) (node (node (lf 3422724115) (lf 878304191582781456) (lf 1062940782262845478) (lf 3422724115)) (node (lf 64325524332597) (lf 92362064068636) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327135043605) (lf 12080611380) (lf 64327135043605) (lf 64327135043605)) (node (lf 1117027414004498644) (lf 127558314950712) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3959676955) (lf 109962102112302) (lf 9002776810074652622884) (lf 3959676955)) (node (lf 138001394393259) (lf 7822230222052832739358) (lf 138001394393259) (lf 138001394393259)) (node (lf 1007643) (lf 13691224140) (lf 1007643) (lf 1007643)) (node (lf 8523817057) (lf 8707610875103090622472) (lf 8523817057) (lf 8523817057))))) (node (node (node (node (lf 155659) (lf 3162383) (lf 8560226073697495678984) (lf 155659)) (node (lf 10805829783) (lf 13087703092) (lf 8560136017098110894116) (lf 10805829783)) (node (lf 12685099188) (lf 918821193724297246) (lf 12685099188) (lf 12685099188)) (node (lf 6510321693) (lf 1117015861212676192) (lf 6510321693) (lf 6510321693))) (node (node (lf 84122371432583) (lf 3359035) (lf 8707664920497642422284) (lf 84122371432583)) (node (lf 31338833158153) (lf 819734300642869264) (lf 8707709976285125509168) (lf 31338833158153)) (node (lf 114912455598217) (lf 8321876012) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 846754800841752590) (lf 15638241445) (lf 15638241445))) (node (node (lf 7600770206283894702214) (lf 3228009) (lf 6494001592850987663380) (lf 7600770206283894702214)) (node (lf 25841409253391) (lf 10200907800) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967695) (lf 112158508154926) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429720636300764741676) (lf 1062965521677123622) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117108257235077) (lf 102265520603164) (lf 1098975076840013872) (lf 117108257235077)) (node (lf 846776247694688404) (lf 8321875996) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1827033) (lf 109963645616186) (lf 1827033) (lf 1827033)) (node (lf 2039929) (lf 1062977070374420584) (lf 2039929) (lf 2039929)))) (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 6936642381429482881036) (lf 7158066364012550996100)) (node (lf 319523) (lf 107214866972730) (lf 846767993437749286) (lf 319523)) (node (lf 581699) (lf 954855485616783400) (lf 581699) (lf 581699)) (node (lf 1827023) (lf 1004396184519131144) (lf 1827023) (lf 1827023))) (node (node (lf 1138699) (lf 3342661) (lf 6936642382528994508814) (lf 1138699)) (node (lf 128104984289417) (lf 102264245534736) (lf 9003074055346641010738) (lf 128104984289417)) (node (lf 15772262603) (lf 954875276826345516) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 1062965520469164052) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035389073414974177288) (lf 3195253) (lf 9002812830075578630164) (lf 10035389073414974177288)) (node (lf 11879645328) (lf 819738703387082776) (lf 11879645328) (lf 11879645328)) (node (lf 53331750363153) (lf 17046683694) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773485263) (lf 1062965521945559082) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671562903) (lf 918841536971112478) (lf 936852087324147772) (lf 10671562903)) (node (lf 16577388711) (lf 112158508154908) (lf 16577388711) (lf 16577388711)) (node (lf 5973385289) (lf 12483264570) (lf 5973385289) (lf 5973385289)) (node (lf 136905574121688) (lf 6124958618387998687240) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 10000375941) (lf 3326245) (lf 6125057699778824273932) (lf 10000375941)) (node (lf 125905424130181) (lf 14227767363) (lf 6936768498711723900970) (lf 125905424130181)) (node (lf 8412670172896167502018) (lf 8264952085320225423400) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942183) (lf 1098994316682887176) (lf 942183) (lf 942183))) (node (node (lf 15944059559941) (lf 3244369) (lf 8707628892800135020558) (lf 15944059559941)) (node (lf 102266058326154) (lf 136349106503696) (lf 8781587031169715273788) (lf 102266058326154)) (node (lf 114912724082829) (lf 1144050653250650156) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835915945) (lf 127558315409512) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 97316510998665) (lf 3539325) (lf 936838893184614436) (lf 97316510998665)) (node (lf 33538930286643) (lf 9150539907251877609496) (lf 33538930286643) (lf 33538930286643)) (node (lf 1008921229187940496) (lf 9150503893848021368884) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 66528305913909) (lf 1071979318672736304) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 88520954912905) (lf 1144006675268616232) (lf 747687701855387684) (lf 88520954912905)) (node (lf 11511308765289750265880) (lf 900806791724892190) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16711885001) (lf 13422788680) (lf 16711885001) (lf 16711885001)) (node (lf 68727329366077) (lf 936836692550746120) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 10134610055) (lf 3162419) (lf 765688906225369100) (lf 10134610055)) (node (lf 8486322021408760414342) (lf 7526956208386795044880) (lf 8781496949281563050026) (lf 8486322021408760414342)) (node (lf 40136939708425) (lf 8265096200508301541416) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990819) (lf 950367282910494732) (lf 1990819) (lf 1990819))) (node (node (lf 112159850864772) (lf 3473755) (lf 792721505279934484) (lf 112159850864772)) (node (lf 26941055082509) (lf 711652312329994264) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 100063880069166) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960491) (lf 1062965521542905892) (lf 7449960491) (lf 7449960491))) (node (node (lf 12013707411) (lf 13087408144) (lf 801734202898137130) (lf 12013707411)) (node (lf 33538661720085) (lf 927833887449874460) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726246480931749908) (lf 102266795671606) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1103514964915290292) (lf 130856849883192) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12550660251) (lf 113260637044782) (lf 7674638258362913259556) (lf 12550660251)) (node (lf 16845856939) (lf 9371756724247253647390) (lf 16845856939) (lf 16845856939)) (node (lf 1810635) (lf 116562057658446) (lf 1810635) (lf 1810635)) (node (lf 3187075) (lf 792708304966385672) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 8707908112678497615880) (lf 1204357)) (node (lf 88521357598865) (lf 1008913531129298998) (lf 8707800041680603316260) (lf 88521357598865)) (node (lf 1499295) (lf 9371873817837565493278) (lf 1499295) (lf 1499295)) (node (lf 8389369933) (lf 1144050653250683000) (lf 8389369933) (lf 8389369933))) (node (node (lf 84122371432581) (lf 3506491) (lf 1062926485121597452) (lf 84122371432581)) (node (lf 57728186064937) (lf 79173159059472) (lf 8560226095687728234544) (lf 57728186064937)) (node (lf 119311039013001) (lf 927840484519739436) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547845) (lf 1044957718626762766) (lf 16443547845) (lf 16443547845))) (node (node (lf 927828394254614662) (lf 3178861) (lf 765693304271880212) (lf 927828394254614662)) (node (lf 11142328842871013425166) (lf 1008889885857529880) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 8781650092566125297806) (lf 113258019799086) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906717924) (lf 950356289807319082) (lf 15906717924) (lf 15906717924))) (node (node (lf 954846693886673028) (lf 116561319460892) (lf 1044932980823097394) (lf 954846693886673028)) (node (lf 1098981675319459988) (lf 1116991671687872540) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1728711) (lf 112162668904506) (lf 1728711) (lf 1728711)) (node (lf 8121131113) (lf 1071986468652433516) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 2483101701) (lf 3522845) (lf 738678309214519308) (lf 2483101701)) (node (lf 1368227) (lf 13423370312) (lf 1098969576328593446) (lf 1368227)) (node (lf 1613893) (lf 819747494782418984) (lf 1613893) (lf 1613893)) (node (lf 6510288977) (lf 122604673761288) (lf 6510288977) (lf 6510288977))) (node (node (lf 5033271307) (lf 3424585) (lf 792721504877281294) (lf 5033271307)) (node (lf 1044931881915957384) (lf 900799098633388048) (lf 1062952873400696888) (lf 1044931881915957384)) (node (lf 59928551710789) (lf 13825065004) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781927) (lf 116009483894820) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389090457605734408) (lf 3342709) (lf 8707709960891962720276) (lf 10035389090457605734408)) (node (lf 92484965266054652776169490) (lf 837753101896597528) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 123709085573325) (lf 7379517383576880857140) (lf 123709085573325) (lf 123709085573325)) (node (lf 131407344877774) (lf 950357389721616432) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10671546503) (lf 13087522846) (lf 1098981673909780540) (lf 10671546503)) (node (lf 66524279136309) (lf 14227767324) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120967257) (lf 1144016568390221882) (lf 8120967257) (lf 8120967257)) (node (lf 8523833403) (lf 6936615357632695353352) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13221666949) (lf 3260711) (lf 738667308461096972) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 15033720928) (lf 9002803834970951778346) (lf 8412526037914533249156)) (node (lf 8412670172895966150788) (lf 9371756729744811786280) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 116009215295500) (lf 1925349) (lf 1925349))) (node (node (lf 42334217805837) (lf 3473749) (lf 6936777490517815869454) (lf 42334217805837)) (node (lf 1053944578863022218) (lf 1143993478646038544) (lf 9003074060844199149628) (lf 1053944578863022218)) (node (lf 121510062301381) (lf 927840484519739438) (lf 121510062301381) (lf 121510062301381)) (node (lf 128108474212521) (lf 134154579869812) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 114910844559501) (lf 3441023) (lf 1098968479770247204) (lf 114910844559501)) (node (lf 33538661834789) (lf 136349643374616) (lf 33538661834789) (lf 33538661834789)) (node (lf 679955) (lf 9150512901047276126260) (lf 679955) (lf 679955)) (node (lf 112434676543674628493180980) (lf 936846585403932722) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 7969714099905612644488) (lf 1597484) (lf 8707610890496253411364) (lf 7969714099905612644488)) (node (lf 11585104750433446281242) (lf 10603560990) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 761931) (lf 1144024264971616328) (lf 761931) (lf 761931)) (node (lf 8523800687) (lf 6272631650169745866760) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 13356032135) (lf 3326259) (lf 8560054939110678544396) (lf 13356032135)) (node (lf 31338833174565) (lf 79167924437008) (lf 801737494453698608) (lf 31338833174565)) (node (lf 48933166948361) (lf 123156577386536) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852597349) (lf 1071979316256817164) (lf 7852597349) (lf 7852597349))) (node (node (lf 43433863553039) (lf 3375457) (lf 936836693356052500) (lf 43433863553039)) (node (lf 59926672416781) (lf 7379454317788934766616) (lf 59926672416781) (lf 59926672416781)) (node (lf 61028331806791) (lf 954865381221548078) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906726059) (lf 1004396186532397094) (lf 15906726059) (lf 15906726059))) (node (node (lf 46731190509587) (lf 837759151089598488) (lf 936842191719497770) (lf 46731190509587)) (node (lf 93091568025198314593337364) (lf 100059182366748) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406084) (lf 900819989354315830) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147447) (lf 1062965523153518652) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537050976269) (lf 123156241842222) (lf 801730897383931940) (lf 33537050976269)) (node (lf 68723570860085) (lf 819742001921966110) (lf 68723570860085) (lf 68723570860085)) (node (lf 2056415) (lf 13825441870) (lf 2056415) (lf 2056415)) (node (lf 3293443) (lf 7674647250169005228040) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3195157) (lf 639588116658765836) (lf 1204359)) (node (lf 123705863954577) (lf 13087719478) (lf 8560054953404329705510) (lf 123705863954577)) (node (lf 17114292383) (lf 123155906297886) (lf 17114292383) (lf 17114292383)) (node (lf 15101305037) (lf 1004380791356112904) (lf 15101305037) (lf 15101305037))) (node (node (lf 110512261177481) (lf 3277117) (lf 8707709956493916209164) (lf 110512261177481)) (node (lf 92919941079177) (lf 1116971880478523408) (lf 936846584397103154) (lf 92919941079177)) (node (lf 7969930299079227113608) (lf 900819985864507436) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892455) (lf 950349691261059092) (lf 1892455) (lf 1892455))) (node (node (lf 44531361898509) (lf 3309933) (lf 6567833605142233874452) (lf 44531361898509)) (node (lf 26941189333009) (lf 7822230218754297856024) (lf 26941189333009) (lf 26941189333009)) (node (lf 53331750412365) (lf 1117009263874179118) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906668748) (lf 122606955462698) (lf 15906668748) (lf 15906668748))) (node (node (lf 954862087250813060) (lf 1597468) (lf 103364830920760) (lf 954862087250813060)) (node (lf 31339772698647) (lf 1116992771199516700) (lf 31339772698647) (lf 31339772698647)) (node (lf 2023647) (lf 927843786141843514) (lf 2023647) (lf 2023647)) (node (lf 8120901689) (lf 6051162634893771505672) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 4630618117) (lf 3473695) (lf 801728703997820940) (lf 4630618117)) (node (lf 29140078370853) (lf 954875284275494988) (lf 8707709970787567370278) (lf 29140078370853)) (node (lf 97926681115943860034904130) (lf 927833887449923624) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1013431976714764496) (lf 950373879711924232) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 11476770955) (lf 3457357) (lf 1098966279539032078) (lf 11476770955)) (node (lf 25841543503883) (lf 918813497142902800) (lf 1044949469739221048) (lf 25841543503883)) (node (lf 59928551661581) (lf 1008922871206674476) (lf 59928551661581) (lf 59928551661581)) (node (lf 66527500509225) (lf 116009886548010) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 114908697059469) (lf 3449251) (lf 9003074038853966594068) (lf 114908697059469)) (node (lf 102816619602099) (lf 900803496679899160) (lf 102816619602099) (lf 102816619602099)) (node (lf 123709085573265) (lf 100067638165556) (lf 123709085573265) (lf 123709085573265)) (node (lf 7852679219) (lf 950362887279837232) (lf 7852679219) (lf 7852679219))) (node (node (lf 31337759301641) (lf 92369915854888) (lf 1062977066146562152) (lf 31337759301641)) (node (lf 31339638497305) (lf 1015836) (lf 31339638497305) (lf 31339638497305)) (node (lf 8120901657) (lf 113263120072776) (lf 8120901657) (lf 8120901657)) (node (lf 16846315707) (lf 7674512142180183867400) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1543577607) (lf 3195179) (lf 8707601870102859120652) (lf 1543577607)) (node (lf 88858040197222780681601030) (lf 16644595832) (lf 9002812842170206535722) (lf 88858040197222780681601030)) (node (lf 13893181639) (lf 102265856147496) (lf 13893181639) (lf 13893181639)) (node (lf 1925351) (lf 950352989259120652) (lf 1925351) (lf 1925351))) (node (node (lf 81000834017453136398098436) (lf 3408215) (lf 7674692289463813898254) (lf 81000834017453136398098436)) (node (lf 59926672416811) (lf 1008889885857382424) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510062301325) (lf 1144013269854748718) (lf 121510062301325) (lf 121510062301325)) (node (lf 1049465172316979368) (lf 1004396186398179364) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7674638247921714299016) (lf 878285499884830736) (lf 91270202982438) (lf 7674638247921714299016)) (node (lf 64324987412517) (lf 1143997876692549656) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728659) (lf 123157382692916) (lf 1728659) (lf 1728659)) (node (lf 136905641205973) (lf 116011093688376) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 972865490711117960) (lf 100060054863918) (lf 6936741473815424745508) (lf 972865490711117960)) (node (lf 12685107355) (lf 10603577374) (lf 12685107355) (lf 12685107355)) (node (lf 680011) (lf 116561923440716) (lf 680011) (lf 680011)) (node (lf 17114783983) (lf 8707601867903835865096) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 40133852274697) (lf 3424567) (lf 792710503989641228) (lf 40133852274697)) (node (lf 26940786663433) (lf 86871082516496) (lf 846773490995888176) (lf 26940786663433)) (node (lf 99135754527527676485877828) (lf 139649252048936) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693637) (lf 1004392886386851854) (lf 7315693637) (lf 7315693637))) (node (node (lf 81604190059559036492267526) (lf 3514795) (lf 6272631656766815633428) (lf 81604190059559036492267526)) (node (lf 59927477723149) (lf 756688308603781144) (lf 59927477723149) (lf 59927477723149)) (node (lf 100949364644900102929465414) (lf 1144016568389681198) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846250155) (lf 116009617260582) (lf 16846250155) (lf 16846250155))) (node (node (lf 46732801187861) (lf 954870333587488792) (lf 1098971778305130538) (lf 46732801187861)) (node (lf 134702859460787) (lf 123151745122332) (lf 134702859460787) (lf 134702859460787)) (node (lf 9003002017000365523092) (lf 113261912113206) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130803) (lf 1098994320172548156) (lf 16712130803) (lf 16712130803))) (node (node (lf 10478164998020038606860) (lf 136350381572142) (lf 846766893926121508) (lf 10478164998020038606860)) (node (lf 33538661785629) (lf 9150422816960100646942) (lf 33538661785629) (lf 33538661785629)) (node (lf 2056395) (lf 123159530176596) (lf 2056395) (lf 2056395)) (node (lf 3178761) (lf 1098953083654176776) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 548869) (lf 3244301) (lf 8781496930589865377800) (lf 548869)) (node (lf 1288081172555055126) (lf 819754099167117364) (lf 1098968476816965668) (lf 1288081172555055126)) (node (lf 11658900734477227950124) (lf 900806795214782494) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 6510321749) (lf 136354475212896) (lf 6510321749) (lf 6510321749))) (node (node (lf 79791760605869319544422404) (lf 3277113) (lf 9002803818478277361676) (lf 79791760605869319544422404)) (node (lf 31339370061861) (lf 92368640737296) (lf 7231970450385677025328) (lf 31339370061861)) (node (lf 128107132035271) (lf 113254932529196) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906709733) (lf 1004399483456716814) (lf 15906709733) (lf 15906709733))) (node (node (lf 113810124972175) (lf 3342691) (lf 8707601874500905631764) (lf 113810124972175)) (node (lf 26941189316623) (lf 918817891967926296) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300559) (lf 109959484866606) (lf 114912858300559) (lf 114912858300559)) (node (lf 68726792233005) (lf 1004406082137194534) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117108257235091) (lf 107212987154460) (lf 936845490254381104) (lf 117108257235091)) (node (lf 134702859460773) (lf 113254932529180) (lf 134702859460773) (lf 134702859460773)) (node (lf 581655) (lf 12214829110) (lf 581655) (lf 581655)) (node (lf 17114783975) (lf 1098994320709419076) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597579) (lf 3408153) (lf 6493920523659648335884) (lf 1597579)) (node (lf 15100813457) (lf 12483584058) (lf 801731996895559718) (lf 15100813457)) (node (lf 12685025441) (lf 1116979577328959518) (lf 12685025441) (lf 12685025441)) (node (lf 1040479) (lf 1004392885984198664) (lf 1040479) (lf 1040479))) (node (node (lf 7379454317793297612932) (lf 3227973) (lf 8707800028486463782924) (lf 7379454317793297612932)) (node (lf 97318121808009) (lf 8264961079325340647440) (lf 8781496953679609561138) (lf 97318121808009)) (node (lf 1663051) (lf 13422362668) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 950362885400789012) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361882121) (lf 3342703) (lf 8781442893991406600212) (lf 44531361882121)) (node (lf 1369121227842846736) (lf 7527091320773662916632) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 53331750395977) (lf 1144037459110920238) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503584176538450182222) (lf 1004417077522071594) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 3691192343) (lf 107212987269150) (lf 130852622024760) (lf 3691192343)) (node (lf 16577388723) (lf 1117002666804314140) (lf 16577388723) (lf 16577388723)) (node (lf 9076798002143725928598) (lf 1008908579434659898) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905708437720) (lf 8559919828922833928200) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 10000343173) (lf 3227941) (lf 1044923083876270092) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 13826023502) (lf 8781713119864653971494) (lf 88255274414894044026257412)) (node (lf 117111478853765) (lf 1144006672784932904) (lf 117111478853765) (lf 117111478853765)) (node (lf 843877) (lf 1062972116733624328) (lf 843877) (lf 843877))) (node (node (lf 7453250302387237781643) (lf 3440975) (lf 8707610878401625505806) (lf 7453250302387237781643)) (node (lf 90068884532266470469812234) (lf 116557896908816) (lf 8707746011679214305340) (lf 90068884532266470469812234)) (node (lf 100344827939107644646129676) (lf 16643981356) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13282196222757367775272) (lf 122608164274236) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 114909770817679) (lf 3416479) (lf 90170691354660) (lf 114909770817679)) (node (lf 8929061900174174208146) (lf 927825094444171288) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 941365585509941392) (lf 109963242962996) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 68727329415221) (lf 1062965522348212272) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10330573028832560988168) (lf 1008898686447255592) (lf 1099009161700474990) (lf 10330573028832560988168)) (node (lf 11511308765289750364200) (lf 756691607138664478) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 15101272265) (lf 954873080487510088) (lf 15101272265) (lf 15101272265)) (node (lf 8389566573) (lf 801728703729385480) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 10134560903) (lf 3178801) (lf 8560036924712169029644) (lf 10134560903)) (node (lf 819747502366670982) (lf 139651063988348) (lf 7674692304856976687146) (lf 819747502366670982)) (node (lf 1646665) (lf 9150503887250951602216) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 122604942196748) (lf 1925315) (lf 1925315))) (node (node (lf 918813498284261508) (lf 3359067) (lf 738678309751390228) (lf 918813498284261508)) (node (lf 59927477723179) (lf 7526983234382605828120) (lf 59927477723179) (lf 59927477723179)) (node (lf 8707854109071898132676) (lf 1008906378532012078) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976939) (lf 1004406082002976804) (lf 7449976939) (lf 7449976939))) (node (node (lf 82814444134824463330082835) (lf 900827137522073616) (lf 1071947981517602854) (lf 82814444134824463330082835)) (node (lf 31339638464533) (lf 810740295393411100) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632900) (lf 139650057355316) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1117027414004498612) (lf 129756532932664) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 3959644179) (lf 109964249595950) (lf 6567833613938326896676) (lf 3959644179)) (node (lf 12550824107) (lf 98966650126366) (lf 12550824107) (lf 12550824107)) (node (lf 104576584825608356753915930) (lf 139651667968076) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8389599329) (lf 6936741458422261956616) (lf 8389599329) (lf 8389599329))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293455) (lf 8707800026287440527368) (lf 77978150488493595035746308)) (node (lf 10805829775) (lf 98966986260532) (lf 8707709969688055742500) (lf 10805829775)) (node (lf 1532087) (lf 9371864810638310735902) (lf 1532087) (lf 1532087)) (node (lf 6241820749) (lf 16644014200) (lf 6241820749) (lf 6241820749))) (node (node (lf 92919001325703) (lf 3391803) (lf 846753699786588172) (lf 92919001325703)) (node (lf 57728185999397) (lf 837748699420786704) (lf 8781496952580097933360) (lf 57728185999397)) (node (lf 128107668906181) (lf 837768490630152236) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443613413) (lf 950362884998135822) (lf 16443613413) (lf 16443613413))) (node (node (lf 927820697673220230) (lf 3260777) (lf 6936723450620822208532) (lf 927820697673220230)) (node (lf 61026049810471) (lf 1116976278525018136) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405532684431) (lf 954876376337989678) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788191944845393964) (lf 1062972118746890278) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 117110136316053) (lf 107214866432028) (lf 97867272749106) (lf 117110136316053)) (node (lf 1098981675319574692) (lf 139646432821276) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1777863) (lf 9150485882748046737466) (lf 1777863) (lf 1777863)) (node (lf 66528440393785) (lf 1071984269629177960) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 1089541) (lf 3440925) (lf 7674512144379207122956) (lf 1089541)) (node (lf 352291) (lf 1144021520219095098) (lf 936839987327336486) (lf 352291)) (node (lf 1614019) (lf 11274649640) (lf 1614019) (lf 1614019)) (node (lf 2089183) (lf 1004399483054063624) (lf 2089183) (lf 2089183))) (node (node (lf 1006739467) (lf 3293511) (lf 738678309348737038) (lf 1006739467)) (node (lf 792726454291169416) (lf 837748703850086416) (lf 882808885621522488) (lf 792726454291169416)) (node (lf 13758980235) (lf 13690830892) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 1071972719723921428) (lf 16577847527) (lf 16577847527))) (node (node (lf 82209907429028706310520840) (lf 3228021) (lf 846758097833099284) (lf 82209907429028706310520840)) (node (lf 1466419) (lf 7379535382582227583000) (lf 1466419) (lf 1466419)) (node (lf 12396644407632502292552) (lf 136347764326446) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 140203773452495) (lf 1071972721200316458) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10268893319) (lf 954870333990141982) (lf 1044938478381236284) (lf 10268893319)) (node (lf 1107986125593821334) (lf 1144026463994478620) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120901717) (lf 139650460008506) (lf 8120901717) (lf 8120901717)) (node (lf 2056315) (lf 6272532570977943535624) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11074117765) (lf 3162407) (lf 6272631652368769122316) (lf 11074117765)) (node (lf 810740302977712260) (lf 14228676692) (lf 7231916403891613597738) (lf 810740302977712260)) (node (lf 7822338331541218279556) (lf 98967321215016) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942187) (lf 950337596096102412) (lf 942187) (lf 942187))) (node (node (lf 24740957921293) (lf 3375445) (lf 8781415869095107444750) (lf 24740957921293)) (node (lf 128655344099490) (lf 9664692240) (lf 8707908141265799938108) (lf 128655344099490)) (node (lf 130305886871749) (lf 139646433460268) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108608430249) (lf 129756533358700) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 114908697043081) (lf 3359103) (lf 1044925284241702948) (lf 114908697043081)) (node (lf 31339638579237) (lf 954846692208443416) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 918833288352202804) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 1098994319367241776) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119307280490633) (lf 107214866432044) (lf 6936723459416915230756) (lf 119307280490633)) (node (lf 11511308765289616048152) (lf 918821190502809630) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14564270233) (lf 139651399532616) (lf 14564270233) (lf 14564270233)) (node (lf 114852565098911132447113276) (lf 1044923083607834632) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11208351879) (lf 3195187) (lf 6936741460621285212172) (lf 11208351879)) (node (lf 1035927981061849222) (lf 83572547584016) (lf 9002857878166480322602) (lf 1035927981061849222)) (node (lf 57729796874309) (lf 116559507521576) (lf 57729796874309) (lf 57729796874309)) (node (lf 8929278100447367282850) (lf 1044951121422778380) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1171471) (lf 3490139) (lf 801728704534691860) (lf 1171471)) (node (lf 59926672416805) (lf 9371657641756916432920) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854107422429315212) (lf 1144014369366392878) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960235) (lf 1062972118612672548) (lf 16040960235) (lf 16040960235))) (node (node (lf 7748434236364146507923) (lf 107212048400400) (lf 93469226237994) (lf 7748434236364146507923)) (node (lf 64325524299813) (lf 11274616860) (lf 64325524299813) (lf 64325524299813)) (node (lf 134704738771093) (lf 837769594571014198) (lf 134704738771093) (lf 134704738771093)) (node (lf 1117027413064843444) (lf 134154579509304) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 12550627475) (lf 113262784528430) (lf 8560081973902582349860) (lf 12550627475)) (node (lf 9224218816401005428890) (lf 7527091324072197799966) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056413) (lf 954876379022393422) (lf 2056413) (lf 2056413)) (node (lf 3219847) (lf 6936768480020026228744) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3522833) (lf 720654015100207116) (lf 1335429)) (node (lf 10805829785) (lf 12214255651) (lf 8707908128071660404772) (lf 10805829785)) (node (lf 2089143) (lf 116558836432926) (lf 2089143) (lf 2089143)) (node (lf 6241755165) (lf 116009886015530) (lf 6241755165) (lf 6241755165))) (node (node (lf 92919001325701) (lf 3522875) (lf 7231970430594467725324) (lf 92919001325701)) (node (lf 57727649128457) (lf 1143993478645383184) (lf 8707800048277673082928) (lf 57727649128457)) (node (lf 128107132035209) (lf 12080021548) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547813) (lf 1062965520066510862) (lf 16443547813) (lf 16443547813))) (node (node (lf 1187857) (lf 3195245) (lf 6936741465019331723284) (lf 1187857)) (node (lf 1450033) (lf 10200924184) (lf 1450033) (lf 1450033)) (node (lf 8781650092016033906830) (lf 1144027563506122798) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130307833233612) (lf 1004399485335765034) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 954862087250813074) (lf 123156241842204) (lf 1062947379332612146) (lf 954862087250813074)) (node (lf 1499191) (lf 900819985864507420) (lf 1499191) (lf 1499191)) (node (lf 2023635) (lf 918836586887086138) (lf 2023635) (lf 2023635)) (node (lf 8121131065) (lf 1099008065611399276) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 4630585349) (lf 3359007) (lf 747685508469276684) (lf 4630585349)) (node (lf 1400995) (lf 109964250021960) (lf 7231970444888118886438) (lf 1400995)) (node (lf 46734412161093) (lf 837761893560336424) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 950362884595482632) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 2885804043) (lf 3375437) (lf 801728704132038670) (lf 2885804043)) (node (lf 1044931881915941000) (lf 9371846788543219826704) (lf 1071960072789655608) (lf 1044931881915941000)) (node (lf 59928820162629) (lf 1117005965339246636) (lf 59928820162629) (lf 59928820162629)) (node (lf 15503777959) (lf 90170691674148) (lf 15503777959) (lf 15503777959))) (node (node (lf 79724190736521) (lf 3252619) (lf 9002857866071852417044) (lf 79724190736521)) (node (lf 92487031319406406334308386) (lf 7527172385566955733016) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912858316945) (lf 7527091336166825705524) (lf 114912858316945) (lf 114912858316945)) (node (lf 139654017663182) (lf 116010288349232) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 12282224791) (lf 89620801880094) (lf 1062957274937262148) (lf 12282224791)) (node (lf 31339772715033) (lf 15033171996) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288921) (lf 112163608428616) (lf 6510288921) (lf 6510288921)) (node (lf 17114816755) (lf 7674485120582419595272) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13221798021) (lf 3309863) (lf 6936714439023520940044) (lf 13221798021)) (node (lf 1026919682161262724) (lf 15033983072) (lf 801734195918815274) (lf 1026919682161262724)) (node (lf 1630279) (lf 100066832859176) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 122606285062156) (lf 1990885) (lf 1990885))) (node (node (lf 80999653353768227677749252) (lf 3490133) (lf 8781451897892126474254) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 810731499300290584) (lf 8781713142954398154832) (lf 26941055131685)) (node (lf 130306155323589) (lf 954862082686615598) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835670185) (lf 950350791846445092) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 114909770817673) (lf 3473791) (lf 765703206855852070) (lf 114909770817673)) (node (lf 33538661834773) (lf 10201563160) (lf 33538661834773) (lf 33538661834773)) (node (lf 1745107) (lf 927840487606960180) (lf 1745107) (lf 1745107)) (node (lf 112434676557187076642734132) (lf 1044951123972915250) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 972865490711134356) (lf 136347495456812) (lf 6494019616045590200356) (lf 972865490711134356)) (node (lf 11585104750433446215706) (lf 1116979577059901470) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1007709) (lf 113263388508236) (lf 1007709) (lf 1007709)) (node (lf 14093884496544902529118) (lf 738665109437841416) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 7305658333200028598407) (lf 3424565) (lf 8707628891700623392780) (lf 7305658333200028598407)) (node (lf 22542605918217) (lf 9663905808) (lf 6936777509209513541680) (lf 22542605918217)) (node (lf 57729259970569) (lf 1008898683830009896) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258181) (lf 1098994316951322636) (lf 7047258181) (lf 7047258181))) (node (node (lf 43432789794827) (lf 3408225) (lf 1044923084413141012) (lf 43432789794827)) (node (lf 33538124849165) (lf 7822176175558769311768) (lf 33538124849165) (lf 33538124849165)) (node (lf 61028331806735) (lf 12482723886) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846282987) (lf 950356289538883622) (lf 16846282987) (lf 16846282987))) (node (node (lf 29139004497941) (lf 878304192119652376) (lf 1044928582776586282) (lf 29139004497941)) (node (lf 93091568025198314593222676) (lf 112155286667292) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8117540287063797563540) (lf 112162400469046) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523800691) (lf 1062972120223285308) (lf 8523800691) (lf 8523800691))) (node (node (lf 10478020865789331144716) (lf 123158389325870) (lf 6936777502612443775012) (lf 10478020865789331144716)) (node (lf 33539064438813) (lf 7527109338470707314718) (lf 33539064438813) (lf 33539064438813)) (node (lf 1728715) (lf 139651802185806) (lf 1728715) (lf 1728715)) (node (lf 3318163) (lf 846751500763332616) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3277077) (lf 6936615359831718608908) (lf 1335431)) (node (lf 15100813471) (lf 107214598537270) (lf 792724797640802342) (lf 15100813471)) (node (lf 139650460467358) (lf 1008893186271871006) (lf 139650460467358) (lf 139650460467358)) (node (lf 14832804045) (lf 950340894362599432) (lf 14832804045) (lf 14832804045))) (node (node (lf 110512261243017) (lf 3350935) (lf 8781496932788888633356) (lf 110512261243017)) (node (lf 128104447402149) (lf 79173159075856) (lf 1062947375842525234) (lf 128104447402149)) (node (lf 8560226109437932765320) (lf 918834384642424876) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944167) (lf 950350790772703252) (lf 7449944167) (lf 7449944167))) (node (node (lf 26939175854089) (lf 3342701) (lf 792714902036152340) (lf 26939175854089)) (node (lf 26941055115281) (lf 98966247473176) (lf 26941055115281) (lf 26941055115281)) (node (lf 44535523155985) (lf 116556554731566) (lf 44535523155985) (lf 44535523155985)) (node (lf 1957999) (lf 950362886877184042) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 10939760668) (lf 107762877497400) (lf 1237015)) (node (lf 65424767508519) (lf 12482723868) (lf 65424767508519) (lf 65424767508519)) (node (lf 1826967) (lf 116560715481146) (lf 1826967) (lf 1826967)) (node (lf 113643491687329514818043960) (lf 6272523563778688778248) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 2483200005) (lf 3490079) (lf 87970325921804) (lf 2483200005)) (node (lf 88253503491431971867082756) (lf 13691805772) (lf 8781496947082539794470) (lf 88253503491431971867082756)) (node (lf 97926681079912863791333380) (lf 954855485616799784) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8302034753247350751392) (lf 1004417075240370184) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 13624254603) (lf 3490125) (lf 6272631653468280750094) (lf 13624254603)) (node (lf 58827831894059) (lf 9371864802941729341456) (lf 1062977062656868408) (lf 58827831894059)) (node (lf 100344827939109294114947140) (lf 14227767340) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282196222757368004680) (lf 122606956314666) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 88520417992841) (lf 3187075) (lf 747687708834709540) (lf 88520417992841)) (node (lf 133603213615283) (lf 112160387203096) (lf 133603213615283) (lf 133603213615283)) (node (lf 123709085556937) (lf 819754096549871668) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577896691) (lf 846773493344731184) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759285257) (lf 107213658374184) (lf 1071984265401319528) (lf 31337759285257)) (node (lf 66524279119913) (lf 17046683676) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101272277) (lf 9150512912042392404040) (lf 15101272277) (lf 15101272277)) (node (lf 16846250171) (lf 738678308946083848) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2617319431) (lf 3244331) (lf 9002749775282748817420) (lf 2617319431)) (node (lf 88859811120685952419553314) (lf 1335420) (lf 846770192461004842) (lf 88859811120685952419553314)) (node (lf 13490512007) (lf 837761897989619752) (lf 13490512007) (lf 13490512007)) (node (lf 1990887) (lf 950356287794053132) (lf 1990887) (lf 1990887))) (node (node (lf 112709673787531) (lf 3424599) (lf 8560136005003482988558) (lf 112709673787531)) (node (lf 33538124898341) (lf 10200776728) (lf 33538124898341) (lf 33538124898341)) (node (lf 130306155323533) (lf 837769590141796398) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150634525732254580904) (lf 1004399484933111844) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7674638256168252850312) (lf 107212047613968) (lf 846768000148668454) (lf 7674638256168252850312)) (node (lf 64324987412501) (lf 86864371630108) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 9150593965840568942644) (lf 1744981) (lf 1744981)) (node (lf 136905641205941) (lf 122608163455032) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 2080612379) (lf 107214597963822) (lf 7674611236765148987428) (lf 2080612379)) (node (lf 16845873339) (lf 86869740470302) (lf 16845873339) (lf 16845873339)) (node (lf 679963) (lf 9150539935839179931724) (lf 679963) (lf 679963)) (node (lf 1148555360443678942) (lf 747672308692598792) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 40134926016521) (lf 3506487) (lf 6936768482219049484300) (lf 40134926016521)) (node (lf 57727649128487) (lf 711647914283483152) (lf 936845484885475376) (lf 57727649128487)) (node (lf 99135164195684672269221896) (lf 1144006672785571880) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315693605) (lf 1004393985898496014) (lf 7315693605) (lf 7315693605))) (node (node (lf 81605370723237347941498886) (lf 3539297) (lf 6493992585651732906004) (lf 81605370723237347941498886)) (node (lf 90673421238059478307651596) (lf 9371702677753190219800) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100948774286038799349235726) (lf 954873077803057198) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15772246187) (lf 122606687027238) (lf 15772246187) (lf 15772246187))) (node (node (lf 83417800140907063963435012) (lf 1008895936929988632) (lf 801737501433020464) (lf 83417800140907063963435012)) (node (lf 99517816152213) (lf 360476) (lf 99517816152213) (lf 99517816152213)) (node (lf 729159) (lf 116560447045686) (lf 729159) (lf 729159)) (node (lf 17114800375) (lf 1044951125180874820) (lf 17114800375) (lf 17114800375))) (node (node (lf 85837127663780156267462668) (lf 10939760686) (lf 936838887815708708) (lf 85837127663780156267462668)) (node (lf 68723570810925) (lf 837756400431480862) (lf 68723570810925) (lf 68723570810925)) (node (lf 1663131) (lf 136353669906516) (lf 1663131) (lf 1663131)) (node (lf 3227913) (lf 7231970428395444469768) (lf 3227913) (lf 3227913)))))))
set_option maxRecDepth 524288 in
private def p38198 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x402c34087f327594ece496894112154dee9bd8326a763157c2b2900b275f10bc22ac4e308a94eb621586810aca110a9d5c23300a60e1412b5393a6863fc416d9368a6ef10ac9c94183a6e64d0c7f8823303064d14805842b2756094c128802f009e014c7d28fbd05b60bd41788fe9201e40049bb86f5070e3fd48098ff927271c6c340856527254eae0c19345201610ac9b993431fe219c43498697201e404c17a82dd05e63e947f49001009e4e7c05e838506f23ef47fa8ff901d61594020939389661fcc221486d927e21b20c1c1831ff130b62fe84ec91371fdc4994183a726404c0c18681268a402a0c1c18320024e4c80987c9113630b29c8c42f08a9226e9c88fa5030640049c9901326e6015c029900b1f7a07d42b2840911361fc449787970ead4ea603a85a6a74f1a9c36e53a58f2e1d429d1c6a70db54e864548931924a24c29c8c04f185930c638583232732245a616d3431fe208cc129868d201a0a546174183a726404c9a18ff1046638f49d083851f7a3fe40c1804f04a64d14346900b201a159414a8799185a20846184183a7423fe41bc8ff5070a3ef49c9901326e63e9401c9345201610ac34085650fe6110c2598183097a403c99cc69326b5060e7d2934520164e4c809868127420e147de8039085615949b983791fea3fe43f9844302ca1cf49a18ff104663fa49c893390d26094c00893a30fda206c433892b0302060c3a980d107860c829d1c0b327420e147de83791fea05949c990130e7a08c47fc93730466216c43682c506721bb41cc90111fc61acc13547f382ca1cf411888a311521fb43f9886d103e24c49d18338a673402c7d29339201d4e8e3a983bb03014e869b9938b20164e74349900f273e3e942758c93897a324a9cfc233009e093a99cc6eb045e02cc25e9338a73b08cc128539384661a5c9c99001070e09429cdc06f04d54e664a08868a72f4d0c7f8823306120c1c8088fb701821ce29cac26704d2006c32e82d4a7274e4c34b937304660944129838b0702004c0278fbd1ff23fd47d281f504624e5420288990fda4dbc4368fe307320cd29cac23307a20b329c9c69726e608cc7f4822f27220944129838b07020e1c0278fbd1fea40047d283d326d94ce699c82c4a7233fa49a18ff126360c0c9c8806f1f6d4e467f493431fe208cc98d830504d61acc808533b84664cea99bc233266d4e3e20b8732923f1fec48f538d927e213a9c5c23300ae1a6412a538984661a5c12848538fe2214a430c861120f19443fd8906a703013c12b5373a6e63fd47fc834b04660d441a98fbd2026014c34b8256a6f310c4038850f0d6211929b9d3731f7a08cc1a5805304ae195c34b901302da0d1c9bc9380a70f216c9c2c7ed10ce0c8a9c1c6f10de6180a9c0c3d920014dfe1d2931aa6fb0c8c9bdc84f127e219a9bcc3651ff14dde0278fa500264d0c7f8823305e20bd4800900f263b0f8498e537584661a5c3a08257002a0d129b9cff906c60dac8009013069608cc34b8257002a0f649a35371928221729a6c29b04664dbc12986530caa4d329b7c011002609ac32e82d0866b059419a48738fe621ca9b6c1f501660b9420282c126ba22629b5c86d127e22029b4cfe926cf1bd438a5365885e015c34c8450a6c7199438a5361885e015c34c8452a6bf221c3f9890f0d8120862e1857a8fef1fdc410535d927e216a9adc6f50e2d4d664289357928221ba252c23105060e642525355a66a4d4e42787ed26a3242436044a5894a4d3e0058338a69b09ac278c01b05a113ae27885ed09d520264798808a697201c9a4c937114d4d1e3a08346a68b08cc02b869904a54d0e2128fcca6830e647fc533f9232211e49b8846a67b1bfc06282d2a6771a5c3a08347002a095a99cc70d10b624fc48a533786820d0c00a865704ad1c6638c86550e394cd61178063061a0982999c8112663254441b532f8bfe13a2089c589107624f446f41118222006c089532d98422b340798df2a6574cb49958ab90a362b02996cab31b6e147c6de532b8a52148c6eb53258f2a4c92994c05f0d420982993cc7b18f21d2463753258f8e383a991c4791b954c8615a82af0d1a1b6298fc0c1263b1bd416a4c8585b20f4c642531b9fc63fc41808fe88dc718ac2e385450c7d1b8637186530dc14c6631585570b7e169a98bc62b0b92190298ac62b0a6a12ac289448f817a038a242c48f090a169a989c6fb0e690fa61f383490cca0b521d3c74304720e9c1a483e707d2031a988c6fd05a11efe1f787bd8f7e1ef4337530f869a0f12252c6a104c5127e252858f093d4c3621785730d2a115237bc6f90dee180a985c5cf03b14c262e781da8d93251c46846c78d92191c36353078c2615a40fc930591a624f441753038c1a07e431b9301905a251c47b52ff8952130297ec62f0b4e1f6430152fb8b8e18ac29c92f70bda18f297cc62d08ba12ac2998512a5ef117497ac62b0a72144a979c62b0a7e187431e47398df60b5239bc7390cba1cda978c1c725df20dc4a88824a5db17440ed4959907e23f44ac43e583c60fcc1ea41dda5da0b4c1f2860283a707742c981d2a5db0f8c06182d2a5d70cac129801305a14ba634f86ed0e554b9e34486d8a5cb18a40ef92e0a5c70cc41d052e18352081a96fc0bb017e180a96ec6690caa014c12b52db82da0d1296cc22b0485) (ReplayFast.packedGroup 6 0x1ab4151939a88ab060c7ed822b08a91fee031830d04561fec13086470c9609049a793928ff708ac4278851127e2504421885d048219249c9445584821fec11f867f2026115480753b7821601b42d3489d924a22729dac16d07064d1a9cbc8451282220a9c9c0b7061a0b129c2c61b0af14e062e686d70f514dce107810aa6db03041685359885612f4221534fa6ba210a9a0c011021522ae47988aaa63b4e3442144e589a61394301530d82da402e0268192991f1a843624c8b88be00b2641c42b0aca110249ac2390cba1994137801d06912436422939906451fb611c87ed10e3006c011826f0cbe0d223f6c23910e209bc00e806f06923edc33283030fd921c632e86b305aa40441828fe890df08e40c18fdb05da0b5c1778fa51fd2403c05e931c90bf060c7ed802f008600fc8058fbd0ae605b40cd44558d1e060c7ed802f008600fc01d900b1f7a3e94217857308a91fee115868306de09023f8c6e70e151fbe057811b01ad1fb616a8fe88f5b17042d3471d8d121b72160c0550ae6066a15fc1831fb60d3c7fc41f180aa4c320c1c7ad0e3a3fa40c182bf03e107763fd893483070b043d6864b0c92060c14f900d1ff2077413893431fe20c8c43587f10f36243436047ad83060b0414f900d19161a7c8088c8320021fbc437838110e20e941e887ed10bd1e963d285910f59322e6458c832001322e0c182c1053e40347fc81dd04e24d0c7f887ef10de0e0480986750f320e943f6832319031b044358899926e2432438c2c1074a1fb40c18ff9053e4034809879903ba08cc3598c8b04de00741a487430f491fb6160871d1fd24d0c7f882330fd921be38e8fe91fea0f4c0f8885f83064d0c7f8871d1fd208bc0ee8271270e0b0a0f8c2c10e3a3fa40ee93431fe208cc182830320223edc359806f04de103c65241ef83e207bc01647efa6863fc4160871d1fd207749b982330fde3fd41e98c8f081e1fb464047ef85821c747f481dd26e64d0c7f8823319020e943f6c30506064044327cfb70d661026037826e85831c749a1931b1fc63fa411781dd030609c49b98ff9056a1a3442f82c11fea0e6412f88510fde2174437840920020f4c19b864f0585102638e8fe9045e07749b9823327563ef40b283390c9e1cf4162901301660e1c9c08fa48583217c160871d26864c6c7f18fe903ba060c13893731fe24d048008c8104920dfc1c08fbd20264d6480786eb0f9a4d3c3f6886711320c844388408a6b3060c9a182b50d1a4d649b4c6ef0e294d6680893431fe21c7498d818303ba09c47f48fe310be1bb49c2934f845e213c42d826100120b129a0c379190120164a08804990b1054085485f83064d0c38e931b03ba4dcc42f82491901217e642818326863f8c325871d26363fa411781dd04e23fc442f82c500124df412e485fa6863fe4642823303060ad434682571fc61c7498d8fe9045e09c49b9885b10ba1fb43f7888110a20f1c12e800910be3fd41c087972025321638e934326363fe40c182b50d1a3f8c119825707323fd41bc90010702404c0ee939290e3045c0fa80e31f49217e38e934326363f8c7f4822f03ba060c13893730c961934162885d10be1fbc3f88ff910a221c41cc934f04b90cfe3328732858302b4013871d26864c6c7f18fe9045e07740c19373046632041258c8507a20b0442d885f0fda1fc444c88712682193434e86a320223fe419b8ff506f20e0419f9001202619bc37784070f9a403a9a0c0ad0e3a3fa411781dd26864c6c64283d1058221743f7885126e632047f1818304e2097c99a8fb701724da47de935920020de49a0536986fe4d069a08ff4a6b33e9438e8fe9045e4dcc9b64c8583064d0c38e931b1ff207749b98c8104963f8c7f4822f04e24da47db8063190a40049d5838706f23ef48098ff502ca1cf41cc833926b20972642c71d1fd207749b98c8126863fc46428ff50702404c9c9c7c919191fae3f5800ea6d31c747f481dd26e632049a18ff101723e946419001190a3fd41bf8fbd03ea2dca641c4231f991c760ee93431fe208cc38e8fe31906006c05e80c11f4a05747db811b15120c2c80886fb0d660b3c207826e99071c747f181dd26863fc411982cd05a21bec8088c89081e0c2c71e8fb68e3b1c747fc81dd030609c49a18ff10466320c1cc8ff506f20f9c1c09001272e404c9b482d30dca1bd4807867b0f9a30c29b4cff919060e647fa83e7072e08cc01183490cca0b3a641c1dd26863fc464180bd01823e940ae8fb702360c1c5444c8383ba4d0c7f88233059a0b4437d90110612103c6414e3d80de0b4432e826e8e3b07749b98c96866f08b41cc833687c71a4c38a42118422042a0eed3431fe20774349900f05e6400416e8fe90caa08cc17a8fa5017a0f6c16941dd83ba40049a18ff105e6403c16c936883bb4d0c7f893ab1f7a0f8c017803900823e94805871d201e0b740ee8fe88e3b138c38e41dd846638f471f80bd03ba03aa1f1d3ab1f7a4d0c7f882332726403c17a82dd1f4a3fa402780bd04ae0f8c07544d18dfa180a1f1c3791fea0e1c8098ff9017a08cc71e8e3f09a215941f144d18966403c33d80bd26e608cc71e8e3f0fe64eb41f1d00b03bb138426881dd0dfa180c1f182cca76324dc48c5393a7563ef49b9823327263e940278257070e0de48098ff51ff24ec438e84b309c6)) (q (ReplayFast.packedGroup 6 0x4bce2e392f2a80f08142f184fe90df069c2db8623038e501c437548d895613b2a45c04501413fe63c38ff8a91318b422e85a6a90f0dac1b991fca90b223c41c548383ae076c0c3942283d718c40f554818aca3d3aa3fc62b0c3a14fc31f547d8efe1eaa9d8c70d114f4ec445354758c32078c1fd81fa92971d3ca3a48bf929623f445f547b8d1a1b72a3cc1b103b151de468847c927724ec3cf542d8b7a1864a1654758c321004a2b54738c3a14d427354718c52068c103546f961a05e465f546d8a425172128c23304a151ae12d9220916b24f445a4835914220d2a34c7830f55519e3da83e4a8cb0c7412d915881c3038401645698aa215a2a31c0d103f951860bb86130e9a4d0a891c179268501fe03f8134a107448c84181f52515517e35e8ca6a8bb116424054358c2e50d2808c6132021516e2e887a6a8b308cc1c7545782fa4042a2ac77f0f4d514e0be81faa89b0e3ca268390874720ec43e83a28feb003c47987f4a8a31a1c3374c9f951a034464f544f8aa205c42b5544d80a6094aa25c09b03a54b8631492e0a89320b440948d791fa235a40bc8a1102d230e4a888c2a7af011407141c9846e4f5a0e0c1c90b060702a0fc62b0432507aa23c5510b5e05f43a686130ad515d62ab8574a88b034428f813090bf155c42f54438b2616943d354178b62505aa20d23d0976418a080c1ad0c62085410981db03ae04040c29422a87f096c1d1486592522192a1ec17903f515e62ab8578a87718640bb941128734fcc0e2542d8aa205e4a16418983220624016543783c60fcc0bb81faa86b03440fc54338956180a42ec18700590c86190885ca86317140eb542f8aa250b63a4856aa85718642de874927c950a6315941ea84f1434088542581364c2249dc6c91275508e04a808d00590e861d0887b87aa21ec447c947111d50862a884370acd507e2e5864091b7254446d8588a83b0d548a3495792ae232649488c8a83705e43a49342a83301f40e3541782f20712a0ac0d120914b8e3ba83b525c50f9619883e48af3063c2bc54138f061e9aa08c177080207eaa07c07d038509463468250a81b16cc2968636a55710dc95553858aae4e12420c8a11081502e8ce91b506d24522a04c61d0a8618fa43ec93d10f9501e47c8829927a20a29f0c7810efa19ba497c937125d4f7e31181e50c6e23d44a881a327bd20de9f08836a80b1ee43db866ea80701340c99401804603aa410c55710414ffe188928ea7fb155c30f8578a7f7155c2bc4575888a15d29fcc6870e294fde2ab8574868305b41a053f583f64fce4168826a7e3077c0d18fe3040d4e6697781c48157068c9cc40a98152004405553ef8d4e4fb634386dca7d71aec3d553e980fa11fa9f3c75b0ebe19ba9f2c17920231544808483f866220fc1f288fd11294f8e2e881d6a7c3254447a53df906e081a9eec7710f554f6e2e88ff4a7a718ac9e953d991fa20cc0fd41eb83d6040410953438b6215449a153d78dea0b424a7c951129d4f5608c81f8a7a7170c30d8640a7a307943d9862903520cc41ea888f128e20e410353bd88ba128a4a2c94712894e6631481e5040d4dfe24188d191a2251c459500d8ba24032469c93d11a54d0e2b581c5263723444a38826a02723444a38838a02315ac807c8d3127a20bc0fd500d842e06b40eb4ff98d4e1f7a7fac1b103ad3fc647e883e905b251c4164fe983be4b947f1c1fb1f7b20dc4a8882a9f6f1dfc7d2c7611c7f170c3d34c2b88b211fa437c5b70c6d090e021824290bf187c222857690b71adc35a85a6909f1bec39947fb8cea1e5436047ed8cd21974034826a8c9f013407542bf85860afc7fa44558d0e1b6a190c94110d20c9216ac68f0e290b1e09d80e285870b5422a8ff903063f6c9a18ff1050e0b0c157931b18550b0e161864f1f6d0b0e16a8fe305864ef422a82c7108624fc4278ff903063f6c9a18ff1050e08e411583070ff6018c7f482610d46404439c80bd06423e9216ac2c3277a11541638843127e216c9a18ff10472060c7ed822b1c7e0e943f6893501da217c16a8fb71fd202dc9c982c520221bac359900f04de09a403a82b70e6a1a1c28984ab0e25217e0378409056e099a22ad3431fe2060c7ed82eb10de4002190c2c3277a3fe40c18fdb26863fc414382ed02360b1c22a83208c9f0b0c11c80c1059911569cc884488131ab420442c7858e40047fc81831fb64d0c7f882871f7a217a163cff903063f6c9a18ff1050e0d8422a42c387a23fe40c18fdb26863fc4143822b07ce0f647f4900105ae0d8422a8843127e216c1639011060a1bb416142c79ff2060c7ed900106c24d0c7f88fe905ae0a1c22a88451282242c421893f10b640349a18ff103063f6c7f482d7047208ac16382c3016e4c6c9bf864ea01b3fe40c18fdb26863fc414386e50c92192c375900f0e2a1a3c3439013201a4f3e3cc86c0a79b1e6c36053cb8186180a9e4c6f5059d21c605e82cc81db08e443840e981d2004c07653c78cba1c529e2c19503760f3a9e1c5cd0b4d4f062e881d890bf060c7ed822b048208fc341885f202513c635986fb09e209ba7dec1831fb608ac1be837b20263ef4341803f04894d8e32b9362a77f1a1c35682a30db54ef67fc81831fb60d9c1b48fbd276a404a9ddc4bd0e194ed611c93b4a7731a543b353938dda0c4405b82c4a69f) (q (ReplayFast.packedGroup 6 0x5566a0287deaaaf4cc49705555809e095a36ac6cf0daa19baaa9d33101555546377866ea9f303cca7c8500aa9f1b5c3d5554d81e60812aa5c48b256155269a4843e997b552458485b7197955262d885ab161521be456884c8e5f01ec305886e8e5b1cbc396866eaa8f10dc0be892caa8b05f4a3b55398fbe1c7ca9c8502aa87077c10354ab8ace52ac26455418c1e4bfca558566aa7f10dc821553d91c222daa9dc7b311c154e64658841041154de4159331118653fea7f8204aa6b1a542265533835e0292a98c0b901c554be0d881daaa5b117428845e18bc21312a95c1df03f554a625488e0aa4f014422755258b4a075aa91c5ff09d9548634a8452aa3f1164a41551d88a61a44276551b80de09baa8cc7992349545e41b8636aa2b02640e955138efe1f7aa88c09903b5543e369866eaa1b1a649c8550b8a5618daa84c5a503b5541e46488faaa0b06b40ed55038ad61b24a80c8f70c6d53fe2c384fea9fb1474a4154fb83ca4b82a7cc5e3040953de3778716a65316fc99454f580d20ac2a79c82d03f153c630e9316a99b0344a66537f886e183c9bf8568a9df068c07981c329db20a446354eb8172039aa74c6c90ad5539e22c80f329ce231a98dd31b0ad5539e45a8480a9cb22d423f54e38c2205ec3a7856aa98716ec3a2857d086a120ca61847ea9c317f427754df898a22f441854dd8dae1b4c22854db80ca028aa6cc01d0325535e3ef871f04161404a6ac8c91079534e26f80e6a89f1d14a2754d18096011427554cf89ce014422954cd8c2e20b445c81f90bc61302a65c04d01c553262f184c6a98f1b9c33986c30e1a5316478890a928f120c468c8d10acd231e41d88c7128d530e2c38799038d530602280e70036028aa5fc45d0a2512be25784e8a97b069c1dd81c6a9771b04474890aa973012c22754b78d1e1ea2a5ac4ad0c0552ce05c80eaa963172431e54af8346077c10249579f7a081227ec95709f952b621b8569097e52ae45e88d4a8ef183c21b94770ad152a60b58212836706cc01654a7886e46daa52c69508a11dbe25585108ed31dbc32b8768a947172432254a18bc613faa4fc8db119d52762be936507294f7e30b8179282e10dc9ef48eb8fea23aa161c2c303060e3aa4dc68b08a152662de8179285a4c6e98d81c2a92f186c2df863ca90f015c34c8256a90712a427e545786fe0a7c1d754118c1a524a9f2c5c30f4a4fdc9fd86d327c950369fb93fb03221142a03c6d70f494fc62d087aaa7cb015422853dfa63615a29e4c5cd0dae12842d087a8a72b187431e53778dae127a9b7c68b08994d6622e849aa653186c320486f876e21ba983c047009615da035c06b0b4d4c0e22493f69c7b12fc27e88c3116d25461a99376928f1894a0349418b8a520a49fc61328ad24f631493f0926f184c9f247f386a61fca496c551260d24a63119302924f16dc9ef49258c3250421f4c23907d10e9e01183a692430dc4a4349178c465032121c6850485244e11b9394920b08dc71e47f18ce61fc2481c2372791240633e935889e308dc278433584620cd247ec2852651228611b936e841318a4104425d845a097219cc23106710cee118833a84c308b41304265845a099212fc22d04bd0b1611782c4859308bc164443f885610fa220c42b088110f6215843c888710ac221424184560902123c22b048d13fe31284fe8ad715442b545678aa2159a2b6c5510ad908163148204841718a410547d78c4e1f5a281c6250a0513f631284fc8a03189428042458456091211fc22b047d225e450889691c723f4471481991fa2062419c8fd10651ffe49b87fe910b24dc44248e9928223a2479c941125922964a088a4903b250440e484592822112478c941122d22f649488bc90c724a4431481592522052457c93d115d21de49e887691bf251c46f48b9928e22e2470c95111c1059e4a88166911b2544446489f913e249a477c89f122522b644f88ac88b723cc22d480f91e6203a400c8f31001221e4928886903f249440f4651927e19423f5c93f0fd523b649f8920901b24fc406465192021942475c9050ca123a648186508bcf23c42f348e791da179a472c8eb0bcd238e47785e691c3239c2f348df91d2179a2c4c8e10b1123764728588915f237c2c4481991c616223fcc8dd0b11116e457845a82cf20640b3400f8ff2003aa4ac6a104c708b413142078c52081aa49c5b70c6f188c31b45758b82187c2ba4ff98c5e3fe2a04c62b281152462e89468868308e41a053ad80824eb2204c23508114e4e1179392a6db08dc9b6539b846a4e6a98fc237263d4d1e11c9346a6770e0499d537587024dd2988c23726211ce611b873884af08cc12b425584660952226c42f0899114e217845282df15740b742538466094a127c233049d09b611a826c84df08d413742cd846e0b32321c62b0c85190631586408c7f18ac31f463d8c5618f2135c23504d509a611a826884cf08d4133457d8aae15f22bbc5570aed15ee2ab857a889f10bc2274451885e1142289c62d0a251916315864488cb10c423242cf846e0b3a169c23705a50b4611b82d08a2b18b428a45118c5a144228bc62d0a2d1f7e31787de9fb7060c7ed434784720d1a1a4c23906910d1611c8344868708e41a152db84724b6aa47c1b125d9084e3188212a8ff171ca3f534f846a4d3a99ec2372679) (ReplayFast.packedGroup 6 0xadab33c7e51c115996351806326fa0982b31c14b055d59860608738acbf077c30681f8acbb1e6c1e74afd837e2bf2b2dc8f52ac316acab04c5b8732316ab2cc6c32caf23bc42c56558d664e6ab29c03b047d3d963168631018201bc08a4eeb9dd63d9479c828b1dc559462e887aa9e8b0d8c1b392129dd73bac7a2828f1dbd3bae14382951dd5593e2e685d1014d593601a92d8ac9701d40378512ac931bd49b65647a67e1c32b22c6ef0d66143439a5643891a4d92b20c6470c961c32b1fc0852c7b22b4401563b8f6618640ef92e1107220b4447894503fa0f5c17487ceac73172c1119408947728f451d802cac6f172c11281d6ac6b16943ef86b3075609bab19c045026e53aab17d62f1b6e14846eb563186ce0d448f3562f8a3a149c6de562d89221a2c0258452ac5715ac9829434a73316b49cc54b78d0e52da3cfc7750d7a1e7ab14c5c5012a06340ea5627a0fe47ac17d928c866f1cf419b562580961a2c2488450ac471a4c38b5621809e03aa891ca1d13020eec5278a1d1302448c4ce561f802e00940715341a6820392928d25124d2483416b928aa4a3494416c82eb23c149468f782df24a1587637d956aa8bf30bca2f8cc6a3bf477c90582e12131477e17282df20b141ce933907305ee477ab0dc39502da0d22afed61b2bfa41bc1719056abfb0ba4afe561ba13a483c170926aac33586417282f723c5586683b82df20b9585e1108cbcac2b04ec0aa8512ac27004c0118194ac23004400e8194ac1f09e413f91eaac1b009c00c80eaac171a4c12956098ce61c22b03ca13144a53ec4d755038b56540a64fc79b211d2dd664f8b74833b16ac0ce560587e624fab01c0d10269580629a863cabff40e416f9034abfb0bec8ee5585ab0a20e2afdc11b0252545c10255f9904e20b40fb55f7a60207f2a80c82d2a0150e615d9438812f1bec167408f812e023c01655f58762096c8ae54398632475a5cecb9517420cc45ce5249854e093a8ecc60d2aee54aa896c1a70b6e50e2894c0230335440696f95d301c541ee83d912923f60dac880512986d20d9c896507ba54644a41b991f4a0a7476482982d720f5476617082db23cd41ae835924905da4762af9c74d127557c6349939caa37185c06a81fe84031acca8d41f783ee176410055ef8a02175431b55ed80a253aaaf5c0bd01c957a648886c2abcf1cb46ab55e580a6015c2bb55e38caa1cd2af0c5212821577e20181fc8bbb20f4464883b0c5203cc22c88af0bba13faa79d4f31071577641c80d10c2e53caaedc68f0ecd57669f99474abaf1d9c34a8576abab219c193485f8b82217aae9c04d00a215da27ec72508b212a427e87d6aba3013caca55cf8172043aae6c6c311de2132ae5c5930b461282ae4c8f928214f4623181050a250fd61fa93d0ab8f21bc21f55c583ca0fd43d9887aab8716ac3068839266220b436488f503f215a425c863686eb511c0be83f306620dd2ae0c6c3010a56fe4008910a87305dc3069439286d56f62868548ab7702f402280e4a5c712a42804ff1a5c63fc4a7d41b5834e068c5f041b3836a06caad4c61d2b5156e6068902290f305e42d881df10f121ee198887b25c556de29e8642ab6b373c3f08dccab672b443f08aceab630fcc6b755af8e3e1f7aad6c5c70a8a191249dc5af127615aa891c613034e448aad5c1df28e156a62a18642ab4f16f403e94bcab4b16f403c94bca5c706a4971556f912e237243fc87f08b22062a4fc459293d4d0e0bd93429fe33fc443f54abaade08129ccc60f086e52aa43cc1a927324b82249c45909250dd643c83749b5336a46da87e51b4d36a63f087e71b51567eacf95a72b4a493417b9068ab4f0b5c17682eb20dd569616f82e120fd567eacf91eb20a20b948eb559fab3e413c17891dcab470b5c17782eb24d5568616f82e32519567e16d82d920ad56760b481b8a4ab4a4484382e524a9566e02995998d2e095aaabccd91a860aec64b54efaaae233a355c1a3273251c2249c07d29dd121e24984870b4d1aa635586a90b4d565e303856aab2b1a4c12b55938c6218bc20f5591886e15a2ac7c01305a1563646989490f9d4d0e3089342ab1710dcaa048d781f639ea43cc8d710f12d3e3a6874b169d56260f1861907f607f265eccbd197d4e469c8849aa8770ecca1d556d82ee55b265eccbd1619561641681fc997b32f4ac28b7eab0f068c055883b0f2e20a4a0b5585843e089c5498bd519924c6c0bc86130f9224f2ab2c8331129067641b9560832f067400a8196925314ac0688928997b558c65e5343834e1d3c9a15563aac6331265ecb0d197a105c6654cbd997a5592ac0c7c903f55596ab28cc4997b2dfc65e9580ab071ab4137558182f2184c6628cc91996328420981a7194a078c1fd9475202220bc41687451052234c47b81c30ad218dca2a84710b9a329a9eac5c928254c6e0d181df0b6205e4309931b0ad6233c46c9331106a4f5410254ad8b5a52b24abc0f312ad404e10390130ad555fe3a29454aafb20b40fd557ba5de4b92abcc45929dd55deaaf882aaaeb013c0715573818200b2482c0c1120955c637a83e2aadf5354281534387664d0aab6c3b3038955ae05e82d0a723012c9c855698866180aab3c6970ec9559666487e7198d558e3f18cc8aac3181c31b555fa66253eaaaec6a70d1219baaadc0f10415)))) (q (q (ReplayFast.packedGroup 6 0x3a0e2e185769cff17442ac84310f0639ee0d885a69ceb06b49f14e7387e6078c0fd4e6ba8224c04a1b419d833a081a733c17d03be404a730c5cd2a9d39662e894549caf395c72c920506aa4ada72cc34f069a484272bd1f925420d849534e4b817a0b4a258c1030962144a721d4f70e261bc43ef4e398c3615da71ac0cf01a22f3a2b9c57308a5321eace81690022064a548c6cd2a1d24de2d8893695132a2464380f115212a2607d80f3151138b606086fb05a132de65b862f199618acab14e279d323c5c7a683111d0d388e08f9684996f0724730859f2d8232dc7118f2105d63b72711c2d91dc532de7a08edf05be3c5a2cfce350b3e0bac17c8f488b3f3b7c1798eee8b37014434893ae83930724741859f084a32dc2cd8e7a996f32dc72b82e51d8d32de31686311cf63b0cb3c81111c460cac617829905023b349a78eba8b3f167c0e48cb72cd63a2c7988f7b061a0b9416f82e71e2239d47788f950536582a70ecd2d1a5f348c666c7e51a5132deb4c8d2a991b27fc500866e8b3f072464480ef0c5a1674317858d2cd6167c1888e7f1e3a32343d58f2b0f3632dc3928ccc991b1ab4151887104d630bc76e8069051a38b22cfcf31061a3c442cf887105463bc47258c2e90e31ab414d868d04a60044135459f9eda18b42ce86310b1a3e3c3d5879b196e03ec5eb4549859a0b3c00996b8839310942cf81c90a9217ce48186f505a2006c20782668b3f07249a685490b3e5a542f98c2f1ed2390c146840f1c721fb416745f383924d3475c459f83924d347b28549046e167c69780bd10e2103cb5e459f8c5a18c46178c8d17b232e407d8e1c83931524316862f0c6207242cf80c12c924db408a82cd0caa1bec008840f04a65a34697969f1c86322466787251971167e2a4832d039215242cf8e2712060f9c2f9838e9c4f18b431787372d1a5a7c6978c892d423c3c6644d2fad4a39ac72c82f91ce5167e2cf862d0c5e1cdc73d8ebb1da60c4c7338d2a8b3f08dc34986f525d507260e4859b8c5a18c4b3841c9846e21c41f385490b3a16342cd87ab2d6a0e3405e81c92d86389c768459b8a9217a405e82d10cce199432a823710e20f9c2cd859f0b1a51343b295d304a65b141c6814d00ee06222a4c62d0b3a18c42c6854904960a6c154832b0f5604449b3862d0c5e1cdc6978e67ad263b1a697cd2f1da5152619596c50c6218b419581110c5e1cdc2a48271069616742c68e67263a0f9cb5982ad1ebd5ace1c7862d0c62044415986891cae4d9cb59531d8a9218b4318832b0222240c98e82ad1cae5aceb528e231cf60464549531d869609c4316862f0e6e18c40888e670b3a16347afc7ab2d8e3b32733cf5f1cce3db4b59931cad8f18bc315879b2657381c765ce0f0fc638422a4c2a105460cacb628549074a0f9cac94549871a0e3c2a485f38d1e4d9a2a4c58d0b3a1eac2cf81db0a92015434a8573032a1d94011866505a115262c6862d0be6166c31585e909de12842a4932b1d955b1611b887107ce0e34b61c04d091d5b0605e81c89da330bc75ccec71da20be475c47018e0219ba47ec22d11f95afe03480a0ad7b09a4b5dc65d05a13bfe11b82d30cce00b2771c2d71dcd38d67bb8f4105de3b9a713ce27029a3bfc77182771c69582e027960aad73195412956b7817a0b32b5ac68d1c53013c1294e279db20534713828d04ea38a2b59ce6705ee3b8ab58c2af185d5abe356826886771cf419d4e61ad5e398473582eb1cb15abeb578edf05e23b9ab57c2ed05ee3d02b56c68d05565aae0248252ad470a94b5156a5ad4a0bec17b8f76ad53212c4008082ad4f197438b56a59dce0bf47774f3989ee2b0243cc3b710f13be60f1942a9db33b6479c8edf04ea3be276cd6a51db20a1c77f56a584f609cc77156a38d5a09b6034826c858b1bac162569ba8e220dca084ef5977e2edc3f28bba9c4f389c1408ed89a5f39ec75d83131a5d3afe3928df49d2b1acc1344d2f8c5e18ac6998d250fca34ba745c3111d07109475f4e7d86225a6a725c2711eda0a3c1468f8f2d22392a70ec2711d1639f4147828d1d2a5a4470e4e7f9cfe0c4c1878e829cff39fc1888ef4ad430c4c74582751cf95a7e7888f6d04ea3bc2b4ec06f04cd5a66317862b2d3234b2b4dc62d0c622a6c5ee80f31a215a663f18d22acff1b9c38652e989ee4ba2783cee71e8209cc7834eeb808e0292723c6ad2cfd38be77596991c8e3ce413a828d1c5d5a6677582711dbe3b8c13d82931db25a447134e4784e209cc14382891dfe5a4471a4e2f84e23bac77c96911c5d38e67238e38ad2f01a41354e43ad2a390c7b4cf691ebd390e138828f04ea0a347218f0ead2b3b9c3e58eee9c8709a413386ad00d2390ab3ac06904cd3a66b3a8e98ad271f2c7684e478f96391ab48c0692d1f1ab41354f698f963da2787cf070f963c3ab46c62d0c5e1cdc769862d0c5e31f4621872518d55a2e08d8328ad13016c042568782325a1602d808298ff1f9c63f568392b21f5a98ecee31d163bfcb29931d2ce55a0639e8750acff09ac010866eacfb017cb36567b8d6609aab3cc62d0c620504088567780be098a74ccf3106063a62ae6c6790d3e573412056758c5a18c4182830906163bd4741806f01720452b39c063062659b2b38c13b022159be9be825eacdb1a8c130566b8c5a18bc39b56698296) (ReplayFast.packedGroup 6 0x5c4428b575f8a4a35f2a19c62d2865112e2258576aebb137c2698510aeb7168403b5759914a242aa7cc0f329f2161c281563583ca58d2a83c4ab0a6654b22ecc7df0e3e5d5410485d90bc618dca838500aa171824a8557578bb218daa7fc4a901e653fabaac83d2662232447a95eeaea70e240e9575187fa546a4acc959040954262c89508ae9f05e42b5546183460f04a30574d802e00a40c9574b82e207e2ba4c3f72e355d1e1719170ae8b00d433f8244ae8705b4ba0c053033515ce02a8572ae7f0bec8c54b99886e2e62b9ec69908a5227e44f8858ae7705c4a92492391e2248ab9cc521033901662e7818d00b15cde13e967cae6b03bc97c573388ae12c2a1fc1a9287d5cc6348868f27ed0e8e0d492e104b60e8ab97c04d03295cb6465884104094a5e1dd9296ae57233c2b352e38a3a03ec97157298352236ab93c6690e295c963818eb905d20bd492552f183464bc41025723a90a0f5ab90c06500595c7e0d181a9165936866c88da11b2d2b265648ab5086e2af2a8ed51d09d15c7626c9526ae37185c06a81fca6674ccc10457198cb200b23b1c763089311242be48e391c62252b8bc70719415c5638380d520915c4e06781fcaddb01bc08555d3886e5bb4a8f4447aba6039202cc447260e574caf28058aa3f146ca8f542f8c2250bab88c5950c055c3e6db86bd18c918fe30e85350c7e1dbab86c4491ed95396a7288f8ae132ce45a2852314dd4ee62bb93b927f554de07984a92a6e07f2a6fc0d129be518aa74c17129d15bb6b769708ae1710dcb8444ff895213fab84c5af0c1e159a403c853100d5c1e2e396f6ae0b147c97f52c5a58a12f484c570380f25c0227fc51f09fd5b9e2cb87dea70b16fc9c25679adce59e46b257018b8e117429c849c991710c464548c1902e2302b7fc81102654fa629493e8adfb16fcae985d4a77b10dc65f53918a7211742e393912779368621b8da0a6674ccc09856fb8e5a1f7ab7cc629095203cc28f94d5040a161446f8838adef14e431e56f5813a5bce34386d8ade312a44685243872a1a3c92156ef8fea215ab76c8c911a9520e25488c311c21614a4156eba5720db490356e98cb219ac3b356e7acf21d3470056e584de11843598516ad4f194cb5356e38cc219ac3c5959a8f8319ac33384330f815b8632c86610db15b7e1578409056d3c5e33084310cce10cc78b56dd81725b62b6dc2a72d715b66032810aadaf015ca8656d5915e2392b69c3c1077634fab68c6550cba1b6ab67c05304a95b3624b86e0ac37586c1c756cb8172042ab64c16d068d5296133826900e6216a2eac5bf270a529471c4451891a4c1c22844c98dea0b4a261c4c30baa1322a4dc48b293550be2d7942e88bf1c1c665409388be024c25056c780ca0282b62d6b32d5a46f2b61d6b323495af632a86650ec95ae634b8e28ad6743e40df8fd0ad4b068caa6553b8f661ec46d748778c5254ea1bbc87706ed5a8634b8254abd3118c28b47ad8c5a11743d6442d885a57a2a7ad4f5056d5a7e5a78b22a9eb53d4051569981e20c6c09856958e0e034c262569394322874016568d88ba12c2b42c069014959e63a4874b1ab152769fd85c1293959c6119838cac6b03c4104562185760f5ab00d60107760f0469e5601963e0ed459555cd8022004c08553bd8b8e14e49de55af8ee256baa6ac4a901e60814a6a84fe8bc3175c2f055cb8e0e36b2ad0c0bd005943368f894bd24a5430e87090c305be4332acec2d30caa095aacdc4310ab2169a843d0870aca409a0b7c1ab02dd54962c89524ab2308e411a83aea027165c2ad8347075d26560d8901303b5264e94392910aca4482468c5510c1e237a23ec993132a00b2045c8d108f902260448001011554ee0f2953aaadb06c4a885563872a0e343a08348aab726dc4dc802caaa71c1c5ea463f8b1e18fa2c9c53d0c7e163c2c985130bfe084aa95c60f2b21391e11a8e46aa1f0a2cae6479f87721e7a43dc1e510f5518e30b9462aa07069cab6537f8b5a4dfaa3bc5ad28ed0cde1a98336a9c7181ca814f4586d63d12a5ec2d72b4151ce0d4955aa83716f4a5e445b8c1a54aa0b3c55502cd10b6216845a8ae71a542b953af8d4e11529b3c61d2c014c760399634a60302f4b10524980924922975c5c928a94af62d894e2848708ac1214901807a240271cc5bf1c714a861c5959aa52f1864a0d5295836258da938c22526511eb62ab87ac9c7b12a471e5243872a0e343a08764a40b08540d681db03d6508a8fcd2b5211e12f495751dfa4e24a5c16c92caa0e706fc8d04a498b6e16c452450138b220eba7caca611f1f28fc38389d49ef710bc21994729edb16fc30d93f69e4310cc33384310cc214f47904f69885e10cc30e854309cd3d9621784310cc219642e385450936127404e86da9ebf18743204f4d8efe59427a4d2bd252a09ec9214f31885e19ac32c85c50aee4fdc0c787668f831f043014f2b8f6a1ec45164f218e66144278ed07b22660d3c8844f178e66145a788c2a704a53c3e5328ef18e4a27ea777c42f0862173c2504ee3ab964c2276fd1df20e53b76aa988ce9da708ecafe82f92c313b461f586029d9b14a49cc4ec79d864984177924a9d870b5c17192829ccf184c7334e7b8f1239ea75dd28721b60c0c9324eb9a0fa425416e906c9d330aa4a264e8b85525ad2743c1e3126d)) (q (ReplayFast.packedGroup 6 0x1d2c3a68c1a97cb1d245f24e7b8c5e39ea035c1af00d559e6b3c9142b08f0ba48eb58458ca64f1ab3cd16b05c240eaab6d6791c1e358c3a78dfea7bb177435d93dca97b20d446e53c38b96088cab646db8dba1b6c3c193c2a3bb4774ad194bd249947768f5920f05ba4772c21c5b10346077c0be978b0d560d947335841819e5f82a54c1ad03b648140a094a8b07f46a43e4919cb07b00541a4583b85023f2abb0c28d0502473ab75d23904ea482a490d76112425baac1cc36f23e960de1ac8354a5374a6c1a9836923ed4a6e8fe835d253560d61548250b0670aa436e49478a5210dc4a354ab88b2148c07994aab06359443448e58a8a7184ca29582f8a1e0442c16c21930053fa63068fe8a6d70f2c9b597eeb057221c4875829806619d423b85650882609ebac86c4b04b0c2439558238e0e32fac10c4032e35607e06a981d8806606e383909ca7ab02aca429620917f22fc3e752958ba206c43c1862b27aa089494a8c8b30065944a4793b50bd6121c34486a9075e0a9436e562183c60fdcb1058198f660fe4b1043d58f660fec0f183d4a96b52d4337581780ea09aac0ac619286d51f62e4947c812306bc0489308b027069c1dd81c4b02316642c581d8a9cb16cc22c852129ca18dac07c61b260e1752c06c6870f49602e356939a8e0315642ad85f70bf21c02c04d80921e646d41b5919cb0136024878836521f560261b1837123514e8634093a0b00f1a2c2295805896e11c421f58038b9619129d0c56519064e843ab58018aca320c9d087528a6313dc29857ff82aa03a2bfec7c70ea15fee811875520795fe607180bb04255fde00d801301495fd68c1827322bd5fce3f287e715a9586600d8013014157f6afe961905fa0b9c82757f182ca0602bf7c73d06715fb60098252afd719e412257e987325ef2bf3c2750489087610e95aca83316eca0c57e5919e24d2bf1c1712b2d5f86ab281feafbf0194ae757dd835a076c9029533828607a41094c8b844a50a22c9c8c32662077ca7f44af8a7a164a02cc09b0b9e187c222885f0a82016424e81871916037c257489b83ae54cc0e9475582ca159439e818111361d52bb1c1812ec6110a0bfc16502fd01860308086afb7009c00c80e6afb317342e4854cafaf0074011810eafab31e463a416b82d607cabe9cf6514ad24ee3ba893a98f331e43f38c7aafa318ccbe7d7c11b095f361198235055d5f2e39a87deaf932e6c2008d3caf8f1f9c5de57c581820b4abe1cd872f831f9c6c04c7f98f231d43f28c7ea8970884a2557bf856e0ac4034826eaf7b4e3443696770c9a0ce2bddc67708ee0224b1e843eaf731f9c3f08e0aae3308ccb8c8254af6f0124bdac68d04a95ece3929166af63030416657afaa2a02649d582aeaf5b15742ab819a989f313c35e8d46af0f1d041a1415f835a07ac109815f03d2508ab67c1e503520812a80c61501a25404ac4562787165b3aac3c05b0062046404252b98ce61a8423c86c2a553511c0be92a391b220d40fb52138026043a8fdd6272f0d12062dd8587037a12022bcc5c50af13b762d886132b0e3b74ba7435586aa47ec954836125450d561aa9213069e4ae21aac34d06aa481abccc5252f315eae28c819caf430cc41d89226939327244fd8a290762096c1989226abaf171430f95d727f90c5612d831488c7144428a846302151d9e3b68e830ecd56761bc83e12f420d1c011959caf53018c1838260a40347a4900827f23995e9e881835f240d589ebd3962705d60bb484e5627af4e421417b9626af4f0be417d82ef20fd5e1ebd3978720a20bf4b13578785e65e1abd3d1f120ba0bc4907514ba2aa439c2b2914aaf4b1bf4167578b82ee24f29acc53326b152262ab978a8f5b52243d6978b8ab61db2a1fc52b2a2e51ca2d1c775077250fa2c9c1070b2608742f685f10a26168c109420b8a4a5e2c2bf88f504155e8e3dd87deaf43005400983e105a619941a3579f806219cc25e979d88ee10fabb0d12f22660dbc881560583c65812080c10103d2481237fc6ff05a1559eab38390aeaf03a4a0a575582f224f2368c6d10d965012105c20b0412160cbab54f991864cc4a7c457f907a5d54464857f0a05007e00f802502154c0e3ae85c32605164e10e85928f3f16e43cf55978b56565aa95c5ab2ec124d62d6952a81db0e941f380ed126a0b4a4a8c03d12a158ae309962aa203155c880563b880658ea2eec5230bb913f628d84fcaf371dec27e543b834e50eaaa2c5ad2a89251e2d68946a7bf16c49ef55478b5a551abccc52d1b795e5e3d987ceaf2b1494ab0579387025e463a0876ca7e3163c9f8565b8a4a5e2cb2d572d81e65cb4280578f81e614942ec85830afe535c2f194aaaf1b245c6a3578b8a4a5282bbbd77716b90afe296807d057d5e2642f8dd0af0f0bd482b57858d1a5e0e0298256af031b2c3d5577f8d1e1db2224d5990892095abbec55d0ab60d12bbdcd7d01f633a2bbccd670fc63592bbbc7e316ad5dd65ab87e316b15dce6fb87e31be957a625595e8aee3170c9fe576f8042009c218810b0a255286461933101e6082c1048587294123ae0d1820a81ef03dc39188eaaedb1abc3c5568d8a765a32bb5c04f2bd555a62ac9568aed3217c59e5567aace0e32bb3d2d524de0b749485671847259c2bb2c4ab0a295d8e40f88a8aec3181c2b357118956) (q (ReplayFast.packedGroup 6 0x68c7b69385086a05c4a669435107220c46158205117a35f407784c1094e4bda412d4071736003c5f881df00b22cac0d18745155254046bf88251aee185c06895c91eda4e1421a8171299a50d441c88b3104e20c46158205038622f46be80ef0b7613049f48d73094e4bd2ae4cb9b280e003c5f894c383be0164595969b1b012096554800f17e2501ca808d7f00b22cac0d18745173615d46b985bb104a070c0b893852986360445a95c8904b2aa40078bf11736077c02c8b2b0346209499897c3840a03c467455019736077c02c8b2b0346184c0bc85b1038620944138829266220b436488f92a9a4dfca1a8569282235f40648d77086a3604255861d0a6a13a2a03cb9b001e2fc40ef80591656068c3a28aa9280e54046bf81790b62070c4128827266220b4102811d26fd540655487450a32617ca4b8d80a80f2e6c0ef80591656068c03e8127024235cc1028839105a4dfc6bf985f0aea36046bb97c327094dfe309817903f1204e36b985a801f204c0078d7f1552361c28c87450e92361462b8d810a5a1f8c6b98d890b9a515262bc5c9043e1912409caa92a02003c6bf97cf1b02315c077821f102635cc6c38b9b00b22cac0bc87450e92361498b87a50c3a1aec9bf8d769027087c5cd8059165605e4a3f8d771b0e03440968813105a51d4c2e4c57801e35fc3a28aa900b22cac03e807b1ae6315c6c38749280e3612be7c00f1afe5f3cc37cd6d1b0e61ae209986a801f54040778745155261cc6c08ce9001e617e296852b30dd003e02c8b2b0b6e2e6ca0888f911fe22d44148817001e35dc068813106363282007c55f0e8a2e6c02c8b2b1436285c2598575298635cc0b8807d025a07040e180cd0196161c0d081a50902003c23f8675115a110aa61c74500b22cac2ba861f2ee235cc6c2807d29855406a80985f30e7087c99453e980b22cac22b845d1ae616ec9f44c2b906222f441788b500b22cac5cd97051aee15d46b985bb00fa148c61557058c2e0344b82585faa0235fc10f985f262e36143a48d86b0bf087c3a285f10426361c3a494431b0954065548d812a025f246bf985d2f9f2e6c02c8b2b02f218342db86372f9e23daa80cd8115525f245cd8059165618342db863711f220a445a88f7105a1d142088d6d30e654046bb85751ae601f4a618d852ee205c4c2f54c3a98605c40e081c30f321202a80cb9b00b22cac2db95011b0d61ce02c8b2b0b6e2e6c30f8d872a0235dac37cd770aea35cac34c18927f55f469989542af935f442968d72ae97174408057178446600aa9ec7e11b11016602c8d891b0e54f43f08d84aa7b54f455480591b125e3c6c08d870f622e6c30c82250b965f2431393d31afe322c32285510c3a35dc06897171ae614e46be84a90bce20d4ba5985183a6549424b9650ae2f54f45548b9b2f1e3604645861d1aee034411285cb0c8a14649e98d7f1b0e5cec3a2971727315cee3d2945b0d7661424a3c4370b5a034430c85672732251c46c87cb0d7620d4b28973b03fd562e2dc87492b1554f6bc78d812c7235dc5cd8ca101aa5e3c6c096391aee01646c48d870f622e6c30c82250b965f2431392710c8a56b46bf85190a7a35cc2a8953d1af96186ac48d8680ff0c7c03f57d18a565d7c97c8d76af9f61845cd57c99736077c0f1985d17e15f0e0b89434af1f0164c348d8880b3106402c5533835a08540f59533284554de0ef80d10a3e54dabbdc593105550a69798d7680b301646c08225285218746bb92711afe1544c0185191736361c30c8bf103be18a42098d6d0f665dec55495ad0a7a32846b98d7d01aa54f621b84a92a7a4bfabbdcb9b01a233a4aefd6351f7a562202ccbf130de361c31980591cb25f3a2ecc0cf2bbd016631997cf0e8a0164be497c31736077c50c8a1d082660c43ad87611ada544c3968d7f07f61c7c6be977b20225e3c2ec817115521484a258d72af9316d42d58d851afe1d8472c57c38bde17e43d785fd0f761ee46c38d6d2f925f0c3f385ab1b0a1d846bf57c99b0e3964be857c397360fec0ef862f143228743a287e72f863614aa185d11e9a4f9c0cf86a880b32e6c0ef862f14322874be480590fbe17bc3d785fd0f6e1ee46c387e71b0a3d3472c8a910da21d146b985b32f8660c436e9543033e17e42e886a8af872e6c3068839266220b44a288f503fa1f3c31b80c90e0612ec28c84ed1aed01663198059127f5f0c6c24059af9234f45cd81df143228747a68e5930621a9c3a2940500b235fc2d5893e80b31c7c5cd81df143228743ac872d1afa5decbc78209155215fc2908058af935f246c340598a3a35cc02c8d76b0e30bd4802586f8efe619ec338d84a90b5214c0c56fb8b9a1dfca2a87ab0ebe1d6c36896fab0db17343d5586b8fc63622c34c7e31b0d619e3f38d86b0cb35b42098d88b0c71c943da87d6b0c320b4c2fd4751b0d61762088d6cb0b71734251585989b257b2b13c6972c4d5e7633b979cb0af49a491d830d21bd4d4e9a98260b0ab077c07992f0b0a71a1c38955618c3e1114273536b86a64daa293c5272ac15e463c185d129221e9c3449790a613027c9844315863a0c520c2c1ab030a4f8ac28d5252a1205c403c937eb09f04640e14be598322f92c26c2ad03a5612e5f38bfb06622fc26efc74f1bbd612660c8be897cb2f945f54c19b092309c3a78c18b093) (ReplayFast.packedGroup 6 0xf126c4c4b301d10cee0b2833a9b0f1c0c6c082ef05c610848b542c781720b1a6bbc0870112016c08b953121652e6e8a382e322dd02ce9c492a10d2e5664aaa8271005e015c0248d87127e35dcc1a829b1b1245e487c91b7173646f4b619165045e02cc21586a100be021c3fe938d0fd659dc0b2839726ea465a6c4c2e921d645cc8bb916f22ae11dcbcf81bf00be22b440180869b0f09c4811886f2092410c7cd9835053619f48239037207e11dc350805f037e021c40188ef0d852fc65f8904120720b9c8244d85a282454417391489b03360417c97469b0345e416f91b09aff1a849a94d7da1d645b48b78565007a1fcc4804d779fa20ba47e14d7380923c426b6cab901aa29da69ecd3d22820bdc8b84d3d85ca0b848a44b2ba5424eac1c286710d262caa56dd6570d8929a656d80d301aa29a256dca6d019e2b6a595d8350062014c595824f04e20a6c61582e9237a46dc5cd91650d42017c362890b12222294400843f01a60212615d17922ee45cc8ab979f08ee1a84c134a7994f2033c0698baa973746f423b91b69657014c5958b9b17e21a4c12982a9185634f43cc917d05ca46d269ed17705ca46ba615d16f05ca46725cdd3ab0d1a1a4c6154b2b85d22e6c8be93ab0d1a2caa674c79922dd30ae8e2951923792fc65cd917905ca46c25cdc2fd05d245c23cac79523521e6c8e047958f2e1e548d14b2ba2de2aee3cc917694f32aec06a8a7895532aa481c82d720692aa617682db2281287638c8a1894375d643634a19927e03a44374a17870e566249fc93f05ea0ba48b5493fa2f20b6c8c5486fa076412416e9038904f026497647ada68a15ea39fc5cd0f06553a31dc685088221bc1214481890224d22e0c07d0a4604b20d9c1b30b4d140e3c185d129221c743d3448388b2148c281447f8bf2544a222c4a92d2907e679b8f3507323bda0b4c1790ad1032e2e19454801f361c0b48d7f173601645958179001e36043f1986b1b1235b40659474801f003c6c281f91b0e05a46bf8b9b00b22caca1688d9106a05e422241f9aa7a361a007c1f90c3a35dc2f78b9b00b22cac0b48d7f02f2003c23f84831b1256b4a518d730a7a24d46be88cf1186547c3928ce889072e6c02c8b2b02f2003ca8995ad29461c7c6b9853d126a35f4240c8cf1186547a23fc227001d07e65cd8059165605a46bf81791b0e07e46c2942d0fc223646c48835088b104ca3a8d6c83f3003c0d2c5c9044e19020b4c00f02d20626113932882d3361c0b48d812f821f8c6c28fb71b1105a66c38d3d00b22cac5cd8d810c321f8c6c484131ada50dc065c82b2662016459580ab08322fc2007ca19143a2aa40658519001e525c6c097c90a5a14acbaf985f1ae635dc255845d2a0e11142e0885f0c3e55849ac849d09d21a3c37786a7260e019405c866f2d26062439f81690f59003e0078b9b00b22cac6bf861302f216c42b588d9106a06946c08d870fc651d4c3241a59b0e2e6c55480591656003c98d8bf1034a36143f084191b11071e309974e834b032c28c800f155201645958b9b18ae525c5f8931b1afd032e0658b9b00b22cac55481a51ada078c0e3861d08fe12046be92f303f235cc03e8483043e18ec5f881a32a9a1774a7398550ee21aec3c987ab1b09120e5cd81e3001e016459593291afe24dc1fb8ca08903187429a81f9801e2aa402c8b2b1736525c3218d7f043e4c6c5f841c7973606946b681e30196003c02c8b2b155235dc0e38d7f03f220ac998987328e22fc20fccb9b01a261820e3c1790b6258aa0d2cb9b00b22cac554841117e2077c0d28d7701a251c4674883d102a5a6465041a581962e6c55480591656003c2088bf1263635fc0d1847f03f2069441d88b51052070c0e3817102ee4e1471c885f1a7a10d46b9876109061e6c6c241f995520164595807d03f111fe02c8b2b0b7607e69798d72834b2e6c55480591656077c0d197c28343034430d85bf28c620bc41481c302e2603cb7e8fa2819b186c2df96f681972e6c02c8b2b1b0218340658d3d1cd661ba065c00f00b22cac5cd8d810c1a16dca0888f70d925d3c6bf88271aee187c47f881715524fa40668575019635cc0b881f500fa4fec2be8135025a163c21a80ef29ca35f4255851309ae136485582f319410336007805916562e6c6c0860d0b6e504447b86c92e9e24fc6bf40cb9856003c02c8b2b1736360430685b7282223dc364974f1afe209c6bb88f9105222d44168aa91436285c2ba8d7300fa070c0e0858703420694240847f0cee032c0fc81e330b9032e06680cb0fd6228c22153e99856003c02c8b2b1736360430685b7282223dc364974f1afe209c6bb882d30ba2e6c30681e303f605c4c3392f78ec25dc2615c05916562e6c6c0941111ea4cc4ad58bf0927f1d8449f48279b02209c6158bf0a5eb006c0724c2b9b0e01645958b9b282223dc554882d17360344ac4985c904f530c5cd4825a82223d499895aa801f2e6c02c8b2b15521d140078bf10346077ca03882500fa35cc4138d810c1a504447a88f7266220b445c954d040a35f4077811925f24dfc0fc81fd1aee35fc0b885c10af610d46c387cd0985209e55480591656209403e8d7300f2501c0078bf10e8a50a45cd81df00b22cac06888271afe05e42d8892d26fe10d441597010b2635f2413cb9b01a2185c0ef80591656))))) (q (q (q (ReplayFast.packedGroup 6 0xa9c154829b233a3f2c8d7915f006e11dc02f86a111e60c3485c80b90276039c259979d114622ac456938d1222200cb3b86c50776021a479c6a108ee19f4b2c88fc8eaf1c0c6c38d8517e2013c00282e705ba460c12796b52d7246bc3ab90f3233a46d41a5879911e62aee020867d16566004455864d12221afa49fc28318e11d5e17382dd23065ae48da804f04a6194cb5a91af049e0d2c1bf919d23221d5c479c46708ee3f447e547578e7a1e64173826d1f961d5c36382832d2e457a3abc73d0f3219f42bcc90b11e65ff2136c7990cfa00dc14c8a1b087e1c1c3a893b30d8d00168b7875722e619f42bc84671b0e4504381893f157645f40028af5049e4e7402980490d1a43ac7e18ee322ee0dac14c81bf15e500163818d87228215e4233875722e619f449f8abb22fa2fc48b8804f2d6a0d943e68253049e45dc3298799167643ac1bf916d0e7a1d444958933271a21b445584a522ae30ac21f8005006e5fbc7e1839704d930ae381875722e62fc48b882f322d612cc25b97ff22e92ceeb5a9177008233a255dc0b30d2e2bd4129804f17e124fe3ab91730af2119c6c391410e0609c449f917105e645ac153829b1f86455c01b805f157602cc950838106964fa255dcd87228224fc8b882f322d60aa48bb829b22ae1a843ab9173054e3f0c2bc827122fa4f241b292ed0f9a1e646b4493f84e21d5c8b9867d0af2119c6c391410e062bd449f80b3306a492414d917d22ee3f0c8ab87990d4230ac36298292072242c875804f237924fe6c391410eae45cc33e857908ce2bd41388703127e21bc0278a1722fa555434691770f321b1c48588a5165643ac55d8fc3013a027c50c8575032d2cae0208c8295eb2bd41c2804121d51d5e2bc84671b0e450434c8057268a095c138834b22de1d5c7e196ad1ae60a748bb916b22ae19cc35082f30d8645c44848a1706f24e34436917d22da1cf42524757a2de361c8a080570d32095c1a5934504e215e4233875722fa4a8450b838121d645c48b68033037e0bcc0b2916b0536455c02f93068eaf361c8a080570d324d14138857908ce1c0c3ab915705360a7c49f916b22ee21bc179879922e21b1c9d5891121d6200401981bf1aed1d5e33d8d872282015c34c825706964d14138857908ce017c3ab90eb006606fc04387fd100623bc411916d06f245c4179916b055245dc3cc8c8e90470594bf447578cf6361c8a0934504e2015c34c82570af2119c9d5837f22e245b4179839922d60aa48bb87990d422b6ca4a45799b0e45043818d7d1f86208c631827105520a6c8bb915722de19cc3508b2b22e61a6402b845304ae157c1a590b322fa1e642bc93ab06fe45c48b687cd07321d5cb3b938d125515e602b869904ae42cc8be879908a64d9430f857921d65dc40df8b3b08f245d426c8bf106f245b40b29196a1670d2c02b869908a6157c2b9838121d645b401981bf02ca5fc4bf4881a9657208c6c3914118c60aa48bb829b22ae1a846be8fc300be19cc8b782710e0600dc23b8b2b22e242cc1a592ed22fa4a841c093e9a1d645b40df8165260f021cbf487fca5db0d2c23b86730f321f34c1486c521d6242c1bf88f32d0245b2859c7031b0e45046be882318c609c415491770ce60a6c8ab86a1165645c47e1847722de02cc8be83650f321e946a44b2b9f8611dc01b843522de2bd4059917d21661e640298b2b0d8a40e448591bd914a2aea57ac385070e43ac8be8af51905318e4118d7d1f86361c8a08703268a45cc33e803718c645dc34698352d6a094c5f8903900a60e1c25e90eb22fa2bd49d64c639afa3f0c6c39141268a45cc23b91bd00a64a84127917d070a45c48b787cd0532318a8decd7d1f86361c8a0934522e611dc01b867d0e0643ac6748bf120725e7c57a938922fa42ce8758fc322de074c0df836b16312bd61c3917d0aca2bd2674d34522e619f402796b9049e45f41a58565190622a44988af522e21f34674875695eb0de48b687f322dd208e6be8fc31b0e4504381893f22d621bc179804f22e2208cb5a9345049e45dc8b9838508ee0a5c875916f03a606fc57a48239b0e4504381893f10de013c8b582f322e2285c8be867b1afa3f0c138882327560e14346869922ee45cc23b8abb1156244467486c6957700dc23b84412f3a157c259819b0046193a411c2711b0e4504381893f10de013c8b582f322e2285c8be867b1afa3f0c8758033216645cc9b2973d09c2157c224834b06f245b48b781650e7a06fc0c0881b10465fa40ee91570ea60a7c55d50b3806609c46c391410e0624fc437804f22d60bcc8b88a1722fa19ec2b290b3115a200c8b781bf0fe635dc8b6847706f245dc3469554a16700cc6c391410e0624fc437804f22d60bcc8b88a1722fa19ec64193ad08ee1c1c8bb868d04ae45bc1a58379037e1d548b64d7d9b0e450438180492d5a45dc3398d7d127e45ac43782f322e2285c8be91bd04e20a748ab916f0d421e643608909271a5ea485991c5826e54c28dec049142e45f449f886f2d5a45dc9a2824f22e60d2c1bc838522da43ac8b7873d008215943cc87f330024eb423784b322ea053c50c4d7d9b0e4504b5691770ce6012438192491ae60a9c34b869922fa45cc7e88bf120720de41c28d7c9fa305347e8519787324daa8b2c01b01c53f46bfb80e29e2312cc21f4e6b8732) (ReplayFast.packedGroup 6 0xb241e8842d087b0e24206442da2aa4fdc39e819b06f645120b3c05325420e140b3903b1f8a461c0a780e901c6137400d80230146066c0e793f682cf0e14950805324923e6c7e6816d01d2038c26e80230336064c059c5c527ed018602e847708ce1d5c00282e905ba361c03090e71f7243c481190ed054e012492496db029a02a4052889b06f243eca928069035e1744877879921d20ebc141839918b1018602e846f08ee119c3ab84350856001417482dd1b0e01040599143206a3efc5cd816d008a059c216914506fa45548a5843d0f32018405480a5113601a42e8893f227d018617490351f7e011416e914304e2140403086a10cfa4d52216c1651f7e011411780e32a6202b4bfb90af04e2140403186a10fea215c99a433390da4e3413885010d420e6412f82bb0669059e6c3800505d202cc81a805d08ee3efc022846f05ba450c0b68b9b0082119c35d867d086a059c216833306a245143a0846b0ed203a42af8fbf0966575c22180a90146228c138850100ca4e343509335215d0cce174903508de11dc16e914302da3efc23386bb0dd60ccc2af876908d70114071801b01465494b28442d8f362e6a199d03508ee3efc022846f228605b4235847308ce10b419980a90ba2226a216c46f08ee19f421a8d5b154638e409a8d5f102a23ec48b860b0c12582445384428667450c81a816d086a0ccc2168e828667450c28086a104e240d40b68fbf1d663adc35d867d158e04d440b83332ca2530436084b31216229422143338ee254943c188dd163a069c69d4167a28640d40b686bb22aa452c25a40b380ba11bc23b867d086a001417482dd0e06059c05983330aca14bc81d8fc5230e46049cf814f0f3209c414e8a1922b212cc35093ad11562444360452f86661aec9248f9b1f9205b425ac79906d610f43d28d5a887b15f4216c61f01d10ea6590882116390cce8c692491fa5059e02e847708ce1d5c00282e905ba0e1c0b3918d1fa60ccc825416780ba11dc233800505d20b740b38fc9230240fc199c2a700923f420b3c5650eae0de41a5804100ba11bc23b84670cfa0014174816706663e6c822903d054e05643f980a9088606ec38397fa86671e642b2804f02da0af47e382a7014a02a444d8069035e4f8c2e2893f22b50af62b280410cfa09b63f98d89088505b60a681551f99059e2b2804100ba11bc23b867d000a0ba416e870320763f148c3917f029e1fcc50c84b3088501763ab800505d20b746c3805d02ce450c81d804f273e285c1a58385231a43b40b6918082e70a14479416d8f322aea0b3c4210ead0186a9890ae80bb1d5c33e800505d2361c138805d005e00dc02080610a021a840b390351f7e439c0a68b9b01d2038ca9884b3004642bc99a885110b22294477843d0d8a157c3cc819b071245520b3c0610a021a84138867d05d20b741538a171f920ccc7e993350f322b6a030c2710cfa0ba416e91431f8a285c14e82bd231a45648c087990d422b6c99a405d8eae001417482dd1b0e017432686a100c2450c81d9159009e0a7450b91811f8a4634136834b06d60d4caaa90ed22fe195c0b692db0752066c0c985c503b5018602e86a10c9a1d5c00282e91b0e12d428080610536457481b804f142e45a4136834b06d60d4caaa90e922b6195c0b692db0336064c2e2952e80c3361c00282dd0dd60ba43ab805d00c21a84280805b016e1934138867d045e40d45cd8167087e601425997ff2299059e21588a3115a1fac4018163010e06ec0df90e7009a064c1a5838904da4552030c69f0d4209c433e80610a02059c81a90af227e454c09d806f2b9e13cc286914d096e60144559349123a244446687090d8e1f9c29741678d420a6c81b817321610186350864d228640ec85a82bd22b208cc02780b900de0ccc50b9181231a09b41a5836b06a65554876917f0cb205b4016405d84e21d5c33e800505d20b746c3842d00ba450c81d82bd009e0ccc50b9181231a1e64c1486c521da242c1c291bc80bb10b40b382710eae19f400282e900ba0a6c2c4903721621b1402780b90276242c07388a51e2101766c3842d02ce1404138867d000a0ba437582dd045e40d4857913f027601bc5cd95cf00ba10fc45589110f361b1202ec4f3206a42bc05c8eb31d6e19f421584b3096e193c8a686c321ce1434484890b122206fc8a988ed0ca22294400808900c21c9c220808702621ddc2b0805d11b62042216c271085a19f400282e91b0e4cd42ed890b12222294400843f09661de4280805b010a045c579829b01d240d2579c0e9206d1de6138800505ba361c8a19159143a0a7408b96891f89176e1388af28b130a6c8ae90370f32013c50b91688a0312d47e0829b1f7d12d615082a7227d10b633e965882cf09c40b388f3000a0ba416e8d8706660af41539035215e01140a69530857b450c81d90b5009247120b3c2710cfa001417486eb05ba08bc6c382bd061a0c3c0b383330d86242c452843f096612dc2168a1d2076053c8c3442d854e40d48578045029a53aa199cfbf1f8a3e6c7d58173809e0b1a0b3c67d0856017c5798909121624449c686510fd6229440096770aa66014bce8441010e02140d383330ef212d42d881730262204440a88c302ce14042ed842d0b112bce33e86c28eaf19f400282dd05ce361c3818d8517e2460c027875704e2)) (q (ReplayFast.packedGroup 6 0x121e3bf848709161d9c20b8c86951f104c5474a9580b232f4a4b851915b61d8410f82270b924bcc9b38af3082622cc54588b1151f32a45e68c911946105c1fa8c9c916301642e4877f0f561aec2dd807d11622d7c5bc81a329cd2a2e2098a95151629ec547841707ea2a32459c41315ca2c445808b05082e0fd458148b180b217243bf87ab0d7622c465c8bd10bb63252458c5bb28ba22c445994a1105a2f645e4981517952bce5c08b13152e2f6c64d8cab197616ec03e81772af12b6e02c92eb19952aeea4b8f6d0d16122c36e4a19a3ea09cc93a499583be116c7de8206927f519c0be889111a624d2499d1cd06b6489a31ac6110c6923f68b1828f227d23ee1c3938891e723cc93f922f04e647fa479c8f323da09ec8e848f384ea0a1c911405980b2331466487e31995229e9f981c291473fb47ef82731fad21be1d9912c90c33a641c74821a31e50748ce43758e9a0ed41ba405980b23322304c609287d1dde30681df2a2e4b823abd3f3282d1c9e01b979c8b030884a8840598b02208420b82030eee3314209860b0efe01643938e3f28aa32f42e68b0d194a32843ab8ca7124e60fc29683b715260cac617472788260164586872701563292393c059198a2c343a2820308261c9c41c86c90b6e32fc0e38b7e8eef105c3bb882188322f523bcc76103251dde3bc820308261ddc393c7610e4d1fd6010802b0372566a3bbc20300b233143058cbd0eed1de6662860b0efe016471f8cbd08321dde214875787e22c3465f8bd52eaa2dfa3aac5c30f551d063bf85cd0da21eaa31bd2310516487a31ac5ad0ad5149ebb08fe088ff0e5c12d83b1066211fc9134059998a01642c0420b840a23d42c1863680b327544e98058833b0cc41d8929c80b33d343bf84170832516c20980590416544c2f785fd0f721b4416a8ca717aa06a465281e50e8a1c9ca7d876110724cc465f86c911ea0674a9585270a3210d42738cae841710645ea877f3062105c02c8413194a3224a2d87450c161c7c3a0872d196a03ec10596cf152620e436487270afe1d8431a8521197e329c2b5817128951d063ad8727992e328465283f517a91b1691090d1061a493223fc62f1d2a11fca5246ab80aa113a2edc61908025e2a2c4c8612725160666387e7198915f6013802b03e655a22bcc1df129514be3ba852e8ac3519c0f183f3112a20cca29452f82fa184caf94501844e56da25ac0f329f25bfa239c5b700f60c7429280f50266204440a88c311f657ba235c6132ea910b65bf8a93195e32d41d4c6172a6d0e860ef86aa867716041d0433380b611dc04295bf0d8d0af61a997ee845f0f741ef84e4839f1bbc16a416d88c604420b3c4d9293501763cd86c6800b361c002805d05ba450c38184211b09017602e800505ba059c0b68421230905b60b3800505d20b746c3869900ae4d149d58257142e09c41a5837902da40ec8c0918d21da45fc33d873d02ca073c8c3822f23120aac14f8fc522b206fc019882300be1ff440d80870302119c2af973c845f059439e867b04e21e641178fc5053a456435083990d820ce49ab890a845f1e6423c81bf0d8e243c44383ce839f015c34c825706964d1413884d929364d94a869643143a4624233855f1f8a045c3cc8753037e0224400893282db015c34c825706f24d141388a1727560ba46b982a9053605b411780b31f3640fc823904b204640f40e79036845f46e48d0919323763f6c87a9161039f0e643cc81bf02ca4daa0b6d34505360aa434c8d7300ae095c1bc834b04e2285c9d586eb02da43dc8e091951f9e468c8b181bf0066059433d882300be0e6448a87fd1036020c9b58087030214a43a4870882db4d1414d86991ae6015c12b8379069609c450b93ab05d219cc0b685010b1245a48ad84790d8e1cf42bc416d8ce609c4350816d1f923ee47e98fc70f320ccc9a8416d8d4211e402f92b9121224449c6886d100223f413182bb02da0e64878833b235105b68c7816321dd059e02e800505ba0b9c3818bf12356460c8ce8699268a35ccaaa827105520a6c7e591af22be1a8402f80b3235a11e495c890912224e344008263073246441bf90f302c706fc01980868167055426c80e880c32204735405d9b0e01840b3803700ba1d5c33e800505d20b740b69189208e468c0278a172382073c9d583850cae4e7c138829b22c608bc8ca8353073202cc0cb94030326157c259816308865ef445140b3a2c6468c8ca839923820d4c03c84351dc6265469a84712372055407480e309ba008c059819a845f0f64b6441cf809e285c8e091a3006e01e421a90f703a606fc1b58565039e46541bc87950751073e2b2867d039d05b60b380370eae19f400282e905ba1c0c34693ab045e21bc81f9023306a06fc1a5838706f2412c81e85652ff605940b6422f8d1a4eac01b867d009e5ad4aaa8a1705520d2c1bc918121da46348bf81bf0aca073e0b2875502db1c1cbb1416780ba1d5c00282e905ba059c0b68fc51f363a2c7e7416dad5a01248c490472346285c924814d23820e141bc90f7057a46520b3cd8700c300143ab82dd0842450a02ec7570cfa10d4215800505d21bac16e8d8700ba119c23b846f00c208bc0b39143206a3efc8a6816d009a03a4071953109ba006c01180ad2fee42bc05182710a020c3403181cf0d420984428937111d2) (q (ReplayFast.packedGroup 6 0x26242e58b8d2fba04043f08c57173a07a40d6821b284a104420a898b17122624b1c85cb2c6e1e545c297dd06824aaa448c89111a615aa2b0c22d0d46241a0f4cbc9043606b40f5942503d22de45e5894108322e6c5c08411082a2e0c2908ce319e6343c5c3856116ea33525c1cbcb16f2104420a8ce119e233fc5c1856119a62dd6ba587e516e92f2e4f2852113d907a628c81ad0436106408382130bfe07a428985150b1e10c423092050cd21cca5e4cd2317371464c164b819a12345c2908d2696f3279c29089ee96eb34142908d1296bf3f6413e91ce93fb27f43f089fe82bf5f74a54815e96770abcac182b6965706b44134b219052178258ec27525012c4e0098256961b063c2bd4af3831e4bda544c8b70989228e2e588a328a92756026940103291e76074904289fb01f42dc81a329ce1e6c099405980b213f43f08cc889fb033466540598f3a016466344878ef613f202cc0590b92121c5bf8c57043e146499486410c3a105438c8cc90f6232bc00789d528de2a2454984af043a32d4653979b19112a2608b80d101d2408c82481970f8e1f2c8258389208127562438059043e172432085f1082a3324007877b0c3a32bc4ea89d30f62181462b851916fe5f740d684111526084c9f181db194a0344077817100f2078c1fd8c8903fe04be4158831111a253c40a83d70fae0c14097479d998e1e745ea48c78e8a55023cec79d1512121c31380590b922c3465781a30c3a4bcc9b3863d194e32d428c85430b76116454985df80fa03cca7388c70d761eac3b885dd115e177caa64a8980b22c04657479d890e189c02c879d16fe077c30b8a93034a089c544861b294656b428c853d19921ec465f8ca7196a154421b85ad2e7612a447087452e552a265bf8617090e189c02c81a5044e186ca5195ad0a7a33243d88cbf28de329c65a8551117312a447097e48f3b2dfc3ce81bb00b222e428c9497197a528a45cc79d0346077c45c88392a8522e606881bb0966016441688b928c650d49bf83f102e205dc54487cb098610d471c946e951301646618c990c361d84a4e47d38c2e077c31384a90a3e5354aa6972d0b0a20e43e988de8f3b1e7454480590a722bca588c1df2ef650d2579ccb5199204c45bf4a8980b2525ca51822519791e766538117096603a45bf80d109660164586822524e21e549de90428bc316eca07442d91b6233cb85413381e6148c22c81a329da5062098c6150952147c2c980d12a6e22dc2f040cd8fa2121c66381331526016420c8bd502623224078842d25e632bc5bf80e901a240fc80e8225197a0334088442d88322f540998a9301e204c465385b9085a2c3403e92f103be2dfa216cca700b204c41128c8b24e2187465f8caf086e10b2099c7d1090e016411395a92b5a4ca46578ca7197e10dc0998b0d0b96322c2f7879d0dc23fe419580990b024c74990479d80b2089cad495ad26521e5464585ef0b9604c43e884872576517c19580990b024c7415a47958d5652e40e9413380b2089cad68ca7265232fcad48caf08322f54098813316fd10b68cf9535089a1a2c3ca413383464f7a098c059083210b418b879d044e089465e94970a322f545bf8b0d19122a4c0d181df00b203c4102883d102a04cc098807d01a2329c9798cae8f3b1f442438cc700b24ca465f842d08321e5c3ce8bd516222bcc32086450c0a18745bf841703be003c1dd83b903522c34617832b0a8e2a2404f820503a653a441c4af380b2172c5794b1195b6016420c8bd50f2e4ca465f83bb161a172cc018b7f26ce14e40ef8ca7195e53bcb85442d885a1f442438cc6885b322420b842d161a22c61dd800e885b016420c8bd5085a105c2e582251916600c00785ef0c3a0ee43ef8c2f0b4a4c242c088b10a8d2c162c887de885b1f44243842d198d2c0630e8c8a885b1c7c2168b01191110b63cb8059085a32d411395a92b5a4ca46578ca72ba632fa580c41917aa2bcc458ccc900b2172c112980316fe4d9c29e8caf082622c257ac0d1202d10b620c8bd5085a2bce5868ae587762b6e20b800e885b01641128c8b085218741f8842c952b14f4b8b4a8fabca5662546c5bb00fa539a545c613287929ee30b80d103be561497048b3841e0442045c5ad086e146c22c808a890f2b6c24388b31995253608b975691670164645861d083232244518b7f08262f546578cc911632a4c65280d12bbd228e11294a31e9a322c2f795131ff21dfcc1892712b5a14f436e873506565454332842907121db2243cadb0e8a01642e484870c8217bc302861d19961dfc2098419082e544c3d586a70d122c345bf8059265232fc02c85b12e9e233c46c88d3266220d44a488a3116256b436e832b08520fc42ea8bd917962f3caa99796916329ec9728a8c914705e498d8bd928ea2f2a2f0c7cb098917560ef8936890f2b6c3a28059044e087c65e94970ec2146454a848717022c4c54b8bdb199e326c65981df0c3210040688925106220d445e894d08be17843e74487997a1d843ac875d00b2525c30d8557043e1724315877f0f56121c45180172e9a1752451c059197a1d84315821f0aae186ca4b875d0eb217243bf87ab090e2b9428c82271516104c4598a8f1162322403e80e9082e1cb421295130f72501454886ad185e4e24054831d11463e841db8b7495cb00ac00c81930ba9) (ReplayFast.packedGroup 6 0x1874302862b1cfe189400c802b004e0084072810d118a261caad896103c60fec3d980d10bce239c41a88bd03fe5c140b8843730a226aa462c8c5134225bc472c0f315e923160f284a90c4a1ecc46888c510720794a7d94ff12c51f069388a4e88fb009c01081ad2a0a084c0a1810e843b172452380190056009c010895d083a1f0447289af08fa315c20c821f036e078c28c8a8d14a6294450983fb161a2b1c10e8a332f3627ca472ca4712ba1f044c084a90966006420e802b032a18ac1e88625004e154430788e5043e089c4c380e512c2078c0bc851f01a250d4817882b0c7223843d7857c91cb1f043078551148e25744c084a90c4a006401580270042528c51e89872ab6078c0bc87b307f6179c472883511a6518c49a89610a8a26aa51eca470f8226044ce8419151a183c2a884a90c4a078c2f3883514c205e40f183fb2a3601623e0c95d083a28f43e0897b170225c251ec9af147a2e0610f94f08f83257420e8b81003200ac0ca83d1170a187498b821f0f812e1600c8027135a26444b480e5043e05e481189d1819e27425c0c5c9044e502451f495d948e2e044ae4b838a36159a5c0c41d040628ec5c18a8d170226125c1c7b31702260251dc5c90c5628ea5c0c4a903ca1894055883911a2293a5bcc1a32df1257610183d1148e25743e0c61d0b9218ac2ac802b004e07cc3e08a3b8efe257e20b87f492bb25740f280190056009c010897b1486068caa6841d132220e451d83fb0c3205e4abe495d8032199c01580270cb200844ae897b14862dd4994819513221c4c51d83fb02f217543e390f892bb187410185c90c560f442ac802b004e4c5c11381f3083a257c4ae896f158e1f041fd957f0ba92dd611389688acf18542a884370b5a21dc45b88cf097e1f1c2b34b2bac7228fa586c1170c4a12cc254861728c60344072882b1ca62382546c7b50f66299a10ac215165528669798a348ef301f451a441d885e00640158e390ef23db220dc41b083a1fd2501c7611405281630d8f309407171458649ffa0f63c741a8835b240d27f615597b693ef36046c241b78f0618c40db959a93eb077caee95428beb17e42fa85a693e316cca3649ef83be183421483f12b0a51c24f6c6e70cfe1c2c99f964c93d71d242ea49e987ee5c4a4f3c23d23d12796af297b493c7068c54649db81aa033c55f49d982a603a24dec053070a093a4c5c6972f2523ce214813f1173083cb6c461182520ca20f4c41903d2087c0cec19d1a450d06029825283d3057c0f48d2282bf34ac1a088f302be1874a3f93171a09057e0af861126523472308d3d31a35057e6958551117210640af88f31a5a1ed431386111536340c6948d0b29462e2c29c81e307f6344425488e11056518a4c4c6250952238454448f3883223cc69649478e8a5cea479c8f31172057c54d89471a521f846954947a62e1724a518b8b0c3a34ac28c81e31a160e7c58b81ad2e76076c3a28079128d23ce9948d1a9173104467b47f983360044909478ba0fa415416b906c88cb22f4260439f83c616ec21b80d102f224b20f5c18f2861057e0f48d2302be086c20a8419095e07ac00781a71a5a34a468886270ef64f4c68d8b8b2b5a56a42a885b102f2340c685949f126907ae0f5834188321f8469641eb883234cc0f48d250c4e057c10d8415095e4ca4ad695a919da345468f8d071a1a069c3bd85510b62183c22c84370ff21b240b48b8c82bf057c58b419d833a34aa0f4cd2b083206763f18d2c830f5164a26415f82be061c666841902be07ac0c3cd23030e057c0d68415083218c42e596e316e9061e0af841908c9057e20c815f1406061c3f189fe830f06b410d942502be27940c3855f13ea12bc45c89ec82bf086c0d693e302e2057ca12818708221064ba58a0513ce262c3c589f7095e58e44f589ee82bf061c2af81ad0436104420a8419131226f459585d127c650940f481db06820254b3a89d913b65f740af94a9020e06741cf8c34833b0674619839f91e65ed4b5087a4833b1544198819d24563d5494e8c39187a2d94623839f073a16b422c956f28cd276e015819a93b306b40ed9675012a337c4f18cd1186e5f74a5483b111e649fc91797b504fe3d224dec411083226f467e8cf90fc233ea4dec415083226f46778ceb0fc233b24decd29083226f466e87e119b526f60c3841906ea2e3c0c383750fc22e324c4c419140627f40148017030e157c0d6821b03364f8a232c9fd140507ae69887e71a65061e2328419030e34840f585d10fca34720f5c465030e27c44f9841119ea105467281e9035a086c2c081d702025f7461f8341033a335a0c3c1e9043606b40f58411082a106431885572c5217142c081d703b652940c7818706820234b8c89891282276c4f089bd13b20674bd083310762056450c4989940a1e2e3f18a0088cb086c232878b265256b467f478b88ca086c0d694251a01119610d81ad03d611944fa89f712823462232c4670c62106420a821b035a172c4c484af03b602345ba86630cda27c4232931927a61e2a4c4c9f327a65b8a45cc8b91a3227cc4f88b74917318940d68411083215444c486131a4658e4b1b817113d62dd450189e113d21ed445c4b75843606b42e581db2a665c5a4f5c6130aa218944f18a0513d63cac45cc1e31171262610d8411082a10645c7898b1712)))) (q (q (ReplayFast.packedGroup 6 0x4b5a2bfc43d083a1874473857f14ba151ca5148e7887a107430e87d1148e199c3308659044e1cc43898ef11f2a470a2bfc43d0afe239611395ac8aff10f420e861d14ba1de45238019004e008408680e50afe267451f88e512d915fe2e4842f003210c401082250c7215fa468c5c9085e006421880210a32528c113822511a215fe24d857f093923464688b750a4628c2468c51f0a36259a20eca5d087a322c20e8a4f133a10f452e81a512da077c21e8a5d1916172431e8519148e2344473859301a220ac9bf81311309239e30981df12f6068c0bc931b2a9a20e4416958114852346523843d130216c40bc8493143111f652e843d0b9218ac3bc807b148e263c0ef847d145e23444bb841d144a16c4309817911ce06942be863d12ca1ebc28c8b790926288c9798a2091cf263c468841d144a184c2a881df0c4a18745168f2b144612a42f388353042273a468c98f03be18ac3128e7f191649c47958a110c3a289451184a911a220e4972447d887a29743bc8a3b191617bc23e420983be0822419c77b2d064b923bcc07b082228a221ec43d14ad1cee06990208aff1b5c050443d94ba01ec51486670cc210f43dd87352a250afe33386590e2a3da2105c60d03be1494079857f29f2082a03dc07b057e29722b3c2272b510afe1d282be85871834a1e42bf80f6291c2178a57057e26744c081e314c20fec3f08a65083226d4a158a4f1c724ca40b8822728ea25b441593310f810afe11285cb24e2322cc01861d057e14644ce8a61149e28fc4da84a90262159c1618a348bd320cca3a42bf8bd2106420a82be8e5f1f845224473949e1d2453043e58e9228da1d2c7e714c10b0ebe9896c857f06b4b71421d8c2e537a0dbce3925423db203dc07b036e260203dc3d1043a06dc1d289c911ce1cec4b5807b0efe18bcacd85c3022e006401080a3148e149433380270cc20b4c20b826f0a96106423982c3141a0f9415f8607124e26aa161c117003200840518667005619641618423084246848ba91870e2a0654b5982dd01990b0e3bc82c288e7170c3a287a305660ad40c1842520e626ea03dc117003200840518a47004e01ec0878661004209ac333802705a61494335802b082e0d2439780f51f5e3ecc7d68fb107320c3c23989c08e5f28044df872f13bd01ee03e807b138925ae0db896b13911cee4e4877f0c5e06dc2e6873a92d700ac0108417083206e24afc1e30c1a504406783f72bed1f060f296a4874b0e94532899d036e257c20b81e3148e08740db8a570f8225f420c89730efe18bc3fa89710b9a06a4b9c89788f8308740db8a4714ae0f443e0817908321dfc31787f52c0e17349988a3311ea57823e0c21d036e1f04523896d003200ac0ca8a5714920f44335834903c625ac877821b130e07ec4159331134e581a4c3c3f72c2d25ae1e8896b130e51d4528498790564cc420c960692d708740db87c1148e0064015819514ae29241e88667004e261c16981e3134e0fec1e9896b143d269e80881fb0e8a20b4a2a88f70b9a50442908a34930f1984010826e92d7442c1cc911492bf1dfc31785c30e7710644af456b93fe41ec1a9835d2f4d0f965098a51135e0fd450443a593f60f943e886610cce1cec1e8802705a6291c392821d004215ac08a841f12d6261c8678423084a438c86983d30602435c1d290c8930f199c1e8802705a603ec4c389a7084649b41fd89b8934f0aec4d3496b8e4a15ac33383d1004e0b4c8bd90bb057603ec4d3456b882a086c39283d10cd600ac3308021069209bc2b591a723320e648b3456b8ad628521f2c21d07ca25aa0dbc1b7043a295c20c843c836f06dc4e4c21d12bb295c21ec95d14c90f963f1896e836f19840db843d043a291c33387352a261ebc4da899d29f64cc447a8839111e0f945068fb712da295cbca8a4e9377295ca718a4e935b01644d1ced32bf9266607a90b6932316743d348d786aa235cc1c929a91af0d541b2929a836f10f42e8821d07a2291c33385590862009c330802111ae264473d8e7f036e0434169873b1346152c4cc8a570a42149455949a3813e1b5c77749999f123a4c73e8f2693235e3c50a48d7843a295c1e885d10cd600ac330802111ae108cbc781b11cfe1e0ca09826b075e0d1c1c08cb691af5e3c335802b0cc200840d88e7f0f064f6c13583af068e0dec1bf8cb6887b174452380270042088421e800f1cfe06dc4da89fb022a235a4b1d5172a8515ae3f18a1e887b0f442b58963087925a61b3918e887b00ac3358397069219840108a4f14ca10f47a68fb70dae09bc4e48a0c92c72574473456b91ce15ac4aec7e314c115ae473821d0f8208842e8895d2a0a076c0e9819f02e215ac4d189bb14ce0fec4ca456b8442074c0b885d12a0a16ac72c87450ad6233c99894fb136925764ae86610cb2258604c809b0db925767a68a6491cf087452b48c5a3ea49d416b92568f831f044cc861914b51f06305860d134110f611086610cb239647a686dd2a2a0cac21e842888fb1dfc33386612f95087610e85c9148e00640138021044a322cc0185f10c3a11f43e089ad13222cac4b480e5021a03cc4e890168f83172410e82253006322c2f8847d0c5639fc523862509521f0446288a3151a26740f188d1107226d4a7d800e918b291c10e85c9044a600c64585f108fa1f042a884a90a32) (q (ReplayFast.packedGroup 6 0x156c40c8f19068a0e5402385571639101611d802f03ce21243fd82f710323c6444e855b0aba0e0c4b98ea1072e07d41a483d1080925ce13a802f1092221c3fd82f70aae3af41e281bb19790e0e2ab855d008e0e0c0cd481987e209642fd85f90aae15742cb8599065e0e641d783ef10323a840238195039a3af24b6c0472f5920661f8855d02e207d4ab18b908ff73c7c2118ebc87971e341e546a58aae4eb42b284b9158e055c79242bd8aae15740238b1c83cf00bc0438f230086212c40088491262210c436938d04ea096470b854f0aae38ac02f867115ea020c0428ea1037616ec0de846d1d7a1fec1f8819707120dec7998f1907320af439e833704c6079c3528819112a0f5c3d993a48ff708ec78f82f7084a5ac21becf250aae035c06e80af016a12f44dc8e81028e2b1a043c84b1002021c72e896d109a23bc13a855706fa25cc715962d091a3ca4a9086a10ff63cca4b9c03b04ea155c2ae805f0ce22bd40418ea1037606524b6c04b00aa38ac750805f15ea19c60928ebd089f109478a437d810e397401d82751e4a0df402580551c563a8402f812715e90df67928e5d109a23bc42588010bee155c2f5837d1e521a8436184672a3a113a1bec5572c5a601c715846700be25b2043c84d11de212c40082750aae01441be8f292c5a601c7158467006a017c043897303762c44750437d8aae014435086c30d82119c3cc95211e6500be017827504b2155c2cb85990ce21a1433f86831e463cb4799859b1cba594c17b8f1f29120df41d789411e3100bebf3802f006a00fc7158ea116563af25c0d62d1c552de61a5834f2efa3c625bac0450ab2157405c97209657155c2ae8b1d839a0652503c5970b3208e411a96712b223c647798399140d2c462ab855d2e5d2c3675381bf1c6d2bd613b803506ce06fcb5497e68a63048425b853095531a8cb39872b913e1caa546c2d92139299e5338a8d20d20b9c83f4a8d85fa0ba49264a67a10a494c172928c94a75c9475c82db24c12946b929282949f293c17682f505b6478a527ca4f20ba0b5c83b4a4f85ba0bbc8274a4985da0bd47764a47a5420e244d14a458d1e522251ec6530caa1cca51dc021004e042a51bc5ad284124860b88934906f20dcb1a48d7924228dc7a2910506d244da1aac8d725360d5251cc01d0046042a46bd83711ad28de4908f4506c20d948844a35861e59f2519c4bd04850fb61f68ed092db049c04248cd854225b2298ca0908e24d2446685309463427c90882fb25a528be84390808f171e2c51791e905b6476a517c2ed05c2492a516caa92cf128963a4970a944715045494a21817204f4286806f021d1fc6339869f0fe253143614a1f80824e8250cc6133085285601b97ba8487010c1214a1380625a1a508c5bd3025111630a84448117183c04544938b76124a31dc0430c7505a62d88168941319f4c024a018efe60c24ddc55d137502de16e80b682bf087c0af49ff8dde4fe24f9c13d30b1277e09b96dc838f16c40e349af886626ba4e8cf1700f51bfe790807a818b031437f49cf8c3e4c0a4e4cf7b00f527169cd865d26d903de39080f693831894a4144498c3e11224dfc62d2e2126ee2cc90129373183ca5649afaede01ea4d5cfbd28c5269eac9826f00e64ea24c7c6ad054a5a5a4c3c7810d5a59424c2c6530cbe1e0436687558eaa1db24b1c60d12c526060f294852c6925f60ef85d892f70114a984979a3f601624bbc045017a053c0714973837e021a4b8c8fb0f59090e34295c7048525b6034967a858b19fc96c40b7860602dc162496b9a56336468d8b172686003a4b4c2ef05ea40d2225c61f0895259e2a38f5f0a95259690182f520a918de31b8965240209ec14191ee8c6f259c31b8287051e48924b3d1cd23960a548e9496584e609e458e49418732003a3a5c74b1bbd239e815903306a640a2468c67f2c99111628f84448ef31de4923830b218d1de6184830721c9175e6268c530fc631522bfc35b12d115de2bb9167060a455a2bbc309060245ea20ec00f04b631ea1f2c5d1042e54121d2c19b005a06bc4a0433b87e60cc40f281a907665e2c1d085d70675080e692847f18ed01ee03d841d074a295a03dc41d0f1a19ac32c82030eca06243358659083a1e34101842f0eca38e40b8807b140a186c2df84130c7a15dc20e8a4707ca14fcad98981146a16e424943e58a3226742bb841d148e56cc5888a3e84072984523841d0aee0f942bf80210406009c3c68f65021a10bc7b687490ef225b407990bd044a448a3bcc40f00f50f962178f6d00f610741f28a510fc2104c52943e5933a01ec523841d0aee103c31285510b5e1de422c83e5143e1dd4398c1a9115e20ec97243e5883a15dc4ce83e50e92089403d8413148e199c33087311e1e471a3bcca3708261f8451c43e5885e3db400c802b032a1de44bc83e5146605e498d90fb044e259a3bcc42f1eda11cc2bf8a61003210bc7b6802b032a1e34b708981034605e4a4c913908ee44ea2bfc42f1eda293a216c5af0aa2189422c842c8927148c249407b80f628a22bbc57700f610744da8419145e1f845164577882226d223ed3f7071615da21ec42f003200ac0c996e90af50f961f28a32883b1de44da841d08fa104c532441d887a297452386670cc21f4420e861d11a215fc31c87310cb2199c3898ef11f2a) (ReplayFast.packedGroup 6 0x2e42175c55b0aba0d1c78c8f1f03020b0603c8f1f00163b6c2cc858b1e3608fc75081d903ea06fc56b423f8aae1574ba041e79e5201e40058edb0b2a162c9c58f23094211dc6244181869a3c6a06dc00b1db6014c7998e2b0b2a165c2c5934504a63c8c78d868d1e521ea425087990532036a06bc6a12f5102c6184973680871a9c021405d8aae02c202ac565097a32b2023cb9302f23562005c00b1e35010e2ad85590d0e5542005c0871e2a002c78f82eb00b100be3778734801b137c38c400b8016109c75e400b9d7a3c541438043005e3bcc2ab800b001a01a415e804502963a8401f804705de03a479684b309be166c7928f230d0a091442588ab087e119c23780a5054a3ca2023c2bd1d4200fc0178ef3050e010c11f884d11de011c02a81e71e510156143805c808f0af4750803f00860a1c11f8849110e00bc7798069008a052c23380a501460a940dd8670801b002c78a8287008608ec2ab8e2b00aa003479482b7008e02c6233847708f23c8cb8e8f24808f00d40218287047e212c400802f1de6543c0238f2f2caa3a0202ac0350aae0bbc796859b00aa3c8c792868508e2091442588ab100210fc02384b31d0204e4074400d9c5600d41438043005e3bcc11a85590aba08fc42588ab100200340238e8100de02e4016804d1d4202c40df82c0816315642ae823500de02e4016804d1d421ab402a8f2d0cfe27cc5108f230e02110434485651e65011e02d811f01090036715803500860a1c11f884b1002011c0178ef30aae119c0068ea107122c440268f330376601c79184711e4a015479680b11e5e28847118e8081631f1c4f6400d9c5600d40218287047e212c400802f1de61ab411a85990b1605c40df81d907063c8c2388f25001a047c7408a211e5e015479687010d1227b43e38f3280ab137c4ec400d88e23c940a98a6a80173c541438047008600bc77985571cba00ec176823f1086212c43688091002035c1e58e2b024a1014233800b1e461a2cc03844d00aa12cc75080d9037e0024041400b805e3bcc356803b008608fc4258801115620244248931103e210c43680470d0a00340df80830012002c06c843703010036238846707e2385c2a78ea106fa0e241bd8f331e321cf4006875312021e34b798f2c801b11b423a8563086e0364004800d0162020cbf781fb037a0e6ca5e4405824a561c04480851d0206fc0058ea107120dec7998f192fde0e5c20443cb9e2a397417681e7854a30ba06bce5d0076010c78a828705da08fc42488871e5259747948f15050e011c11d85570aba16542cb858b0376035c71582b7037e3a841c481951e661ea402a87991e46128406dc47718c1035e0dd8e5d005e3bcc11a85fb0bee15642ab855d00d2035c06d8f23009600b4063813f29b62b1c24681291e49036e33c8e5d0076010c14382ed047e212c45585570c76110c2378f2502ae2b1c0688b7a81af0af475081bb0076010c14382ed047e212c40481790fde3a0409f80d7041e573206bc03b00860a1c176823f109620243f78e81005e3bcc03482350ab2157401694db015a119c06b80db2a1e04a47978f25091a591479184bd1e59011e021802f1de6155c2cb858b008e3a840f38e2b0796101478a82870d063ca43fd8f330f521e646ad817917291fee2028f15148a3cb417780588d07155c1528c4b02f22d9a1e5c1e71c56011c750803f008600bc779855b0aae101478a82870d060a94b1696a318963c8c1cb86850aca091479988490d12221c1e5876a8d07011c2028f15050e3a8401f80431e525fac42488870ce35974794440583ce38ac0238ea1007e010c0178ef3119a3cbc2028f290cf20a3cbf5869f109a23bc9e6444f9e52165c2c58f330f521e64628440585425a421c1c55700a2601c0b3846705833c94095808883cf010c2c580470b3201e40ec8ea1037e2c7a023c5570aba09640cd805503ce29140238f3283cf3c8c0218e5d0bee17ac79684ef05f6324a023c0430aae065c0dd855d0336011c715828d00aa3c8c34282591cba00ec1228849110e1e5c1e7404386960d9c1b4834f1d423ccc78c80431e520a3c12c8e5d0aba0b041c18f2303ce38aa12cc04d2f59079e5228f2d00863ca423b82fb1465010e3449488805f0964017834b06c20d3c5bc89bb1e3e0f6478c402f84ea155c017884b1002010c342867f0d0619e47918f2d1e663ca42cd962d1cba38ac01d805f0ce202140418467037e15cc75040438086021e2128ebc808709d40f38e5d00860e6478c8239010e2dd42ad83970aba0d241ec8f1f04b208ec78a82af05d630ba043cebd04ea00bc740804307323c642ad83970aba0d241ec8f1f108a21a42128f1505d60c1c191404383ce397401780871e46010c4258801108621b49c6827504b208ec2028f1f0ff638ac02f967704ba1a8c797844f1d020c1c4b9444f9c563c8c40c844f12e7108478a444f862e0abc4b9844f284d25ce7158f230b2a162c792849d08e204ac5414819822e04f404284711e491fee2108f150ff6097c12e864d0016018c19c8e811e3208e45ba47fb860e3a044ef844f841e3af2202cebd07e2079c72e802f1092221c421938d04ea0f140dd8b111d42281c0df8e2b16ea3a04031825d060e113a0f3c02f1092221c13a84051e66079c1cb8797078d079e75e81e70ff60fc411d84050aba))) (q (ReplayFast.packedGroup 6 0x13bc17a84bd196109b60058edb00ba012412b41dd8ab6155c2cb858b0d2e0e1c13640db80163b6c2ad85570b2e162c06d81dd1e661a5c136c7ab0ed507760308f2300ba3af415e8ea10aca1d1406d8f290aae165c2c58f1b0f52077206dc05d0066010472e8ebd057a3a840308f23007a3ca433b800b1db6155c2cb858b070e0de47998f1b0f523c642b287990fe64eb40698cc080833ca40308f230cee002c76d805d009200cc50b8f3305d60e141bc80db1e363a8478c81170aca010413642eb80163b6c02e80490066285c79980611e463ca42ab85970b1609647508f1b0f5215940eec36b0f32356a06dc00b1db601740248033142e3ccc79480611e4619dc2ab834b070a0de478d8ea11e321e642b280410e7a2b1cc00814f08de3c92030cf2900163b6c02e80490066021c78a82330aae165c2cc858b26c21a642468f2501b62dd4aaa8253142e3a041bc829d013a3ccc3d4812300c1036e2ab800b1db64d8402e848d1e4a1a6479480490066021c78a85970b32162c72e8129290e094c50b8379053a027479987a900c33c6c78c83af1de61e641cc8aaa80bb3c6c715803300163b6c2cc858b03ba3a840ec81bf00c23ca406d82eb1cba013c1be805d142e2c641b58f3285d70184715800b1db600cc0ee8ea1037e162c2cc81d9010e3c542ab8595024a0bacb6b93610946150453742eb810e3c54715812501b60184794800b1db600cc0ee8ea1037e162c2cc81d90526165479184a1142a11dc25e8b191e5a0dac5228f3281b701847948e2b00163b6c01981dd1d4206fc2c5859903b2021c78a85570b2a165c1c38f330f521e645a685651e462c3cb6b936106fa128c72e84d705ea3cb2030ce2b00163b6c01981dd1d4206fc2c5859903b2021c78a82930aae018472e80db053e2bdc17583871e6615949a28f2285d7002c1288eda83bb155c2ae8053070a066a06dcef300be00c40438f15024a0a4c01981bf01061ff406d81811e320d4441141818ab615741ec834681b7021c78a82930066002c76d834b06f2208c78c406180163b6c3468e2b010e3c541498033009e5ad412b93ab053e0d2c1bc8ea11de63c640df882300c100ce0058edb030200cc1c58f331e361e5c17580db03ba3c7c02c83f707f22f02175cf1f01b6077402c83f900163b6c0c0803307163ccc1758557066a166c791868108560dfc78c873d04620d2c119855b0ab2165c2c5878d0f522a443a8829f00861b944958ef31e5e1a8c32843359e3e021c1c18f1481b7002c76d818100663c6c1c582eb1e3e021c78a960b01b63cb4179834483bb0cd40058edb030200cc1bf8f191e3617e42fd83ef0b2e16640ee829f28ae3bcc1cc8d6e83bb09c40058edb030200cc78d838b1e660dfc78c873d05d6013c1a585570aba3ca433a87990ea2077444593c4866b002c76d818100660e2c19a4339801a126a019cea100163b6c0c0803307023ccc78d833506720e6c79185650aae38021cdc00b1db606041c08f3305d60d2c78f80871e2a156c2ab855d2dae166c2598f2d05e619ec38889191236221444e840707a20d241cb83c5052a0a4c5c08f2886733ccc78d82eb010e3c540058edb0466155c2cb858b037e38ac75e8b7502963a0419c8f2326c258b42468f290f523c943cc812315a50ce67998f1f010e3c5419c83839e5a0dee17980588673021c78a800b1db608cc17581bf1c562dd47408ebd0296155c2b28ac702463c940dd81810696137cb5694c11e52119c3cc8a1e866b3ccc3e48f1e82ff100c02c40339d423c641bd803304e23c6c17581810696021c78a800b1db608cc0df8e2b16ea0a741558e811de63ca41cc80d710aa221c3cd83c680670dec13883351d423c640b28f1b03020d2c0198ef307320f144408883271a21b440e833902fe1934000826280670dec13883351e323a8478d81810696002c76d829d053e38ac794803302fe1fdc444965c86f70dec78f800b1db60e6c175433585d63c7c0058edb07060cd41cdd60b0f963cb21c1c37b066b002c76d8ea11e3e17e42fd83ef1e323c6c17585990b1601641fb833507323bcc14e829f1c560764794837d037e0174597433580163b6c0c082711e360d2c78f833510da22041e3930f0f3606fc79496ad1c550dee7508f1b0302021c78a855b0aae165c2cc858b2ace1eac1bd898f1c5607641498afc86f73c6478d80871e2a165c2cc8ef3075e09ec62d4345810e3c540058edb2d5a30bc14a8f2885d7021c78a8f1f1cba0b06178805883cf04fcb6341818aba156c2fc85fb03020fbc20783448303156c2ae83470302079c78d8e5d1e323c7c0058edb0b2e16641a683af058238ac024829d049d079e78c8f1f00163b6c2cb8599009e0dec78d83af069a0e0c14f97b48303156c2ae83471e323c7c0c0855b0aba0d1c78c82eb1cba3c6c1bd8e2b00163b6c02780871e2a0a4c1cd97b503cd0e6e78f837b00163b6cae88f2d07060a7c77983990f9634fa1c1ce2b010e3c540058edb2ba23cb41798f2900ba32441bec5570b2a162c25084a309b25b5a1bdc0871e2a3c7c0058edb2ba23cb4179804f046627f45ba8f291d02060478d829506f60a7477986a1060e0e64b37437b810e3c54794829500163b6cb50844e85d7156c2ae83471e323c7c0058edb05d638ac024824f053a3bcc78d8399069a3c7c4b68ea103ea) (q (ReplayFast.packedGroup 6 0x170c2218e3f0eba19bc3d586a9041a321a246c697280911b6a3a956507a9113e73f8334889b16fc9dc44438056006421781931d05110641f92e4880f0c14185925f2f8a4362202c30d062248fa1c1d59f00b10df68ee8058867b4354be29258866b1edc3dc85f90c5e06c42e894910e822a44354850283b33fbc142928a81af14d425594cf2919021e2e8941280c3088ca8a405d8f66078c47183d6806700cc02c403b881e4c7a01cc48d297100ce01c8033001629241c183db120500e60438033001616542cb80d700ba00e402c82f1066a3de41bc86b92c920a740ec8e8f30222c341858b168073018402e80d70076021c019800b185e16542cb82f1066a4d147538f730d260de47b8803904a61ae402489c51c6e3a3c092833280c3017406b80870066002c2ca859700c20cf419a869306f2094c45086b8867b00ec617806180ba018402c833585e20b0617a8f7483b33a947b58f5d1d1207d4178830b16e5018602e80d7010e00cc00585950b2e16642c583790d720a740ec806105823d72030c3170aae0184178879b1ee5018665e842880bb035c019800b070e01740309571047708ec7c5406180ba162c06b83870b2e1ea4019800b0076155c030934518e2059434982530026102c26441659d5a3e5c2b28f8280c301741c3855b0066002cace80d70076021c1a584051f163ab47c98f591f2e3d9c0b2873d0cea01844848911271a21b440097ef094a0e5c7868905053a3a5c72281bf142508ee7cb87991ecd01762c580d7070e165c3d4803b010e03242fb85570bd61c0c17a805d2dae4d8427684670a7e12345118cc7198a04947248e410fce1fc202ec2f50e06162c06b83870b2e1ea42ad8033001656741f8803b010e03242fb85eb09de0df402e84bd1f0a3dfc7a98f871ec21b9c34f867304621cf43cc89d729750176617858b0b2e1ea411d8557195a32c419a833d1f323e447c38f5b0dce1a7c33994c70e1a11dc48a8e4d271a0a7412f805c867b1e6419e437d819217ac2fb84ef0b16165c3d48eab06fa3ac475287991961035e01d80870066002c064834b0bee156c2cc85eb0b1610141e284ef088256741c396ad03b2113417a8c2f053e101c7578e1f1d520df4373844301ad101e2cb8599075e113c71d8f531ec2101c784444f8aae12f46568b070aca0cd40df8e4c889b162c2cc81d901920f142ab8ead1c8a3e0c7ac8f971ece00e42b281bf2fe22bdc40d829f10463c32220c0c9080a0f1401d808708820bc4226837d03ea2dfa226c0870076101422082f1019217ac2fb83c509de2ddcb5681f5089a387a220c0c90bd617dc1e284ef1eea3dc422084bd0556319212fc30904bd113617880c90bd610142fb83c509de021c5bb81f51d5e3ab42218ea90cfa091a221c031024a245448e938d101202c406c8e9f015e0a7c356939b1cf111067ba8e371d4e3de47b882f5024a00c433e84bd048e246448e93490ffe202448080d901ba00240bc8082880f06fc1cc8b02880b00cc1a3d571001500ee01d827304f63b8401d827f04fa09ec71996ad1ec500ee01d82710066002c2ad8e9f068e08ec02c82f105ea4d14781805d1e1a3c24ace86f50d263bec4a88efc868f00ec76b82871df9091e37393ba81af19f43864055846e156c2ac80d6807700ec02a86ad048e0d1c7744247850e0a2c7b14055807609c4b4b80551c4a0a4c7704055850e0a2471940419dca0a1c7ae403b848e0bac16080330016091c1bc8271080a00ec7228e4d05ea4d140208e3a80770b0420280330016091c1bc803b04e216642c58293268a3dbc0ec8f671ec20bd402a4405870e38dc1498f5c87971f347c843c58bee155c2f596d726c2122c2764379846e156c2ac86f50d2619ba123c6ad048e0a4c14b8f62867b15947bf42478d5a091c72082951c65091e13880db8ca65aaa01dc03b0d5a3aac14a8ea480770d2c019800b00760bac70f82931d4900ee13882370ab615642ab803b1d3a0bb414582891d56387cc0586ad2c5a39e475480af02361a14123884b101203641be80d78dea5142043c33d0066002c06b8ea506f23d7417881f506f21bec11b855b0ab238b404b8b731d120f9c18383911dfa1a5c04340d78066002c37d82370b2e166419e823b00b20bc417a8e2d078a025c16883db07ce006c0568ea71eea3a3c7b98f5101b600e414a823102ca3c0c1d7830700c6035c1cc89dd2ddd0f162ad85590d4e1a34337439b80361ce21becead097a3aa219ec03300160cf41bcc3db012d0cf6019800b0df608dc18b838d072a025c19e84f106fa0de41c1c2ed05e23b921bec55b0ab255721bcc2b10c6e30ba01dc03b00723a721a3c2951dc10d163779622866b3dbc2b28f6080c31a7c03040db8e061bbc06d42eb853a5a5a12fc27b07321a8c12f426d8bf25b9a0eec6b304dd036e2ad8559046a1acc135866f04960e4c3478eec810f1acc3374061852a4f3a02ecf031e260e1c76b4055819217ac21a85f709de155c2b28b09195a06fc25e8f66808303242f584350bee13bc2ab8e4500aa387a019c2db00b1002e0058edb00ba5ab40058edb006601740ee8f3301b6018479180411cba00f479486771e36021c136838506f23a8478c85650fe61a9475e408780163b6c01981dd1e663ca478d8799010e3c542c585970f52010472e80611e4617dc2f586931e5a) (ReplayFast.packedGroup 6 0x123a3f7c7ef120a0becc234905a0a20b8c83448fd9d8e23f2480d05f05b6479247ed1db05ba480a471c81f05ba441a422c1771089228645088e3223e0d6c93a48e386ce0d3c88e48a1a3d258c487f489d80460054071488f802644a2444c0bd0c9d21ee17a8f3690db033c18f9050909b25948f4484983ca5c8ca7d4845877a440a41fc6972aa920de14f825090470b8c89248219d86492a40fd11922220bbc87e481d8efe61b236cc6d911fa457236cc6d9234609d48a746d984f20a0c8a3436d960a52921b0cc7918ed075e0eb81ab2ac50d5e51e93a30e6e28f49c8434d869a0d5c40e93b506d90d5e36c834d86ae0d348c8881f06c20d948a2962723350d361a78353069a0d448da91492c4e43ca1abd19d231e20841ab835921e2589c8d4481fa31e46441b190ee867f197c19f436d86da46748a4836721e50db640f914706da43c240fc36106c6439a40ed40b103a0dbc1b29146903b46a41b091548db32074c049347002a1b6240ec0532d92195c12a481b865e31ea40cc7e3188d1fe663a87f918f52026110809503a51ff62fe87db0a2d1fee4d592e48baf1064197cbc518ea31e40078c5d16de0cbc2eb8c750ff31f8c63e45d79cb21d14b1d8c2e865f0cbc3fc8c2e865f0fec3d981a918ea53ec22089950fc620e42eb817115fe223c23583d518e60cbc2e18761072225c41c947f987f61fe457c85db08d631347db8c6c8ff30fec0ef81a929f62654b1d883902e21d14416971b15f63194235977118dd1fde110809906565ebc157868d05691fce28885130e3e03bc4ac87d68e870d0cbc3874328b5088ebeb87f880c34f0c11180990b9616041958061035e06ac59d80532652066c1c2842880ff033c03f408f811e074a3f8c5c926cd1fbe52791f124a60b8484247cb8b4a16440ad815903b50d761ae87cb24f60d3c8f947cb86d20d4c8f3435da50a47a41ae92748f77165c37b93e08f5f2a443d24753843239d2380d30512691b661c096a08d4b19f401e843e821f0304087468b8276573a242c68b090a169c36c85c308a51a26002904922f20b848a846838c3e50ca33dc5c30b4d19d630f948c8ce31a34c19421180da08421e0c5cd09390e8634993aa86430b7408f8303064202da101c3fb1df1032e3f38b508097080c20c80cb00960e841e087af082e2bac2b1c441001d15663f38b548407105c1d080cb02ee0f04101800f089b0cc423640cd90de003a065c419019a012c1d0820307820fec0f186190f6e17f43d785ef163e2f9c49e80ab089a011c41c81a5019620b44a28d5d0e8a07f449387cf0192146425d870309da352a066cbe704060f0466c8aa113020332226c6191ac615642b18b1f089a05c449e465185aa1c5434983548c77235cb6483548ac755b458f89371ab111fea9880112b9d113e41585832fa10cf600894d8866b20dc281416f83c63f8cb1a4103833e1602025c2030782012c08185ef191610640b784170ac505be2f78c8b14aa295c3db87b91e9a17442278a91066a003c63a847f1a45040e02584190782080c3db87b9020626cc4da87e718423d342e8844f15220cd40078bc508fe2f72081c3f515b5012e10183a107821eec3db841706861f6419e85ef1916180420c83fb03c618643dc85fd0f5e17e43178d5d14162f9c506800f29f606a43f38839107626546b1882d111e22d40b88e591e9a1744500874103fa0f5c0e9816f0ece1aec5488d4701920ae403c806b009627c4016889b1aa6040c063433d8bde322c20c86190442105c3ed8423084a0cf46ae8a0b17ce2834550800f29f61f9c9988d6311ea1d04bc6433d8f761edc1a183fb0f72003c1fa8331067a2f7231bc7e71ac5158e703800f2b8a30722acc7e71ab9113e317844e8a9f16ac4a543c18742080c3dd83c10ab2368c2a7841917f5153e3dd8a27145210043db87b90bf217bc31787e71b56176c5988e591e9a174450083350da22a4472386dd0d521db467b841718ba067c4f2800f04b60ec42a745598f760f041d082030bde10646458bfb0bb62cc22a7c93313290f063dd8d42866b1edc3dd833506850e863dd8b9f082e080c5c9841916c20fd4007420d878205ec3a6913284072ef420c820d1aca0e843db87b90f761ebc2f7841719160d0c2b18d831b4e296c52c8f4d0ba22a44101433da54e49dc182830b06790e861d08c22880f1a2c34493f6874308346b284172f1e1eec3d784411b590cee1f9978a841b083420c86371aca16dc30681770f76105c19d83a1127a0eccad8433b97fe21bc5fa420d8832359431b81770f7608346d38c1f0676105c6c1420d8832359431b81770f76105c31d8227041a0fcc5ff8d6f155e0ecc0d18558841b18ec3ed84170832359431b81770f76101c211820d225e0ecc2a78d6e880f105c0bb87bb0ca216f41e087b90f76109421183a1256e49f42038bde8ca305dc6d88c270676362a31dc417083218dc6b285ef262e4ca432081970ed216a431d83c10766362a31dc1770742306489946379aca18dc20c8aec8c6f1eec59a87af082e110459645639b4e307c70685631b05166eb028dac8ac70fcc43d455993ea0e846cb85bb25e636422a7c1771846105c19d800e8a07183448b44f1844210a2252c2270851128e03186a1060e4d4a221c77f0b924bac34487aa841b1dfc3db87b90bf217bc31781972e9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x377430b8e0107f61ecc47f85cb08321054701800f0ef62bf42c48641300640341f28ac70be214640af817100f2034410981ff01de04ba07bc1331bba04c45c0825b01ee2b1c60b8d9f0fa238041fd87e30ff637f4007929516ed03de098822104b62e040998c171c021f8c6fe95ad01ed03e629e848681ef37146cf8e010fc637f43e8953b044216a4a5192950f2a146429e800f1bda37742548e01149a292c30b8719197e608c06a84c5116e4cc44e088772d9e154c2aa8f8101f210ec21c80f68b531f445bb425b8266096c5638d9f1bba034460b8b191c01096e6cf8e03026208843178c171a3618a42d48dfd0b9656b44518c8b00c237146ff85eb3006105c63786e10b72529429e800f0d7a096c2d18ded03521dd4785887e8b53380457f84170ba25154bc787450bbd04c60988bb4843b004497a4131843a104409844ff81a2185c2548593151104c65a585a90266377427f8ac70e42380460b8dc50262171c6f685390e0a1912391c5390c891c860998ddd09fe2b1c068852900fa305c68d80f1025a52ba382c1331bba2b1c068821d0e3203a459598230816065c6ac8177206113fe2d4822709fe56b46e244ff8b52089c10e81331bba104c5bb94a30a7a37b470184ff2a3e232c42095ab182d04b641e8815025913fe3928d1a843b38042d484ff026637745a58d9f0b122b1c3d983fb03c610645bb841518ae1464a31882b106222344a78815043a37b429c8e03001e371468d877b00fa0f5c3eb83052c0508761fd81e328c620c445e97050856380c525821c8b131ecc10f8419082a12bcad684871c0513fe7008133171a377210ec3fb28c620c445e882b118622343d886270c2e12a428f8b89088a1c84391821d11c21c142c2855307ae162427f4b8d9702367c5a58c17015620e4416982100b12e2628f89c0890f003c6f68dc5090e346a5c3c77f170b52dc7214b8183be078c5fc4b2b8266377456380d10e3203a465e98230806427258cd5df1a352c165828dfc91ff367c6fe8b19083223fa58ccdfd163204cc6ee8b2b107220b45bc805896f75594b104b7983c65d225bac3fb0c32078cc2098188bbf58ec02c413382662c042d441338bbe16a4a788b79169604cc2d485df29e22dd460d841916ed2dd62ef85a92b522b1c099861d0c8614d4a7892f316ea371a099c5df0b5253c457e84190266367a2efc5df0b524bcc6e247938f4a1df43b645df8bbe1e4c2d487f116f3104c5bbcafd1c01177e2d4821f182e16a430e8b77296214642e48227158e37b42ef8b4a96ef16a410f8c17169616a43c98227158e2dd42098afc96eb2dd46f747f383ca1ed43f945df834616ec31484590bbd2dd627e8e048f2716a41138ac7043e1e4c70092f315fa1fc460b8d9f169637147018ded034616ec05585dd0faa0794a554afd9bfe1f8470147938b52087c3c98dff182e2d2c30e94b10a321fc49798227158e37143bf85c90f561aec4f18dec8f2716a41138ac7043e4bcc5a58d9f1b8a105c0078b2b25de569a2d4cafd1bf90ee60bb85e087470ee41d14133a5e61874a7886410c8656a42d485190a6a2b1c5a58c171b8a37fc6f681a313c61f0409987930bb92dce15d884896cf07dca248134969b5e94a894afd95fa2ed24b2c2bb12c92cae00794fb182d27a60f189e8963b08a42144afd95fa2c6620b88fe95fb2bf40078d1b11fe01641fb82bb1c021ecc4248419182d2c4eab285d8962310641144b0f813e204a584c68d0d2e1ea2583c51700f52c1620988fe9607033c02c48ff91fe380a070c0df01c12bfe70087e71bfd2bf647f8e030826367a47fc7e31c01205e06783fd03f901fe47f881700fd2be60bb849289fb148c27e4af7aaf6506a57ac0cf20452b5e56b8af5241a0bf482d4af585f20bec84d4ad7a152485c17b92ce95571b8436c4581833e160463d41d58b9608640d681d4951f40b489a82e9222d0c3692f830d21b12a367fe828524692a0e9e884ab14b529ae0a789aa94cf0884a8a4901a0a641aa1aec78b06ba0d3c1a9890094b7004400d80ea94b3017c35095c094a7052c2144a51a4da0c2c8654333806e0cca063c5ed0be2031a527cfe724da02c490d4a499f46427c05890628a2310c4219851100f528de02c8a33a3ba28cc51b82d905e6478a51bd1f105ce475a519d1dd2b460be486649e593ca0162511ca23146641f4179909494670bf41789282944749f484782f5256928860ab82b4942b183c51b4a078f2e1d5a4fec01700520654b38475783be068c3ab937e93eb20e4416937e93e7189425481e30f6a23824f8c6252de127b692a89ed21420b6c93749ed85e20b6483c49e594ce27944f682db151927b64f2926b05e241da4f2c2f305ea0b7483749dd8046005407548e391c643fa4ebc307243526ee1b5915493571fbc02c4973945a016247ec17d288e4c14ba8482191fa20824b8c98f075d25b600291a4904320848f44969849e26f44044959800a25944ac918a92cb00148bc495985ae4542176c95912d24544176904892b3450cb9f903a92a301144bd97f88fdf293c3f74945859a5ec4061821292670124b5695990f490dde1bb882e926324c488a926306be495a498c93122360d4492e493186d60d4c889492b92560b6c17491249257409c16e9030924f0b3c1668655162524765298a5092372a3c9fb4905808a) (ReplayFast.packedGroup 6 0x1024801803f2bda3ffa01fc46f0485001e33f86e704561a8c1848915121a12dc16282411ffe0004003803f2cda3eec42881f111e223a480487470e15321e3cd92b694eb25e40b3837d00b229d44bb8fd894eb25e41be82ef12ee4012468c0592bd601142cfcfd905de4012122c309061643120f6c69f0d4648ea0b3c97902ce07b42cf9289251e09148c1813909a34344bb28c62848b12cc8f5928d251e4a24373824512f21344a98847f00a2541c943847117491346947928921a20484268459f8b3e322402c459f83da25e42cf8c951935167e02c859f12f210a409c8c99191d167e0f6805905de4b2c0958a7689a3323cbb28f3883db0df44bc8167099a13740f68f411e7a0fb4b5b42458cfe591c46841ed82ce25e426e84cd00b232240f68c9b00b2323c4bc805905de3244185811f14e907b602c859f06fa25e405e813d09a23b940f68245239d134602c859f06fa25e405e82ef1eea07b491e8245990e13cc23f41edaf624db4b7681ed09a1059e0b38079056e2dba0b3c97902ce0df405e824525124a340758ba900a212dc943424592f20df405e8c9d01d601441224c9d992603a264dd0c119330c2c5c54c978256047c86e4c95a41604ac53b8c93827210a2644d2d305de4842395c6a30e5659f2643c05906fa321c969889f0dca0b42643c2ef24222766373889e8c9f02c4184937c82cf059c64489d9048b0df405e82452412484486091fd006e193a122c059048a323a642cc87239d102605e806f190a1022327c05b023e0c2c193886b0ffe020c0df864f220932460a991b093b327648c14245806a016408f82ef256a4b4c963830b0d0a0c9c4358847048a0d9c3279134991f434417790e0991304f40744c87a4420bbc91e4c6fabd60df2087c0c52f6213741f64065855a050403280c12db2043ca838eeb014a02a4a68900d2d9924660328c6e922b09cc177867f2cfe0c2448a8919271a211cb3680010589320e2459364848712dc1214c75806e58fc504489f8162227c5e4425fa71a097a639c6931ae531c601e82f5097a1a949a580dc98df050c0524c6d8d4e0aaca3d4c6389ee2ec262dc0d317513156209884e98a729dc5d2807d15bd314644c86c6989b14349894723873607722e3c5c70e4515560d68554970b1bd499e93cb05a5238e3bf97d91709208e5bf8ba90e0e2ef240fc7071bcd0b5e471881f05ae208a625c89d2e5d312600291b0988f423c61fd1fd05c2497a525d1b11496452261ec04529e917fe27584e90bfe2bfa43fce2f10fd30e6383894c986f2d5c3838b3e969f1d3c5a78b5a986b484484f82e124d930ce8fd959f2e624d6a617c707273130ae7f194ae92e306c43c1952f2f2225c4a484be187762f8260dc17102f25dc407b4c1982f21c0260bc7b10f6636ca5fcd1b3061e45c25c4c4ab0a6e4f445c44be59fde4a242389286820f01ec08389d097bf3fbc08c90d097b31bb402f86a3061e1ca6130889f0e512f4664f909a979f25ec05c9575055d2f36074861f22012f2e9fe936490ef2c9421b8b268d57184c30b8ddc83ab52e435581d490b305e443b45618ac221622aac555283d184617a861097931a8cc124b95972a6122298c0370a61164e28f85928d4b12f4352497b826e25ea0b4c61302d1282601b8a08831b17140c6416780a2059a0d0c4b303412536259894c91e703044794bc7860e599220dc62f08352e7618892e89737146cac54b958f1a2f924f1c52313c525f630c897c972348a486a8313254d2e3e42f83890ae92e3627b831315512e26070815c81eb1c9407a4b81922e5e225bdc52b12bd2c1e2188433160d1ef695b925f062243620f7c1ef0f79280e3b08a0288973ef422d418d831a112a501d443140522364469466880f101ca064b779d7e34aa203c4070f492cae86c8313256d2c662e1876130d1280e3b08af3031e280c9e096250f491ef62ab89cf0c3e1ef4a5a4b058a2601ea256c4ad27c12bfe9c1871495fb5884ab28b7890ef184c43b4ac781a2551a544c6252a51232e465838e8faf077c0f18bfc89f313e43eb4a4d8d265efa380c0d10e01292e17d904081131b1cadf80888e031c040fb49e78b5a37224e0cb7b13d1253e00d826e835f05f40bc8b1e811b06bc04681da91ff070c093937e81af187406b48cba89e0e323b7c5350edd21fe2d3885b302d1c763d3871d0f5521de8078934883b1074bd947318ef6189c39848158f8a12fa404c4590a3651da3fdd7ed05a11c863e38db08e0b4be438945dfa1a24ffc92644ff8a3e13fa1c9c239002e00a41198195072516e6167837c8877197c21d45a9a80a544a2c4c72d0221161e1cc917e842717ec10945558be2084a2a1c15909d513161978c76890f0cbc5e3448383be068c7f1954c8877199439a41338a864e5207dc4a901f654e42c394d682633ef497240f581ea120a07bc0f7176903e61d8831913cd03de7008555026203dc26284130876121c20881331bba2c14a518c171c06356400781df0f6210043fd80f9158d155670080f7081604c4209843b090e10440998ddd160a10a4c0183170a32305c7018d1b03be1ec407c8ac701a203c499940f982663774ad680f8898b13145bb45538e322532262c41301ed121e1128b048877103c07b44398316202212dc2bb063641a2097c17114cd03de6cf81e3026203dc10b81ad0266)) (q (ReplayFast.packedGroup 6 0x139a5dad3290ed9060e5c58a7706360162095c12b03052a7654e837c96bf2eec5a6cbbd15c71f845df48b9856a22e4214428b851609cc13f920c8517473c145923a8d5f1a9c35787aa95c35ad412782530ebe1e9256ec30506361d5254fc04904662a7c3d293e72d412a7e02482332f6a31b424c93e728a92a7637d84130b712a6631782af16764c749d44a518ff2067418e859e930b26143d241b38c6206ca4ebcc4900b10c0e35982ea86030c0c865830121890c0e18189d6938b3ed41818fe6825704ac09290988dbf1a9c34686de908f430486a835b21591d0664b900102463ed2273c2b10d665efa050cc3d056d00060508a5109ce211c5d892f30c3a00043a085c90266190453b8b01043e314c5b08fef01e60124a6d90d08e83211c5d892f3174a2eec58089c515bd139e528800112ee2edc5de899d04661f8c5df84192a261dfc20b841316c217bc2fe804b0e82003c5cf81a903ca3e949b08bb52f56139a542c27106960e041e783c724ee06fc1cc8fef053a488253ac437167129ce02496be94a30284511c823251927666f18de10fce379248fc4bd09764a1c64192888e531a8c39440a18142288c214891f0c3a4bcc3f88b01034a172410f8ba517622b7c53b8b6101e616ec0d189e327ba23aa48fc91f16de2e2c18c8058923f00045118bb713b210a45de87e31716247c5df800713ca1d1c7a68139045127664ce82330d1a1b344ec4a2381422eecbe38bb725e62c045d28adf108e2ec44e2c429044e087c53b890589fa2d82423c76f0b1e4d9a3a3c1e9041e001a2cfcad1159e1f8c565431f953a2a7c3f38a98814300043a380a1108e167c18f8a7716de2ea402484290442089c56f8bb72f8e2eec3d296a10ec22ef4b6b87e323f22efc1db8ada863f211c5b7831f00b1211e3a3859f13ca23cc000859f053a09145c5459f8142211c050874713ca167c15a8429120a089c5db891f977a1f8c5df891588262d32482ca7710a223a6060806f26e5167e2cf8bbb094a23a2042c0310109201e84f830920c5167e050874713ca29dc5dd8851177a03043f08bbf08325bb415a40dd8b1e164435c955881430004b5680dc80cf019c05081cb0851155610c855481bb00043a3859f022e201c5d4934516de0374149890490172b7457087e315c5091e0198e6881bb423c5118ff7256e4ad48fc92af0062037433e880b123e091a403c59f022e1d1c40384670dae10a45d489c5211e4ad448a84bb2a95201e000829f0b3e045c346874704664d944038429044e2714366899d176e27662d486a58d4a2efa4e2c221044e2edc56f8bbb0fca0eec56d8bbe848b091491f830721c5201e7fb908f14464adc8fc922d006202c440380dc92ef2eec474d7c7176d167e4748001268a167a491cbbf176e1a963f18bbc8cff0304108459f885219fc23388e90e8e1a942cf8915052629ca486c8d11f464014803885b1ffe3f84373867d1792248c123467f80024d94474868d0e8e10a42cf86dd150e1ab433f459f90a2602c2cf467f8cfe0a4c486459f90a222cc27988d10b3e3e8c80290071ffe3f8425e830918751a967d19005200e216c7ff86a50dce12f433e93b0922b423c95a8c71255d243691691f904fa2a12482cfa3200a12f47ff41839f4604a40c148e980020a7c3a38a770852214445984f31716234480383091fc12346092909f213a2764831485190a23e8c08d8fb490b761c47d14851823e049480f45078c5a141c1f697c48eab34a469187e71a5502963d295130efe1edc3aa406b8da2029405485d100d51d1e00080e926021d1a423c2c516dd1d1e2148139000e2e2a385cfe705ba401214bc29704fa48ea2cfc59f0cff3f842e7c27b1fed167e13e84d1852648b2204cacb2fe62b32192d32b2f72599c7094305959e2b2c3f38acc85df3df47b885651d4d0b16162900305264aca162c297052a3fda144c1bf215907c68ef818321ba0c8493340ff9fee436495a832124bd001e52883050606438a001d26920064b3c19090de8003000407f91eb000e000c910827524f9001e0f880ff000e25e2001c1f100d2000c4bc804501fe3cf47a0800104e20df405e8237014202942e7950700f600b40d5885b2d2d000e0f880ff12f2001c4bc800303e10906945828f24f907c607f91eb00023fbc146927c81ff00044bc805901fe0904642827303e225e40228243891e0df2120c00100b203fc1218c8904e225e41be89c5120a053cb48976504822ec486084f72415090e4bc807904e20df4468814b229209cc12096911909090614582ef259d08ae13d91fc83e3052c8a4416782ce3f6414b920c82cf0a2c144900281ff000407f8fd9052647f207fc00105120a1c7fb403f96be0a241398fe08003059c000928f1fde03fc0f89289007e13420f8c97912ee0df207fc979008a0df4af580078296460a000c16714ea00040038059191203fc905803f2eca318c86040ff80b232240b38a750002001c17792cb007e5d946318c8e807f25ec4bc40078b3e0162000c16706fa25e400088d10b3e052c8a482ef236100060b3897906fa00047ec8a532b750006000897914a625e4001c04518dd000653a81672002401480380071f6a0c2c09184f7064a21ac4338847101a0b14000800301fd001e0b38979000e04e47e5400782ce29d48009005200e001c7f0897906fa) (q (ReplayFast.packedGroup 6 0x31ec20984170bad08ae0df893c80cb0194115922104fa0a1e91d8295245909f6115827d00ca488491682872d5a473a115c0650456324413dc27f04f64aca115c27d2d5a08aa62ec20f13bd09ce13991ea84fb019462e84d083b3076413f827d2005134691084d11fc1317603284b68b9f072c8c144b7896e09f42e744b79fde0a0493e422b80ca09cc11591ea84e709d4139927c892300fc64a91ea810b017c042406580ca321c62e84b72faa31740328c87092212de68e8a311359124662e84b702b2321c248934509d631b44ec44b7896e31745188ce299ff1dfc7a68d0899c7109468d44b798ba321c24880591ae65ab434b8d1312ee0c140678cff211d124664b96cd0dc2338c24884b709d6276262ecd1f00ca321c68c8b6f065a310c02c93452faa104c68e8c5d057641bc06a8c6509d6056c5f84d1f990e26b429380652faa34763bf8cfb8826025c6554a319ae65ab434b87a480cb248c3fc8065190e016451881590b3e033c831908f050609d484d96ad20ad28c602c89230ff201946438a31019e167c0ad8cfa9a33109467dd15f30764672661cd1d1dea03442044a31a0c6423c1408fa28ceb145c2a540658ff2321c032934509d612ee6368cfa80cb26b43588059124612ec2758a31135a325c2938ce31a32019433a8cb109ee5dcc6f844bb975e33ec63680d5198612ea68ecde31bc21f946f34d1ba292457c13a919c8d63031439b884f1c5a1ac2127d39d049e1954ac74d19992e58b42934d178732464268ac5c30b9a4d82616c5ef1859334e2f794e09987589466945f18be2548a25dccc32882345413b920f0976415a68ad00509763e8a643cd1519ea345c0a8814d2ad619547148c870ff1345e68a8cf50ff234542478045017a55d42934d15865a275e0a889d680d71dfc3178b07080a544c13689f900d5344e91e923b264a4902688c81300b1206662088191889343e03986da99f3152caf4854c9937326c67c494f8d6a253c1664d098f5617340544d07882e59d2682d4550f4a173434693a69a0332e40ce4cff8506426a67ed2a521120bec8fb4cfb9bc237943f18de699f3104cbd88c5299eb104cb5b40cb96aa032c5ab4cf38fc62d42678d77516a133bebbc8d5c961b2c347ae436d882e0db237cc6f919d7105c74a4ce999921fe2672c14d008a5a12671d6eb25611be635387370e6628f437c94bf274d0b8e88b910505c644d2667d25f256a0b8c8fe4cc399c64002643d15f1f9609dc8a446b18d62144a0d9c1b3276d0d0eb0d83428a4f321c293922c990f321c13b976123f9321e7ec82751fed2446255964a902710944fb44b9a7e2204a237c46f09711b0e6678a2319a211dc39388ab12221b0c363869f190d1236119848c992f325c66192b304ea4832671d20b04ee48e2670d21105c649b266ed2c9246e0c4c86d4cdb8ca609aa66bd0011f4604747da4201840248e2345c06f0d15288e51192c699ab4b3c93482e9213512e623c8ffe896f12dc96384b7097111be237847120050c36186922c99a7415c13c909a99a319cc33c920e999f32949674ccd9fb240141718fe69987330c64b4c4982a23122665c4b525953326664920d1fb20a648fe4cc999920a34147900299934acc1488ff6998f4b44934831121bd330e141827923f92eb65d69062998309a41338653197f00441294cbba13e418c187906e997310945fc4c6d896e4b2c636909c897312e484e4cb7a58e425c1749264891b1dfca8987a527e21ae42464cb5a5a20c4c86f4cb1a1c2407c17d90c0995b099c134801b2d75314e5d68c5305f64b4c18990e099571f7cbd197a4995310945254baf975e48f20c1c1832479329690682e324d1328e64e90e099435b9413785fd0d6a1f7a64ed0c105c6432a64ccfe7200e0c447da467b8aae19ea5fccbf922bd325e91d91cf051e48b2636c4b9258d314e908831321812ebe83182fb239d2eb684f8313203d12de96284bb096e425a5d5c42518911016202923f24360c4486244059756101418790e2975749b418990ca944748241719264896b499c171920a84034b3418990dc8307473c171921a800308040c180010e3e288c30e8bab0b924e5409993670c8214645d88a7725e62c0410f8c53096a2d825d5c20114464bcc0c1928d0002325c3538baa9447060c5114baba5ce4a443e38bc10f2e49f2181cbab175e1f845d64211851a09d47f79697244108060c182112516248c4bb8001082631b4100830316dd08464918183171608445b784172d5e51ac0074211971625dc491877f03063cf47a080010dae326414f8429083232744f286c5017204e49bc8211045217442d34c9d8002248c64dc413012d32660008a9d12450c0e93e8283053248841818fee84034a2c3bf878d04e2398493e87a50f56106420b85c3001e4d844c5928724ee0e64910829d04023fbc86884770666340c0788c02992f4a2c5dd879b24f9325613b8fee97bf2f7c83f4c91a516323e141927c99130e6493b4c71824243421adc35b2241074604f8228839707440e585a698df08cc11b837c894b1bec989968d05a5060e5c58bbd0306104c5cf87b30832105c5b0800f10920aec02c4183830612944914c6d86fa1bec2dc4bc986fa2f24631c6a7109d029e00d8013014d30f69b2867526c11d663ac8e3e98771054a48822897930df437d85b9081e) (ReplayFast.packedGroup 6 0x19401a803713ca03fc085897900920aac479822d085205d405182291e9a167a051c1e9014609120bac065006a00dc07f810b12f20aac40e859e8147085c208839b0145042e01a806501fe10a401b897913ca31bc00082b50d9a1b4c0ba80ef018222cc33f820f09e618b411495cd1476042c51c85d1278201c40b881b3041204ac62685a911a20674184900684132b2c53e844b041106ce0608f3d24fa06cc3c1800f07d232220bac9e5057204640ba8a9b159e167c183841708261064870800f155a29f43e2884882eb04644f282b9251a2b3c2cf87c5082e104c20c800f155a212453e40ff806a00dc4f280ff11e605d207fc0ff006a00dc4f282b900020194138824309660c14116864b0236033c86f90e11d223a3486c86a10f3619cc70386c10c1a242c47887110e1a1ba4192805d082636aa116c271251a49f494590d1045a1e6c3398063055a4a3a121c001060a090c325811b01a2437c86c879b1bc5090e93e928b20fe1e6c0688de2845b2794138928d24fa4a2c86886a10f3619cc03186c112124e34a4a839924ee0f9c04b417588f603fe01a803712f227940008065055610a407f8305023222cc27981750256175c299890d26420f1426a865d0a0d05d60008b0320fd04664288bde81ff25e418280ff1166083c27981190256320cade890c823325e4182928d1fde41fc48f8cc3024e378c6f08c0b082e16d43bb800e81ff21449468fef20fe434448f8119157100de01a8065085200dc0a58bcf006a019401b80ff05560bec214814b0e160c040f482291e9a067207fc037008a00d4214814b0485037e1228a9d179100de323806505f600d415a82af0d1a013c2148c6f04e200dc08b80df02a604e4aaa80ad01fe0b4437e86fb2a26047c122819c823f0fb47f740ad8dae10bc27098071f4a2c642d2975a806f019417d8035055e1c2c32384b3056a1b5c346804f08521e34000827100b255d45e79555087e02b4180834b03d22a6c11481bb140603dcc038037023e438416e90ca806f017c116928d24fa4934943867d079e1bac21580371102220c3f5938d26ba23c40ba825d05921c241cc846c8c8f019417d8035055e013c15a94dd26021a34214827101d2045c0a9813901ff0c0402c9555087e03fc1f6c05f100d0bee17d803512f60fb217dc2fb006a10a409c83ed864a1d5420996b706010bee17d870b006a01945e7826186021d5207fc059087e017c1a5832701fe21ac4298885125e098412e86470c9a0e5c1cc83ed26ea0dfcbb387970ea20f3c3e381bf2269201e9469289250e2f9463a470b817a55d21f6d0d5254a0c8492c40c38c060fb406187388d8b19dc36046b185ea1ac4969938d06125752342c80726f61a12358c68510b60bd405892d28d0b3e8c058909e8c97426c84e901f193e19cc251448f84c2191c3258c3088f700d415a8064887f1c2c7f7440598e24a221add27706b647aa17dc065055e00d601a842522bd080623b8a1b0e4d00d6032832b0d0a00d4bd8842507ce103c0078d17087d00d603280350d0a123c02c8201213a4384362831325a6025c1f3840f256a2504952420180ca00d4342848f04e2080415388430ce60bec04b884b080a00c404b84250822103c20984dd001e1ac45658a7714b229f428c847b0eed10168478405081e2502425cff707ce103c4a08ff285f719cc350805905f6017c4258b2b175a1e6c36089091216243c9c688a5110e5254bcf8397073233745c8948726ea0d2c1bf87a5079e4c940df913690971b1464f8d7e9087016486f909b20061b1408c8cb5012e104c2cf420184020162247c0bd091e55d402282b28d8b2e2c0678a9a8d0b2eac02c443f884a4672202c3e721110bee8018fb51fee401c33980630f360ab61898d7e840309c456b82fb00b232c40318cd10d421e6c6bf86c118a6242404b938d07ce52541cc8cfc821f043c84741839f460ba47f3413b8f36327c087c2e924bd00d603282a9006a043c02c8baf02a2457a087c065006a48b415491cf055a3f8491e827100b22ebc0c180bd19ea532c192910f0f1a06fc1b383cf272e5d1201ac05900ca0cac03282a9006a26b4100909d055a401408797b1082642742cf80cf1245043e15489ad1962046454d8c531936318a01ac05900ca0ab410090050552483c01a92b51eea3ddc13886c502760b1c0748051009a12cc96391350d0a0d9cbf3884310964e34455843f08e24b2c087840524d628d4969481382a246c2362c20121c2019415488132c3a5adc9698413062606722ebc6a718990806100805889bb410408c90b888ff11fc84c811921b911fe0938121203d0806032820108fd0bee8fe82fb211d11fe1548ca887d73334b0e9006840308040aa83eb058e175c5d5440582aa143423f43eb87d658745d543eb80ca08040aa80e909ba101405e96b7262233d419286d70a960fac4df440580ca0aa4409420180ca0ab415482710d8a017c100813b058e014402685d7199e332c51182e308e22824b1e81628403019415482012c3a204a100c06504e20aa415686c5080a0cac67a80c5091e0c942cf819d0a2a014436b820119ba5e642388dc8880b332c651840502420cac54d46c5a0023334b0e90070dce2e347da813b058e175ebd884112b990c0618086c48b9f3d0479e85ce80cb019413e4295882e106440d427d8ff2)))) (q (q (ReplayFast.packedGroup 6 0x103c11482cf28f219943b6804d10b9042e03a807319f2169c3a08f4081ff3e941c680f702e2184c0fb882f11a6232cacb89e681b31ab435a89871cc20282056c009015a1acc018826a815b02b43858035001210a406080d901fa105c20c877f2d5e594411440fd94a2177c0ce40d981b2105cb57967501bf02d4bea40d99c3a31fc204831d0bbd0306037820f2d9502d6162928b24fa0a647f740ad806a0df40568cf5006a002421480b504fa30ec05bd675015d02d670e8c7f08120c74059c24123d502b601a80090d5a09f4b57841714a202b2057c16723d63fbc148928a815b47ac108927c81473dd47ae8e8f1e7a002c14983208107002414f868d197e5a3a038c29f3015010643f80411e7901b67f790d124fa4a1c945879b0665017e3a084051fdd00de26e8fca806b00dc1958009006a017c02c934d1951017eab596b700621974207826e80b711fc66b40518d5a5a3c03a8d0e806f002401a934d00b200dc6548009006a32b420b832d269a05346744037995a5a3c00d840f059900d60048035135a0a6c02f8059006a00244d6829b268a32dc0288037259e49ac9698cc1065a105c02d900508ee067418882bb21c20524207849f1b19017e359826b0022094c6758a3c80a3002401a89ad10e2017c14d805919aa330420b805104d6004412986970f4a0c9202fc009006a26b402c818300b735cc32982ea80a30e5c02c89ad268a32dc23b86730ca61a74129939d00a60d2c547810f027606fc1e4982b0d7d00de01a89ad10e2002201ac035102600d4004805901d212cc01b88cd200a0cb402f82710536333c967879b00b64384163805104024b1a02dc035001200dc02f92cf065a0a6c02c80310d6609bc667879b04e20e5c466900501d212cc44e805b00da02cc963872708ee22a4456888710060f1c1e68163069606ec80582e280db4b3c965847902420c1439f8ab2806f03a42598059006a49ac00492d3065a09c4151829b05424b3c66790050d3e33443cd86c30d8202cc028890925960b1c4768b9d21c100d600480350d6600dc195815504d601c452d4037801201b401b40718d6609ac67589110e6d00de0048035119a1c7c01b805901d20cb41f58ca5096609c4667879b0402288c059805100e20b1c64e4071994a12d40908479060a12e4559403593ae002401a806d853601b201ac009006e016401a8ccd05420cb201ac0e90966016419682710d8602cc02882c7006901b6aba8e290036336a032d491130e09ba02fc2a3269e3a54b4786f902aa087420b8a3d0e6e4be49d3403780b2002462482a3065900d66708c9d096a5d940908f38806300448b2400980ca09c401a8037247a4884018878d001248ec15a82b100da279483188f305ea431402f968a80db0ac415a842904e201c2004c035006201942148037247a31bc004808300da02e409c957480db0aac7f0804f0da610a413890c500da02f438593012aaa0b440a980ad0df648e491b8531247d020e0328035006e002401886d7085248b43c6922104e20df48e782af190a0114479814b01be028c191822910d606ec0e68885079e0d9c887405f8ce6017a018c037247a00d4910806504e20bec4f2897920c60bd4004923b0ce600c491688f30f364314b45805f90d621a444c88f10d8e1b04233805f2c8100c601b8065006a0bec15a8009a47a488483182f512f23c04782800104e20aac7f0922d024a0ca443588690ffe20144788009288212f402f9239091648da004c03101b2082400481e1016a18643e280830bce06fc41a81fa80e3052c385806d017222e2036d22124360b748628301270e02da02fc4b3097a4d9491b4037806a31bc032803713ca25e407f81750852017c155809d02ae1e9434b80710df659ac03684eb0be210bc68a93610ae21eec3d5406d80da021620982ce80e300d401b897900ca05d402f82ab0f4a03fc214815713ca23cc04e8049160e123403684eb26c215cc3b0844880db4d9425d405f806a01940ba803713ca0ad4366805f0366019401a8c6f006e25e407f811702ea10a410d82b500be2794060814704861b5c36986cd04e23d0479e811f085e015ca6e8c3d300e30b42f881150c3e01c40368603095a121202fc17500ca00d415a86d70d9a03fc214821b0442045c01b89e518de0004138815d015e021402f40af8d9a1becb359313109e14dc28285090ffa1dfc20b84130e72006c011802703722a4433d855b0c42030a042c685048a1ac4193810b10d6219c0318bc7015e214c3ff880d200e4b4c95b848f142603f430c822a80bf057428c811712f2279479f8f3b251a3fbc93e907f21a2017c9479313109e14dc20b8c83123e003c9438de1181636dc1ce847512c5017e057805f062659cc373885715521ca4400880f09f61f540428a1301fa16ec0de81132b5505d607f8035006e25e44f2806504e205d415588f30852055c116864b0eaa0c1c86f90e121b24374350879b0ce632043084175806a01940ba82b483673154b304175806a00dc0d98174848709c434286b100b1082638786490e2106ce4f2832508265ec20bac065006a00dc4f280ff02ba06cc0ba82450ea905d69468fef21a205d494741b38d4e4c8429d931282eb017c13883130dce34bc394410b9f6a193c87140ff806a019401b897913ca0004138810b055623cc116864b1606) (ReplayFast.packedGroup 6 0x59e0928001008a104c31782330556010c08c8b8506022a6a0a5c04500021bbc35387350d0e052a0b1c0f702a70364491414b8a6e1c4a091c123000104a6377806c824b0004192812381064da4022411d81061c4a07ecfe705c23f62060c001008a1a1ca7b406b81fa01ac060411b939627343f189c6822710c42198b0481fb03f480f40c1a1a2047494440458182000402286f5010903f683f81232131030602280010dea0c94036c0830e2901ae094811b21b9011600080450d2601b40608001008a01ac0248c7302960494214815301fa01b43d289330ec24a8402c820f027e1e3408981d126c1054e09f9530824b0114000806b18e603f4036960b0ff21e94b1380ff1245044e1c0827102260494910928b24fa4a1c89086a10cee4d7c542412585b6049490d926d24be054c92c4113a0fe427c831908f022642240a9c25f121103f602296ad00d701b400080450d2603040358d0101be0ad43fc406b9a0203f40a58c9300b201ac0ce414b8602067207ecd0100da054c36b82710002011402c81630296152c279806b01fa167a0b1c6930e2a1bc438c804f09be167c071953101761d040b141539a02049c3fc414b81d6167a05cc0b929a5037e0ec80df24410306317826d2a2617bc3008afe80db0304036875500d60162036c0c1064a01b420c89df04c104ae1238f3c81bf07640a5406d8182037c08b806d024e10a40a9812b00b1054e060813904c101b6060806d0ea9037e19287d102a609c4060805915ba037a0b1cf411e7a13920a9c0c1024e5f520a5c2971fc104ee81690970aca4282095c06b064e21ac4298a4905b6293a093c4b709a1049608982db24da4994934925f03da19dc9e64113a13e425c84d81ed193e1b1207fc0ff04f60a1a07fd221191e420a07ec0fd01fe0b6c0928fe681ff427c831906f1f461bb444f40fda44249349478fef0dda1caa075c12b1fde41fc093928881bf03f4910406b80da32ec16d80ea808b0114035838301be598c21440eba4360c2493640df80d60e0c022800101d603fca8986f10f6e0ac404180df0d9a27ec4fc866e81ff03ac0358383000203fc26984df0eaa0c0405c841902d903fe03580eb07061d5418080b908324d0207ed24d251e2f647f740eb80d60e0c022819d01bf0c0403685770e8e277c157406b8002340403580c199721d52038c425015901aea8980830de21c52022c0c100d60e0c02280df0826105c20c8071065e311206fc0c1008a01ac1c18071103103060358383008a0004621830101725f543fc9513083217f408884630147137c47140838d1e6032035c0451972310a033d20d21360b84934404599c60e0c01f80a319c60e0c01f8051008a019c78380010852029406080830e8e277c03580fc8183115437084990d5102b669e9040814b3c0c77282751eb9028e0a597f52291020e139922080e30c0409c8bf880db4884926830f251d014614592212c1e4a2a01fc491007e488201ac4cb0ce9002609c80c08003002404180010826105c3918003929e32aa000c08300a201c408b8035000200244f280a30f1a1dfc06f8271053e0a747308f4d0f4a1eac2148d150b8604e40a9841700da03dc00180a503ba006cb0880ad12d606bc75d89c5066642b2056c27100da000c3c689e5009e02b40758ebb138a12cc10040a58f4a1a5c00380ad0149037e01a808313ca01c400484290296105cb5780b504f9028e028803513ca013c041862f00e2002406f829f053a10a4110821b0272054c20984170eaa001c35987dd0fb6077498e801b003a01d40f9801b13ca016454180eb087e1cd405186f70b4e138430f849f0ba5037e01a89e5010601c400484290296105cb5780de810701440388035000200241928083053e1e9421487450442086c06c80f70ec2170c4c2946904de0044acc40d981b203fc2ea8cf316b103fe61287e31839036661185d516ad020e192827d00a200d400480d9010602d403481668107020c02840ad84e21e343b0805926c201b4001832703e221ac2378c5080a300d44bc837d017a058c02884130e7202b2028c163006a25e4064837d00e20004004811300a210a409d81390296088407686d7033a043c3a287a101fe33bc72b8175067a2cec20796b682eb0d6c185884680a3002401a816312f209f402880af00d201140b3d64f28d259d2028d6af075a0eac2078e2f008216e42c5865500a1058e01a897906fa052667a8324827759a4214411f94a602ba056c77f2a265e8c3dc85b880e300d400480ad13ca25e40388115053e0a7421488e9083204641148f4d060904562098417122501c601a80ad12f227940048071053a10a447481190b3d01c601a8009015a0c9413e89790b3e01c4034898f00ca29ca038c979016a01c408c40d980220124b4780b4815b002406c80ad082e0452056c00901b202b401a811306fa0a7c21483251876045601881dc82271acc42740d9819200d4000800901b2104c20b800f02261c2c21480c10832001c6918cf717ba18340f1958529f5044e06c8413006a5adc1be40d9806a002406c870b08520304085c19d000f001c2ef40d9806a02b4004837d064a10a4076859f01b2043c0858c3b2f7d043e1aa838f19dd042e05686d30dae0024152803508520304583837d01da02f40648001046a1d143d087a301fe52240858b3b082a)) (q (ReplayFast.packedGroup 6 0x10a437a96c105a61adc35a8ca1083201ac01187df0396152c0dc84950be900d601f800300d20a94032804108522c4401f8003054a4fc40008083008200bc5838235033a167c00386f52d824f84389806b1cc200d2017c29d054a1bbc359938f09cd000e0208003065a00dc0178003007e1d541928115000d00de01b800300820cb201bc02f160e000c020803f000200dc08a9513000e03ac6218075153500de0ce80890b3d00be001803f0d663a5400086ef271d000e02d802f007e017c1518271008200043aa8325060a105c20987190006326466387bd006e1e6c06c405b807e0004041802f160e08d402d93c70151016e3c6802f007e017c1518271008200040ce859f0e3201b464c8cc701b200de259805b09ae028a017c03f0082000437786b3005e1ccc38c84ab25f200dc038964b082e5b9201bc05f014a01041828425006d017e00080af2d82017c0038755000202bcb60805f000e010405b8073153502de00080af2d82042c02fc001015e010437780b7060a017c26f962330a60ada05bc03f0002010405b877f0d661bbc11a8413010610a420c841703ba0084337855b134e174411440b7807e1acc00086ef0e6502be020803f023202bc05b8409063e105c2098003000d02de0578b07008200fc11a8001016e544c37887b715221dfcb288419163902de08c80410b3d02be08c8041060a0296094800081471ef464c80c70f360802044c1192d82001a03ac1192c1602ba039c0a300bd01c626f854c8083000401f8071011201040aa814d00e6582c06f80fd19d101ce35686872d1e1b749df80750782138c38c4041800201c4044960b007e5b0403980a5000e310c3aa8417008202da052c00100e20224b05803f046a1bbc35987352d2e09ac00e8021171227fc057811d2fa901ce04480012d8201c4b05803f13a202940038c431c3a047c020c6ad0d0e5a3cb5786dd00e61e0c2e6804081d708d435686870da21b72044c0eb00e200fc000808901fb09b4317841706da09a42f786010ca62bfa044c32501d601c401f8001010601b4044819d0ff21c543de865d0fda09ac64c801100ea01cc146829904a63b9477386db241901b637a806c811301640758071022e00fc00082692d5e59d466086b52d4e33243d58c430b9a0222076c6f50d261fea075c03f000201c406fc6b30dde33ac3994071865601c206cc4b309c60804063c0c7259102262598c99188e30d4033879b0402031c26b84cf1dbe145499184791b7a1e9404484f70ae60a22063d0db06224992061d0cb05c24302053c0fd1f4501c60008071014e6114060c41708262c1c01f8235000202a413787550036132400340a9810616a2053c071007e000435986ef046a105c39a81dd003a00840348b890e26614c5264071807e08d400089d1014a0c940ce8007010610a437a957101da086c11093e100e2197c35689850f5e3e943a2816280e30c9401f82350002020c9f0866f0eb203dc4918071021d029611a86ef0d6628f419f866e80e31d1406c4055818e508a028c1372fbd0116b178dc91bc2146c6f8403f800200fc02a9363008a1bbc38a8659039e0144196865b0f5e1a4c4ff961d024a0acc3aa87150d264d8c20c8413082e277c1a1961b30ae0c34328879b1ac50156000803f008a1bbc38a812500b21a4c209890300e101460008045007e1bbc38a89ff02960cac64b80832fa900fe09280450002015405480c3014e0304028803f09c61bbc214841904523d3435393ef0e6a4be42878c5d078101469d78166807f03041c180a701860154092862f008a000421487dd0826598439c806b150e014401f80a527de12240e5961881830004ab880c32c16029c02a8125008a1bbc21484190fba26bc06f804901d61d540608305305e079cbea831d0b9d03ae67f86a7153d037e09380eb150d029e06f80c300aa049400080450dde10a42098221014e5b0409c87150602020c3aa40a7824a01141c196610e72057405384a50d4e014440e97d481bf030c000842901fe037cbea813f024d03fe2148125082e104c022841900021a4c061960b2ae208cc02a86ef1a0a589c40d8127009204fc12a811306024f9c5c586a701fd048e44e81f28187015409280450002048c3aa8157060a030c0b682af11e610644ef838282db052c000415782960ac415786a72de9052e37783e2828f59c49f340c386025b0403540c1860201ac18f40a98296011400080a9275e055c0b340a9818201140ab82b080ab0494000804500aa030c0a380a90832509c06f816780a25f520abc3450001051e0618001008a049402a80a905621064a1380dfaae20982061c147024a0114000841300aa02a42148419082e055c06f80c2828f011400080550152288421440c3865e0d82054c6ef0d4e1154b798735092e143497c9623055d01560928001008a01547a680c3028e059c054881d0a9502a626f850d25f202a406f8119150d059e4718000828f030c0928055000201140a584db1e9a104c3bf85190c5e000421487ab08321f6c0a381570b16037c5c2830118822bc45e1882516c9052e0008045023b1bbc08e40c3824a01547a68429056a10640ab822880ab000402286ef0d0e1a9c39a850d00aa1c149f640558296011400086ef0d4e1cd428485050a1a04943bf862f1cc215343fe84df09b6059c1c180550185) (q (ReplayFast.packedGroup 6 0x12bc5448dc082eb00fcad9416d832e1da41064167886e058e0bc8169260a546a0abc9f31be9054e22c8e3c827f12a45c141378f6656345124129894e1fca01fc0d9007d047e11285cb004615540d6963303b501b65448dbe807f008c08f803f0252089409b806c807f00fc0118de28253047c011806d007e378c0948137822e03a402c87190e0e5052094c11f01ee00fc10f812587e22d542358c20823f00fc5dd406d807e008c1f88bc10d5603dc03682251c2a37a4c0180d1023e35a40be8125184e104420a8db11b16049e0f197e128cd049606883a903be551c6fc85391ba1047e0118de9081636c402c87b515fa34a208ec55503d21084bd8825a80db00fc5e080f700461aac1f8806d01ee1aac5ad8de91ad205e42d880d103ee20bc41488d32a06071c2b48d8b086a047420a8b94823b05e43808dd1075202dcb818df880db154401183f108162d6c70a8de900da36c402c8b79043e1ed40f1839f1056374454485c71bf103fe2bc8d6681eb15540d682232c6d00fe07f803f01ea08940118059023a1c1c2a9411d81ea1f8408ac0231bcd03fe57180f5977a0fc408a80f701fe034407a41159c2600fc5de8023022e03a420580f701fe034411283f10ee6045408cc7952a7e373208ac2250b8e36b46fa87b503c60ea44f880af12a6618c0f440ff8046042c6f540f5a552359201fc0a700b2045c5a680f501a203dc1f8817903ee20bc46981c70f2e00fc1f88b4d01ee03d4068817903ee20bc46981c70f2e00ec10f80ae81eb03fc0118ddd022e0fc40878deb168603d44ed8058821f008c085c7e11bc903fe011830281fb078c54440f582f24a8ca1640239602159c01140ed814e2d52057c0af1841036e2f287ce81674fac4f140238c3a008c2e484230c8102965678aa10bb629f2011c61d004614d421186428047008c5aa80a5004629ba052c0d90046029407b80b301b6065c20b80650e921da4075c1af2c0244ca032c76916465a7c032817d2265036e0598419014a03dc309802325e6102c06d970900b2037e575897d105652845a240db967a2d1c5768b3500b2148c4f480b5a94220aa059c023014f2d5c3f08b58804702d456680d9016a029c20c80a525e603dc2d8817901b6037c01180b30af2304a06fc17925e60fc420587d7151620bc41480df1b7e304c0d185e081bf0fc420587d7151620ac99896a51841036e05280f702f202d4053841925e637446fc8493184d02d605a80d988464ca205ac0a5014e02d407b841925e60fc406c942b03be29f206cc5510b7a2b0c55a8a7f0c4a11640ef85d50076068c545878f297902d605a80f7083203640cb8769082e083469c81b5252e355a06cc3f10816031c6fa40b581ee05e420c83f1082602d4063d42b0406077c5fd40b580b2033c0fb882b266202d2060cbeb2da600ea05acdad0f82308a053c0a7016a37ca05bc1df034601c205ac0a7014a4bcc05a8acd2652087c70780b708161f5c30c8059019e17646e5932d2892170205bcdcb18422be46b140b5814e2b3405280a725e602d2059c17907e202ca05ac0f702f20fc402c80cf03ee20ac99888c31c2202d499694af184102d66e580f502bd02ce01180b311b220d454581f703be033c5eb40b382f2071c95e8b9509263742053c0a5014e02a66fa87e11bed029ead980a909fa029c07b9329043e02be61287e11845029e291807d07e205e4053882f160607da054d2f32b69029e0bc85bd116a20a4469945d03821e640e340a595be2eec0528b5f14ee2ec420c8904814b4bcc5d240a388a617fa044c707181501d63da83d680e729bc59f8445168901c62d88a8b02f2229a032d6d300c901be0cb820c80bf05e402f90f880db2d6c2358c2680d7276c82440698b9654ba032cb23076a2cb202fc9d52091016e2d88179114e51d2020d57713d100fe0dd80cf207e312c878403b8346077c309817927ea505a01ac1792bb2505a017c1792bf2505a011caa317d235242498d5480131c945a240038432000a003c74b1a99000e2e59504800300fc00180070002050415080228003002401f8003000e4d3c000969d082e33a2000c009007e000c003806f000209c40178325308a105c137402fa6c61c6402c9649269e01bc3c687a501064fc416a81cf0cba09bc1cb87830f56170c3b6834b005e12cc0538067186a311c34f83c70402222c47786c70d8211e433c8edf09ae4822017d75d0d15002601f8003000e000414d939b0cba0f8a003c03f0006001c017939b01b60022017c03f0006001c037969d2d1e105c05a87f8800f00fc0018035000e00fc001806f00765b2c01784152dbd00ee0018c93000f00bc003800300020e0c98f803788260c92017c03f00021a4c003800300de00bc1924007807e000c0038035853a0026479842900120e0a003c03f0006001c037842911d200241078383053e01941144007800600fc00084290012001cb6f803b0705001e21482210006083c0008083007e01bc14f87a50e8a001c07b8153005f105c9e3826e800f1e942e1876128d226141374003800600fc00382a10082008e683802f0649001e01f800300465a5c35980692d1e59d40208001082e00bc70e8c7f0812001c18e80ed016500beb4b86b500d25a3c0328d088047000c01f80690082000401780350eaa0c9418280070c5e09b406084170826) (ReplayFast.packedGroup 6 0x5e40fb882b105e01d44698bfb257a102c5f3411f9bea0ea4611411d91ca00bc21181098046017638c80e91046073c02c402f805e5c1c30d805c8117077c615402f83b22394001803f004600bc02e949700da14646058ab91bae352c0ef94a110562492035c5791a95017607b81d90006008c1f8846b181500be0118de4800700fc001805d00d600bc5ac40758f6607c202ec03f043e4ca407b800300ba0fc4709806b11ca2efc0bc8c570a32117c6e784371372178c0b1805880d701d4001805d1c26087c01180e90e32117c035805880eb000c5df405d80060452017cc5707ca050c2aa400383ce000c257803f043e4c5c4728415265203dc2a8860518ae146401183f1081606f4017805d167e2d5c3d88adf167210dc02c80d516622d140f181b280bb239462b843907ca155410a8918805f15442d8802f00ea05e404581090c4e01646de8d0300ba3632045c17900b203546e68437126a059c46a85e308c901d638c8823294e2e92017c627175200bc3d88db71b2a003c3bd81a700b2375c68584592ade5882017c6271bb234346bc8db900b2365c22c82bb0ef6069c0f188dd112e01d2001c21f082a4ca407b81d1000600bc045811d08222a840078ab3127e2ab2045c02f0006074410f803f265203dc62b851900460fc4205808b023a2acc537973b0712403208ec023005e2ae2045c21f262e4ca407b860502f2022c55c8ab3086e24d446a88d9117a20d40818a92821310dc49a88d511b222f441a810300b1022e55e8ac901162aba017c00303a2087c01f9317082a18142f5932901ee315c28c85c9004618ac1f8802f12ce04740e680d103ba003c0f084110aaa06b40ea900d023e1d0c285810902e2169c3c0826f024e10dc848908b07324192093cd47024e36320f0cb39163e05d63a7817483bb0744011803f0b92087c99480f7262e1054001802f18ae259c08e81cd01a217ac3158b570aaa06b40ea811f03d21084285850d0212169c3c0826f1b9a10dc8529081061241920e6cde5001e352c6db817d0e9e104431a8d95111a233a08ec1d1005e087c99480f7004606ec0cb817901d22bd402c402f8006074410f803f265203dc62b851900460fc420581bd01d200bc38c811d01a207340ee8555201a1084bd88389070a5cec3f78ca683bb034438c8059186e29d4851411d807e087c0118719005e03a420581d1265203dc1f8811d167e155480684212f620e143f78cae823b03a458181cc80bb12a415d805c81eb033c0ee402f804600fc074821f2652000c0de840b03a24c5c30280f707e20164067802f01ea2d5c0f4811d084236840f040f582f21c046e6402f80b2008c6cb8d0d0f6a2702001c003043e074401180e90e3201640179715157100be5678003807e315c29c821f03a2105499480f70046000c07a8197005e003c0d781ed1a964d0c59f402f807e087c994800318ae14e407a819703a2105407b8023005e2d5c0f9c17903db03a4adc402f80460fc46bc8b411a9e069c1d98b03005d000e01f8c570a72087c0e88627262e4ca407b85510c0a008c1f8840b000603a438c8059019e07b43d881cd167e2d140398b31095222dc0f8c1e311c107360bc81f7209220bc3e381cc83db37945ab8157819e15440bc941503ee572c0ab882a83cf104420641e181a60c6c84041dd863640ea0ecc0231751074601180e9043e016438c88231752073e82480d314ed07062a2971680db1d8403681c0839b234c0e341cb83be07f4415933125ca003a0e0c7610b92008c30d840680db525c7b6848b0f49000ec16800300da1d4a0ded53526de1e9207ec8c10985036e30a88bf097d01bea5088b7088901b61c484970f4900fe06d8b5f007e062407b88e500de01b407e8b552e2e1464707956d1b9605d602c810f81aa30ba07ec06d01b6008c5af803f03121aac07b822711ca01bc205871901fa043c21b805901aa1c1c5aa97170a321e5426190a31176053c469892103a5043e4728dca81fb154470a8b5b1ba236c402c8a95086e078c3da80d5036637e2036c0db16be00fc0c480f70aa2008c355806f07e201b4707956d038e17544678c21095e104460b8df301fa36aa036c0db00462d7c01f81890d5603dc472806f07e2102c03680588207035438394c92a3501b606a817900da10dc0b389350bc6078c46a8db1117a1c1c263406d82f215446e88dd31b1e1ec40f1846b2a36301441584af00d9036e011806f1bc500fe037803f1599022e02c81e302c501be011817511ca062407b810f00de172c54a80a91c261d246f38dcf01161e4435e842d020631f2037c10f16b22d7c0ba818901ee01bc1f88023021e379c35581b9144a234c4a4874900b21c1c06d8166837323946e7406f821e008c5af8175031203dc4728deb1baa2d740dc876900de35aa0dcc3f1081636d402c81b583c6059a087cb5f02ea062407b855100461aac47287730fc2043c2e59717152a042c6e685191bea10dc22c81b51aca55b4aa2842d0d7a16020dac40b1b5a01640f187b5030703540d9410f8fc22d5c5af81750312043c0c181970ed21f8407b820d1ac9060e3f0818901ee008c35588e507e2102c02c818316ad06ce28d8a89116e4bfa0c1c0d502f2060c21b8167126a178c0ef81e311aa2ffc45e84af0982146c6ce418382f215446c881e30f6a3b74a8d8c071056))))) (q (q (q (ReplayFast.packedGroup 6 0x77c0ab80d100b2043c06a87450f865cec0d98b4881a310dc2d68dfb00b22d7406a8126816b30a46008bdb182a1ecc0f1818280b700fc03a8423265203dca51851900d600bc00183f100b6040c0ab80b515aa2a5c0848a70816b01ac211932901ee01d402d843708ce034405a4103950230a45ed8c19021e251c577405b881601d4011806b08464ca4355803f01ee00bc0018c0f157e016c6cc8cb3168627a494a882b2abe35ea03ac02f037201d4011806b08464ca407b802f00060fc40818c2515a20ea46fb85c71b9d040e6078deb157e36ec6a881df0b8e15e4a298ddb0b06255a03ac03f08464ca407b8551004601ac35594a30a3200bc001840b00b201d4472853d1b7637546048d931b86035438381df014b1ecc4c4407588460164205803f265203dc2a8802300d61aaca518519005e000c4ed806d00ea2a0456a8ab71562077c38385c70f662624562407588460164036806b004600bc38c894d103e384a036c02f022901ae5df802f807e01d408e806d014a528c994851901ee040c0ef802f021a1ec4035853d00b210dc2a8861701aa043c0d9874f1aa501ae03a806d021a047401f80a5265203dc01794a30a3201ac0ba8aa0821b0fc403a811d007e029499480f7020600bc0ab81df29461464036806b021a14f402c80d5086e16b40b18b56824f231cb9d410d954a05f449a88d9106a5d4402c402f80ea040c0ef803f014a4ca407b855129460fc4036811d0c2e01ac0178ab30a7a049c3d88d471b7a05f43a7810c824f00bc6e6410d951220ac4678943028607fa081c03f014a4ca407b94a30a3201d4036811d005e000c6018c2302ea2f9a052c06b044a089c537807500da089c0358003014901b608e806b00ea00bc01f83f1081601b407b85510846528c28c810303be049c0ab810d0a7a04c402c87b1086e154430b80d5021e06cc3a2973b168904c621b85ad0aa2185c02c80d50262058eb9d87452a8237d2098cb4702622cd2086c3f100ea047401f806d01ee040c017806b0aa2108c093815729461464567810d14dd055e0ef885882631ed40d9412783be528c28c861700b20354559853d1b9a1ec438389891b79040e01f84232946146403680f7005e047403a800307e2300c0818c2300b2043c4a38aea820710dc30b817902d2235446c88bd106a308c0818bd4823b01ac03a8627007e172401183f1023a055c0938ab9044e0624a5180f70a7a15442d6846b1bca352c59f8dd702fa1d3c4b884590c6a003c09888ce824f01d40ab81df023a01ac313803f00460fc4205806d01ee1aac2a885ad02c6528c2358b3f252a37943d88ab90a7a365400781271bad058e112822708d629b2098c77b2e51049e3bd81a908b2237445796d51082255427c96ce80d701d401f83f1024e01ac06885290262077ca31882f1062234c45e816308464ca407b8c19142a251c21b9547142a130c3e38b2282c701d4035813107e2077ca318831117a049c29480d1022e00bc01f802300da03dc21b8c19016a130c1128c37197904c6093806b00ea034408b802f08464ca407b8437000600fc01181bd0e3203a48519553184501ae0938075007e172401183f108464ca407b85ad00b6055c0b1806b03be2d046a789710262514a0b1c07502ae049c01f8423265203dc02d80230d56045c205871901d2058c59f929500b2033c6ca800f20921f1cb1d41639682365c02c929513d204c60988d7882af000c0118c0a824f01d4017803f0b920fc40ab932901ee04740688163024e504c3a2931b16724f6c1c4897082c700bc0018c0282af01d4017800307e2089408e8c0303be518c41593312b562ce2093c6170395047601780231b6d043601f932901ee01d402c8109928e043a05ad329007e008c0de879c80b7000c01f85c900460fc403e8179016e303402d8bf7081638d45f181f7260a4af202dc0b703c6016c49b81a70e8a504c5f74075804600bc03a8ba9016a00fc99480f7086e008c0de8719104646da05ac02f174901d603a822714ed01d60ec8423022e0422017c02f016a043408e80750f6200fc99480f70aa2008c35585c72946239400185c907e229f455c8ac114de077cc288a89024e05c441588cf12862a840ff874f02871f3c25e856c80eb02d403a411d816a00bc472822514dd043605a88e514ed02d608680b501a2108c2e3811d0f621864017803f07e2050c1d481cb168a103c94a4143807e4ca407b85c72946186400185c907e23044575812717ce1d3c02c9553117e111205ac03f0846528c28c85c7021a047430c802f0006008c1f88c0b167e375c0ef985102e202d40fd411d821a000c01183f1023a171c08f8de4823b00bc1128b56821b00bc0ec811d007e4ca42e394a311ca000c2e48adf16c22ec4048985101e6049c447810d11ca008c38c80e910461cec02c4127b0a20e243d287a7092e542208ec02f044a2b7a017c143005e108c99480f70b620474472800314fa049c0ef894b1541050e017807591ca2b3a017c11d007e108c99480f702f2171c01786170c4e000c2e483f101a207dc41788d3038e1d14a09814303963044254807482870474211932901ee00bc0dd88e50046050c0cb81f28287108c99480f70b8e00bc08e861711ca008c1f8840b01d21c640ab8058824f000c4728a7d023a00fc1f8806d08d603da03ac3f10aa2) (ReplayFast.packedGroup 6 0x36ac3d98d2927aa1064610405f8816000c6d187b30006348c20c93d5183900be60e93d51a45001e02c80070006032a003c02f159a001c017840b0006381c5bd8daa805f000c1828007081600bc02d852b12be36b202dc0031c1100be00384b30e320354074870715ca4252011c61f0ec5001e02c8423000e000c0658003060a000c20583f1019e008c6d68e0912be078c30685250a5a07f46fa8dcd1062541c431802f1a55008e067840b07e2186401187e71b56257c4f485250a5a20c46f98dcb10c6541c694802f812e0aec18d800505fd008e30c80030816368c703820313d203dc4178b8f10523724ad38ada800f2764001c003000e104c2064007800e008c2e48003170e104ca2a8387005e322c45185ef01d2544c2108097135500be01180070b92000c5c3805f01d251541c3875b0886104c3bf84190c5600bc3fa8423262e528c02d85ef0a8e1084a89872d012e1fbc4e9405f800e17240019455070e110ca3e84130efe089c47281a5294617ac2f78421082e544c9d3809714d62a6202dc00700064c5c2f795130842008c07485c928aa0e1ca3e80ff0d96016498987ee805f105c0014007805e01b40c480f711ca000c20c802307e2016c20b800700be018454a804b0aa230846b1956d1b96003c6f9862902fa16b450a81a908b2120446795af11b5018602f8003005e01b40c480f70832049202fc3f10046000c017806d00b6001c20b818901ee239420c805f152a0184ab6800f184637340358df480c301b402f97170a32000c1f88023005e016c003818901ee239420c80590e92043c06d8d4703be23f202fc3f1000600bc036805b082e06243b480f70832065c02f8065041a030202fc02f0312065c001841701ee1d2407540079bc6105c0c480f711ca106406880612e1e001c6348d4f1af20efc29740078d56001c6a5800f02fa0ed449d405b805e01b40c480f711ca089c00184190046102c03a80a500be2a54b8b851900b2383c06a87d701ee15443558707016a016c6d5405f80b2040c02c80d50e32017c5aa40a580ea102c017806d031203dc01186ab11ca000c20c83f101b22a54b8b84170a320184007877500b2036c05281df1a560e8c63d40a58e92154406a80db0e0e043c0ef8d8d014a36f206cc18901ee1aac472841900b203645ab8c2302ae373206cc7490e0e03642ea8bfb036a300a06cc749166204dc59c40c788d62cf203ac0231bc601b40c480f70aa223940018419004616bc03a8a95082e302c6f28db71bae003c314874908b21dd40d488db1272233c3cf942f025e319203ac02f00da062407b80030832008c1f88c0b167e27ac6f2407383be15e40fe95771a8501b603a8073005e01b49388225004603a402c80d50ed255b482540758046378c039800300da00bc93880f70832008c2d78d4b181615e46f2407380da08942e586450a3200bc93880f700461c6407480730a721e5403a80c700b21c6406a80d902071c1c70740d981d2428c21b894d1565031e02c80c7159e036455940db9806308c06cc749021d031e06a894d20861c1c21b8dcc80eb000c2058419004601646058de5157236544c08d0a80e7008c01780e90e3201b4112800308320fc402c807314f2378c824870700ea308a05acc27182602945fe407380da089401185cb0c8a151c02c802f01d21c64001841907e201cc06a80b50e0e047c56740b5a12a1e6c3cb90a92156125cba9407380da008c02c840b0006105c017927101ee10646058de51b2a003c3a4963a80db03640018419005e0fc407b806d0ed2065c20b807308d62c7c5a780eb16a901ce0cb8769172a2bac05a8c2717d24d0c5f9406d805e03dc1f880c700e603fc036846b01b501b6011802f01d21c6402c80d5186e42545378b3916aa2d5c3cb806c81ff108c2e34073800610640398aeb01b700bc20580f7000610646108c2304062fea039c02f03be031c01180e907e2036c07f8cbd2e3620c445e807316ad03fe38c805901aa30dc82440db805e03dc1f8846a818f102c01780f70046000c20c83f1167e37940638de2816b1e340bc80b517c244ca068c5af01b6034458d85791681036e3c68be3016a2b9a068c1df28c250ac6a740b58376157c0b640759bf20ea4569406d8a52043a003cddd0e92001a035c775035210b2017c02f081a104c001405d8a3e2ec202dcdf3027e372a01fc4370c1e054a017c4230006008c02d802f0b924c5ca518b870bde544c20588a328aa025c411838707122b7cb61814f02b226aa017c42300b656b4994802f03b2000c01183f1081603dc38c8823177a00fc29e8645082e163c25882cd17762a5456f8b7f173e003c5c583bb0576498201fc03f0e922e945d88b9f086e12a428d87b301b5016e011842300ba076201fcba1174e04fc5d9402f96c21064001c02307e200fc001802f00d6108ca5193290a3203dc355807500b601b405a81df02ae034429e8e131bee10dc2a884a916b25cec3a28a15119e235454488bd102903460358023000600bc211807500b601b499480f7016a03442d680fe81a3077c56a8ac71ad502d6011803f000600bc035842300ea016c036932901ee528c28c8c2917da1d3c0878bda80db4ca407b85ad181e37ac2bc8d5080b701d401f8423265203dc2a8802300d61aaca518519005e000c1f8840b00b614f40368437016a)) (q (ReplayFast.packedGroup 6 0x2b82097c0072c3500e622880388253001c0c3403f8a3600fa05cc13d0171049e00389fc824b0a84672411f8efa1d6208ec007072104560038394821f001c1c7410d800e1032084c0071489040e00382588203001c92440ff800e072207dc003034103d61d2819281d73fd40eb40db800e218206cc0071195034600389688197001cab340c7800e490a05ac34b0699029613f84a280eb36bc3f28daa80d701ac02c40718a06542c6e695071bc901b636b84b880d71044003800100cb100c1fb8dac80c32ddc709404187ee000201dc51d01f500d611b8004800f000c01a8e090076001c00180351c1500ee0038003064a000c01a803b00822d44205800700da107a020c003176e18642058da3183a079466283f108d656ac49e87e101ee20e40b88e07105a4bdcc108de08077000c01a803b000e102c6d18cc5176e0c9452a8a57201a5d2c0b88065159500ee001803516a200d40018007064a000c5db8cc50816368c3d883f100c2348c57e96210082378201ac00700060c9401a80071c2600ec50180f70c0e16ac2a8806d00d6102c01a8623177a36b4611800f03c61ed43bd92e1035220cc398883912c613d422b88df0a3204a46fa406b800e000c192803b07ca17440d68217006a01645de8a6114be04040f48421159e254407a403b8006001c1928007006a384c2058dad0f6a2ef43068b5700b20fc40308d2b03c62bf4b108de5112a306c9ec40358fc600ec003803500d62d64036c1b1010e0e2421193e280d700ec0038bbf006a1e0c2058daf03c6182c1f88061282638fc2e68e031b9e0b0c417882d11a623dc0b4949308e202dc20a8c248077001c01d840b00b71f8c6d7403b806a1f8c003800307e20164491800f007630940d494fb00be265441c963b0b3e05c4416874516f2510c6f38c1b16b208849f1403b800e299453180031246016402d803a80cb2dd40f4405b800e000c491805907e2016c030c7450ec23a1c07b405b83c61ecc0ce8afd3032379c020c895183617a201dcb59201a5d2c0b881e916ea2b4201ac00700060c92003c003081600d46d18035000e000c20c841700b22edc00180751c12000c035805f1595001e00180070816010472c8035070e0e2420b841914ce512c2628f4d082e5abc500877f00064e9c655842100b201b469140358082001c50180f70c0e105c20c840b006a00ec02c8b9f17f636b40ef800f155a4b947de85d88077105c20c803b00b22ef41f887b31716003c5b98b608077001c0208f4d1cb20e241c38a0301ee00d402d8745082e106401d405b884e6134196403b88160fc421193e3033e078c303803b00b2308c1038839105a07f40648a2d12060bb201dc1e30c0e0164007963b17ba29f45899818806b001c0208e59070e0e245008f4d0efe1744533944b0e3a4e9cc228cab016a0162017d1252526159494c4007882e00bc003840b014a10645988fb701ee102c1f8803518be2e8c6b7803b17fd00d67db80f70816000c1f8832f173e003c01d8bfa805f105c01a80a50832001c7db80f700b6000c1f8802f16a62ca458a8ae90f662dca017c0071f6e03dc00183f1005e360c63b8bb90076307a017c0071f6e03dc02d80030f6600ba02dc00300ca2c2a01ac4170832029401a8b5707e2034402c4035800e3edc07b840b07e200d403080cb00e21734a2a87450baa2ef201ac003065e016400781a7076e00d402d4071977a07940d180c7010201c2065c46b16e1018600183f117ea121c5b181a7076e078c03040c1812e245201dc3b70075029620b80a5000e03043d283870ebe1dfc3d5858b00b2032c21084e6819718bca8989150bde180457f80b48183001c7db80f700060fc420c80c11362265c235897e8183001c36986cd0d76016420580030196544c4ff8097000603045a840cb94ae5012052c0071f6e03dc20583f1019602943d2874508322cc45fd85d5173d029606580071f6e03dc303840b07e2106405289a9131a5d544ba40a58816001c06584190da61b3435d8fb701ee16ac02c80a51662025c4ff80c08197001c7db80f700b20fc420c80db01961e943a280d907e203ac7438bbc81d70fc4743805b96c2016c5c540db8832001c7db80f700b20fc41c9874501b603444c140db81b626dc2ea899e81b71ecc4d9899b27aa27e2065c419000e01641f880cb01b32d5c068c7b3001e2c5c5b98aea8197102c7db80f70b561b3436980a5012e27fc35d80590183108c05a896d000a0e14b6240b5884610844ac40a58b52144428c89b5001e1ddc4ce402f805e2eda032c00307e22f4c2358b7c80c3505c9f982c28047063c011404180b201947078065177a01940308417000e010411080a500ca0fc4695800f25ca06a441d899510fa05c42d1951518f101062058065014a105c030860d1b5a2b3c020800e814b000c704806580ca102c6d5806507e2105c3d9800f1a52106415d8849184101d60018c1c80cb1f9c032800308323072036c2bb063250e49258275243101ae553898119cd019603287e70816000c6d140658f66000c1f88755082e2dcc007405faaee25f202dc1e5290a02aa003c007177a001c5dd87e700062eda003c059000e2d5c003855900062d42003c00700be016c030c4191845016e211805b1c1e108420b95ab104a27bc41d8519019220a400795a502c1017e02f87e70816) (q (ReplayFast.packedGroup 6 0x544c2be800f0e3e03aa091c023011600f43f183fb0c1a18cc091816390be05c40b7819c8247022c01186331b9e03c619a819c81d711041058d5314161cb2045c01d17f6007461181a70046007404587e718420fec3198001007a00744e7811f022e26cc4da81a50096105ca8987433096108c5ee872d0222266460840cd882e158a011c63301e200f406685c50c662bcc011818f01d60c12066c1a7011603346d680cd01b2048620b971f0c1a550c41c882d1aca50dc5ab40f1821a01cc0b440d98c1a5de419d9776819b033459885db1a85033631983fb034102d620b832481170074611808b000e00745fd817f082e0332045c01d0c6600041fd8bfa80e7067c00040719ce60fcc415816f266253ec676403d81b203dc2d5807302fa00f405a81df1252022c20980f12eee103c03840f183be16ac30681a30246245ca08852502c637946e697732e6a52ba06cc0b5011601cc1a580f701e203643a681071d96105c0d640d981ee00f4039808b01e21d142d580d90ba25154a09807081e316ac2cd40d9816a022c07b807302fa036420b971f143226541f98b3481b32864bbb40b582da022e03980f70b5600743a785792c0a06bc5fd40738116059c039408b80e6104c05a808b007a03dc2d580d900e300743198c23064a0674078800f28e61ddc41e93310a3214b4292886511ea3734bb9807108ba1c7c18a8b0f0ff103662078072816b01cc209808b000e01cc01e80f70c66060c00087e3064a1f242e8840f001e34b431983250b5603c4a3987770c1220e441e852d0a4a379c36488651b9e5dcca83952b0e3e10d418a93590dae1fe2039c0d91aca0364045803d01ee16ac00e860d0c665de40b08be71a86012c2e88e5914023d343bf84170e86077c1fd8ff92912003c0008073134e06a421184212bf602d206cc0d900b218cc0208dac81b318cc0038001003a1f8c1fd8bfb01b20484083803d01ee16ac5138a29001e1ddcb2d852d1b365bec6c641218fc618cc003800107f636ba06cc4171b5d022e06c808b03be00f407b85ab0242068c091941128e2058e0bc8839107620b441488fe8243104cbba408b81b200f407b85ab0c1a058c0d8931b0246504404587c91ac9022e0bc80b70242022a0d8c163163d05a60868059026e01046a24163800e0364319803d01ee077c09b8059019e010459a89f52b55048e47c882911ee20b447a933103be05e40d194af309e4dfa06cc1b1003a2f9c00e8bfb0246308a01ec03d08260364319859e81b300f420980f70366036400e817f036a05a407b817d0b56003c0d48e67132a0d641b2836f02c505a600e817f03be153c709801d02fe18cc1928169001d06d6207803c8367036401e816788265de20b1c221231e451cba190f081b3036401e841302cd036601e84130c66167c01e8413000e03dc2d585510c1a06cc0ef840f036a06e421c82210ba20614214808d0656099c00781a925c2258c41c85190d92058c06c802d1c2606ecb99873083771cdc319819d083a5dca0dcc03d01ee104c0d981b5081e003c709841302d316ac0d489630a324b9441d882910721b242a887310c665ddc0bc887902d2070c3fc843508d201e49bb8dcc836b001c3198136836700f40d8c01d035f104c0bf41a58fc6309206cc2390466036201ec03d020e00f40a181a7082e03dc2d581a51a86003c50c81a91662399c3a28e58834b00f400e8bfa833f0ff402c403d8286069c20b80f7003a003c01e81ad17ce0dd4610403d8286069c0258417001e00f407b85ab1cb228047a687451ff20694a7d960510722a84364822112c2067a0d2c03d028639643a281a7082e03dc2d5801d0c1a2f9cc2581a502fa22441ea41ad82c2003c0be83f323b106960d381a4807b050c0d3841701ee00f40d7800f035a53ec0d4883b132a20a41f98d6314222c7a01ec1a70286105c3e880f70f1a00f20d6c01d17ce21bc575403d801e06bc0f185ab019a53ec0d48777132a0fec01e40cd803a2f9c0668aea834f05d40038633026e36b201ec83b105220e4364882d0b562d5c3f4817926fe071c0b481c312b6570c01e868108e25522075c00708720884533825301d5069600e863317d60fcc0d0c10d0001067ebf181d2830f0da4873414382ea050a0c1c01d02ff30943f18c2282eb18cc020805882db007461141638cc2199c3998510821f08e4119810e820f36ac3f38dac803b106400e40f58762003a03fc60d0a5a01fc48b406b8692032a00ec06b0822085c0d68633020e045c00e8421128a016400080cf07ee01d41f28a3112a257fa00ec633064a01ac10b801d085206b49848107082a10448068171000e1834007977901ea245c47b882d1ce6050a07acd8d089a373200ec01d02cd02d68c0858722b10076083841500d6104410b81ad0ba207a40b1801d001e02d431994650ff102d621080b52ef100760358217020e045c003832d08510046008801d01e9041e08381678c660c920b1c6312d3a084ca52410780d60f9420a8217035a18cc2cf8827020e06743fc967502c65de4afa800e82c71044003974b0002016409b83f71455058631b8d648083043402041538aae1a0a035c41908221054bba806b001e5de443781439b5e1f8c6d6413f819e100c0fb4123800e18cc091413782fe0002091c3fb000101ae319806a817702ec0914131809e) (ReplayFast.packedGroup 6 0x2c7c0d180f11542044c30d80391a8e5c1c9798d530fa6352a01cc11300f635740778171270a38e434a84351726525c28c85bf0c36068402c81df01ce2c7c0788aa1019e068c00184670b7601f408b8d5326ce352c074803901f630cc7ce831705f203f409a411781e604b4b5240ef972601640ef80e7163e03c455080ef12fa3592077c1a300f63574415882f266220a4102954d0bc203bc6a992fb1a8d044e5c9805903be039c58f80f11542033c6ac80470c26067a078cb9300b201ec6ae8189044e23946ac80472b52351c2d88d4b086e035449640e783be01640698d6700f635741128c8b300649c45808d650e32181428c8d591a961c1c3d8855101aa25344c48aa1152a354a069c07b1aba039c55080591726034c1128b011aca1c6461c8d4a81a7039c55080591726033c03d8d5d082e012c20c8be701a6358c001862b163e58043ab80f70b7e2f3484784031ac9039e073841917cd039e03d8d5d11ca351c0c48d59044e56a46a5805901a6358c2098d4300f635745c980d507ee11ac58f8a951aca2e6c6a940d380f635740698aa11726016420984191146350c5f38cd91aca2c7c3d993d481a72e4c02c84130832033c6a18be719b2577c6b240b38ca6578a03dc1671a8601643198041172500ae00c82372ae50046110832b14ce0264008802b167609bc329978280370bdc8f040118032006c008402b856a5e141574027825e04a4c1e82528043068c9798ba50b7613f42ee8bbb0ee21724059401f8966034c383871901d2427200cca61038e1f9c52b801901e201ec2178667004e196400185bf140a38e47b694970c364d9c21e838b0a7a1c4c22381bc8033008400f801912de051402c866b01e219643b286670e36290cbed80d31f2a42aa00cc145003e04e4001866b01e219643b2807b003200ac29e8a950a02089c4d08113032a1874a598116803f051407381c9147e04e415f8419003d072609c86670cb2072438a89c88397159c07141c981e21cbc52040e78cb212cc33387130272000c33580f10eca01ec00c84330862009c02c8f8f25aa0b4493982d905ca4a64855961501cd071e0788a5c828b03c42398a5c8273295c53080f10fce297200fc07b0cd610c432c876f003e4c52078c0f1028a2572078c0212c1a199c32c871701e20064013841305a2071c19581ca804303c403d842f0cce198432c85370226144439984130e2a13ac09c8020828b01ec2e4936701e201ec3338659000614f42e486ff02261444389877f152a528c20d8139028a59844f240f18cb2199c38a81cd0cb2199c01382d10032038c12b8007039203c44e88059041e2fc20e6c667004e0b4432c87150032009c0718059038e06f421386888397094c3338659021a1c6c0de41c9804e104c166801901c6199c32c8715038e1094010c059004200ac01380191dfe199c32c89fb0e2a259451441c780b2006432c89e50fde001c12b41bd8cce009c16889ac8377137c9ca40238826008a0dcc413021906d617390be836706cc17c82f7209106ce81a82fd22a1061e0c390f083630b64812856520e106be17882e522221594927416fa09e41b4147907480e301c45de841702dd06b61fc8b9e82df18cc038816e834f61143438960834b47ecb5b8a3281b30e0406c41a1a90e246a056cd3d2bfe02b20cfc1df29e656aa0b6c6e30bda05b20b0c001064a25dc20981608013002458b401f803e28ec2c4418f951a4b020b0c03b02c106363c987aa83071d847d287a50f022aea0bec7810b9a5e020bad5b3159905be5df87e3176d058e001842880eb01d40b1416d8a8a0d5ca9641699296113ca2941639b5236920b0c1611b4e0fcc6b0416188020fec6a041218a261454230884e822f43ec8da81f5209503c651d89d081d7313c6b1408b822a022c08e40d986fe2f2c2bd408b86fe1eb2038c40f007705d401d405b800e000201dc1070047007402d8c2303be016c0a1803d1f6e012ca89877f004601c4500811f1bca297c5308d2b0e5a00ec6fa407180e2016c01e81431f6e0482038cdad00b700f40a18fb70096105ca8985c30046016ca2a811f0eba01c43d981e30e3e007430686233096302c4da89b307aa1cb444988971822232425494fd0b0a179a038c143007a3edc02585c300b6008ca2a875d023e105ca89871f001e0fd4a7d8a0b19b2352c506883d0e5a23249718d5280b7050c011801d17f6077c01e8fb70096544c38f84171b2a28a40078d4319ee4b842ed883d1662232450092e301b1008e0118071020d008e00e803d034e01c402d80230116012ca89871f0416187c317857d139e03660259513144e366c08f872c80b701c402d8dac819b068c1dc405b80b601c603880cd0116069c011803d0c1a03c40b0841707e6003c7f894fb03524cc44ca88f502e22e02038c03d139e170c066808b034e008c08b861f003a183431980d9031a047c078862f0096105c7a695130afa1d0c38f820b01d60fcc038800102e2108c42f857f1136074c1558123a28a0d448a340f1834e5de41f9803d0116008c306863302c6033404580230c6603c46e640d9834e03340458023007a183406c84172e3e550c99888f5122e35941f980712f1605c4bb440eb941e579a066c08b034e03ac3d98633064a033431b40eb8046069c045803d139e1ecc30f801d023e048c317804b082e)))) (q (q (ReplayFast.packedGroup 6 0x13404180690032016429382f705be028c0708055008a4fe437a8f9f051a41b2034c0190106016401b80410442174404681d3291e09c413381db0356542404a81350a4e013405180e100d20b9404d86f505aa4fe407d40a38cb65c9a04dcfd523920a048ed408380b200dc02082210ba202340e9948f04e2099c0ed81ab2a12025409a85270e320136051809b009a020c17e920323aa0a047ee40a385f2028c7fd82751fc9028e14682772465026e00c80a3016a0a04901812305ce026c8ed40b58032475417e82e700d2026c8e440a380323f7417e82e700d23f5404dc2372b4102565848340810701a417c8fa9051a4252034cf9d209a0a0482a4041806e04d406882710442010404180ff010e01a404485cb03825294555408980b20004192897708260fdc07340878b1616640ed408381061c64b1c80868107020c043c13502c1020e020813501a2088402c971702aa021a020c13504e2088402c8041009e10e4af8824f17e1010604a8271006e04d4068822100b2094c32a86930d2e54240348cc101060554b8b811b12ee0104073406980d202d2041c083031e022404d92bf21260bf4959409ba64a0a147fd4089a4624c94919408381120a641408082811302241418fc0812b034413898350d1a10e41294089a02a400c17e82e71f4e55ac7f54083a476491417e82e720ce55ac90e4055851e09e4830404584e2426c82d909305be09d40b785f320cd00de0688159029a04d4138822100b25c5c0228055010e2fc401b854880ab09c404d80450dc203441108c73308a5a5c36c404581a20564b8b8141012a026c0a6813500b228c4044808300aa1c5ca7b935b0de614540228ede80ab034409a809b012a0564b8b8089034e034409a809b012a0564b8b80890ba208840a0814d04e21e943d585a52a4a15cc02a81eb0c3e4cbc07140558ba21eac2ce85970106025404d80550bda028a02ac0190f4a026c2e887ab2a4a15cc04184e90e2a063433486f5030a0152044ca31028205640a68059134600040628d1d0242022402280f509da04e430f812c8113022417c82fd20b104e60ac814d01ea13b430f962c826b1084068412daa421e9207ac14d0a850346110842904e2034402c8051021a103c20983db01e203d44104129834a0162091c2f905fa415208dd45b006d041e083811b06ce26ea08dd1a906e6451a089c1130afe048a089d0ef21e20d3c8734107830e43ea07dc5d10f5103967a194811d45038e2ab984526c61a3caed856f01ca2bfa028c421020e043407d9363000e038cbbf85c30026187c0d0810901061c5437a86f10dde023c001840f07ba08bc0ce94331c5e389c02896df0ff1041e0719363000e5dfc07d80830e2a1bd421084230b86001c009861f034225ca072c59d0e39038e07d8083011e000c0ce811301f6510c3d280830e2a1bbc04780f10026016400380030236038c2b589332ba260d441b93c119e2248c60d88e705b60392071c0fb01061c5437a86f1011e03c408683a101fa004c00381070b2e0f7402c84e50842038a08dc3d90219044e07d80fd01061c5437a86f1011e03c4009800b021a0f7427283d900b224c421083a101c5041e71f945b032d03f62c6899081f7000c08340ef853638a2047c019308a1c5433486ef0b51022690a82f7214d021e0d98a4a802b022461140138026108c086805907b60012009c019084603bc38c80070052000c04388fb2542285c00980150092023c07d8413025103ee07780872542001c41f80f90e324cec2108059124e03f2043c11b0226108c07c800701de1c6400180fb266e105c1928933010e04a6b618cf08237044c07c871907b203ea089c01901de001c0148003275626f496e86570f5e041e01b810c81fb2474083835101f903ee07d8113253e0d7c961411381f60dac1a892ac820f49e484682db24b503f6495911881f744f48958353226103be07780f9821a001c00181671ab903c6003800319dd03be086841300b203e411e8421021a000c07880fb0442103c07740fb92460164074886d0b3d03c602c8719084203e4001892301e233c41de823d2406213461b8889108903e608683db000604340dc87f908421c64003802900b21fbc07480f10023103c00840f188421c6402c87ef0006248c003940305ae05dc67840ef81ea451a073c1071b450396886830f224d038e1ae890081a735b40678c5a808f03944d64035846e08cc1c140299416039c06980470cd208cc0148017004a08d4331865b0472108cbe6810d082603bc071897b0fee064c45089f90e2a1ccc01a877881df08cc02c8669046e196c38a87ee81cf039c069804700b203bc07880470006039c08d8419082626941fa89c281e319a411b8233046a196c11c823d07623b64410878b118a47a4770871b06620c6411789e081df19b433482330cc6196c4e580f91919039e023800f081e0432069c421008d00d601a8058808f00e4023805900020ffc1fe899e808f00e433682330cb608e40238425176a0d52023c0590cd208dc1198017004a196cacf8a3303961c6a01cc03917ce01ec6ae821f265201ec6ae803917ce087c02c8d6501a62c7c03d8d5d00062e4c0cb8047080643ca069c03917ce01ec6ae800317262c042aa8059082235946a597b10e321c1c201955724d500e60698d6700f635745c981df01ce) (q (ReplayFast.packedGroup 6 0x1fe4036832b00c237340ae8521020a5dca010c5c30ec2022c08e81150dae036200fc7e51c1d0056004801d007a01c4007863300b20004003801300f605fc00a87f9076208f400f857510be1d140b8837708b5007e0048633000200543fc801d02fe077c003807b00e2003c02c801f1c26373c2d9807f28762b440088b58803f00243198001002a1fe400e817f000e01ec30680590fc63734bc5807f19e200442cf4015801218cc00e800102fe077c003807b0c1a01c4007805925c220e4bc58fe9105a33c40b8881714ce167a004c05b00120134074802100de007c03e800300b2034c02e9041043e1c6484e801503be068c032897d0e0e1f1c40f882b105e042c85085d5266220a46f180f72a9a186c3b08dd72e0e00e40668db680cb077c6f28a7b28c6003c41593310156103c6d6405d80420024026806f003e01f402c80d307fa100c01c80650102017420880ae80bb01640108403009a0024069806f003e01f41fe803900ca02047078de500ba02a403980f7140e4c6a039c61b2e0e01cc57b80a68103379430b80590822308c02e80811bea03dc30d81830ec25c1c9f2408182f2067a03ec00900b201f42018ace80fb03a402c80d300062ae438c981b159d01be074805901a6000c38c806f15726074567406fa4e20894c0180e900b2034c03784031bca01f429c808080df0894037408180b2100c0328df508220174611407d81ee0894074805901a601f4201811880fb03a4069806f8006410200fc009009a01640108003167e29bc5ab8403003d01762c984ff075203cc40882f328890136580804d01da0134979802100b20174067806f03be068c03e80f702f24c6c3ab937f0f2e020203ed2f30b7e525c9b385190122372c6f9807d022d024605484fd2b6902064178b211b9501be02c802100ba033c0268b010012000c057821f265203dc208817900ca43cc625904080bb01340048174809b2c04010800900b253c410f805d14de29f40268acf0c32100c49e405d8c3a52c428c94f1043e1fc49798b01004201745ab802116024bcc3f894f1043e1874a58851900ba01346e68c23092637d202ec0590c32100c06f804d00ba300c2418dbc80bb016420180cf00fa013409f8b6710560c6c99895ab17b901360bb8081007100860048a7716be0134a7887f11602087c5d88adf00422d82026c00916be2ef453b805900062ea438c80d301d2208c00f83ff0f9200e4855876101ee01347668ba4809b2d7c02c8009177a000c53b8ba9003e0ffc01c871901d2034c41187c921560fe45cf899b02fa013402e8adf044a600c0c2809130a2062c52382cb00590176004805901a62d7c411871901d22ef40018a771752007c1ff8039212a1f2485587610ebe0fe45cf9049043e2d840378639081e429c007805d076e4e4436b8b6e80df0164a5897070a3201bc5d84021804203cc475407396ae01f46e6405b80b600e404d8bb7021a01ca02dce0900b2026c6d183f900b5026e04d80a7881e003a04dcbb700b238242018d230136104c2088e0b183a1ec40ef8833026e03c4392801307ba0f7c0b48df102a637f204dce09021a04da04cc14d27ad020e59983f916b501d602c800100ea0fdc77a402f810600bc17882f3214642ac2b29030811b27b4046899302760b6c88b856524c900be01782fd145d02360d781b1145d020e4c9813b05ea44d4963856525a900fe37d803e810305c40bc92f701ed006600c814680d3006406e4061803207ba02ac0190da9013600c93e6808b0064a02404180321efa01fc0190cdd00b600c802c8013004401b832b007e01144728041001201540268dbd1bee31ac04080611be61f846fa4061844e000c02c94a329e205540ac8dd701aa3e8a026c055002200dc0228041001223941958227000601640308dcf18fa020402694a329e205647098719103e4012030c055007e062407b8011006e0114020800911ca0cac3928d031886020405b815f17b901560208045007e01642018060809b00fc0c480f7002200dc0228041001205e4472832b009a1c946e78c7d1c221af42b388091bcd01366818d2918861af42b388091a1500260048b588083239401b80450e6e00fc0c480f7044e004402c804d0806015419580590806089c3708c7b008246fa02ad4f11b9a2d5c6fa8de502f21202026c0450e6e000c11391b2808b00dc1958189044e14f4a51804528fe05b2022c227095e00fc0c480f7002201640268045184a2d647098dcf1bce100c0ab4045806e089c29e8189009a528c19584af007e03dc008805900aa01a402280d5021501a63098e0f16aa3084201975480ab4c9c57d8c7b178a100c2ea4045814e0f0c3f08044807f089c01f853d29462d7a01fc56711ca2efc0c480f710462e2c5d28ba917621c9401f404d8c7e28f49b480d6808b1d5c61140419c1e1af46e64037844e058a008c221006e0cac008810d0851004601b809906565f341108429000e004201bc037008a2dbcb1c8719000613c4b8b81550081011602280370ff1011601b8221008a004c38c84190826105c40d88e50312322c0b180f72e2e2a542f781590f9605543ef81d300821c7c0b88b6b16d212045b64045882658e401b8294808358e4195803700b231ecc0f8c64806f088402c8271026a00dc02085d1291e02340ed950903a6099c0d580950a4e) (ReplayFast.packedGroup 6 0xa7401580a500aa027c1bc405580aa0b0479e405585e20bf47a340438026001c019838b00a6155c2ae85970b321a341299381032a4c241128088808300cc0298013000e014411985950b16010406c806d2ed602f404d813d029e0184250829f2d69010601985950b16019c02082a918e61282020c03300ce004c1bf838b000e08cc2ad80411ee23df479e8f5108561a0439e80732d5a010c02a829f1c6e3de43728f030ac202c2039c5950b160ce2020c03300a216542c580410942126c15e814f2ed62872020c03300ce004c1bf800700a208cc2fd85f90b2a165c2cc858b2d5a515c021829f093a4ce4039800b07de0b6479a8f4b1dee07e474283d30626337a019c013000e01442ca858b0082128402c8033019a3a2c0674033812201640198013000e014404e8e5f014e0bf400593391e8d02762c585950082127425082a901220164028809d0659034e17382e51ce1027638c815b1d9e0bf472a409180b2004c2cc80412616162c2ca849d0066001c0288f3d0122056c7624041802602741c0803301a631cc79a80071e7a1a5c02882330bf616542cb85992d565ab414e8ef7075e07e4a7b8f4b0d720de4020800b07a60c3c66f40d38066027434b8013000e01646b98f3d1e8e01b417e80cd1cbd027ea7b86b88067004c019831700a2034c066809f26720dec73840d380260c5c069409d81ae027406cc0510b2a162c74584a1029a03a206bc09d019a004c069c00700a20164067c71900d903360289300813b02740288718813f001c095409d8026001c017c02f00b101267388f7503ea3ab201ece690f9a39da017c03d05de059401782fd1ced00f62ab80f6805f0bbc0b282fd1ca2159473640138aae027404f823f0026012402c95992b2a00f407c802e807b00f406780cd1ca20dac73b40d181a200e2009c01300b2162c2ca84a10d1a08fc04f809d00a2156c2ab8251014e1b5c005876b267200be01780f681a3034475883631edd03461b283711d49004e0288012819f00f4756836b1f2d033638182f5007a3a8c1b58f4e8157394473b835f1cc5027e2ca858b249260d4250409d80a216542c5939f2aaa1a34250809d01d1014611985570aba16542c580590156014402795d1107e4e7caaa868d0942024c924809f005a066405e800b01ee059416e80e480a302ac02c85f70b2a17ac2c584ef2b2a0124250983500a2033a055c059013614fc2fb85950bd6162c00380ab019a13bc06884a118e6033a068c007046617e42ab85970b325ab402180cf055255c400080f70fbe002c17283e31ca25b4449193c102f233c2067c0a7068d033600380590136150426f80cd2d6a0aa406740cd8136137c055800700b214fc2a084670b2a162c25080cd019f1c2c03640cd800e0d2c2cb858b2db61eac00080cd05ce052400540cd9f063e5c11d8ead0f92287a055c00700b2026c2a085570aba16542c58053032a02ac06684df00da3a2c250809f06590336055800b06fe016495080070bee16542f5858b09de029c3498c7300de1282055c55d00a6155c0ca809b0a8217dc2ca85eb0b161c2c277806706f2027c36784a0814b39dc7368e651cbe396c7378e4f0d021e6405240a7814e39a416c8e5e814f0b9416d8f3c813716542c5849d2d5a126a02bc557049a015c029824901ee522405b408185521eaa006c4250b1617ac006863d0102000475a82df2d82002a040c0f90212040c21381068037006c088808101364cb45e8879b187d020608880810f364cb405382e50199020604082e50155033617b90be8193002c1728e54818b1f74bb640c381865cbca458115093e03aa061c34b06aa4c3446b40ad815a0162040c081211d001600296c281732fc402c40b79d923a6c2b28ed4816b3d9c1418f0c80c316642ca855d00c102be8618c9d05f206d4861409b8186029a033c6930681017602e80588037019c00d82e5013502ae8ed906d05ee497a054c62b0aae186c03e40a7a036406416f901e81370b7c82d409181d239a45868a688117022c83682e72129022e04582e70f3642a2045c79b20e9020683682df20a901fe38c80e914d230dc84e407d818a5e949e582cc8037006c83a407b8ac2099203cc34b0c75008611b802080e7013c05c4071824e00a2037c10f01b50066003801880db002c03682d905ce3d1a036cf3d05ba3dd2032c9e52aea28da030c0770059017e96f957480bb000c4fb405b999e016c8ed82f924c1016e16f82e7240500fe2fc85f7007e0f2c7b9404d9eb20d4475640459c32386c301403f9f1a3e2c301403d9cca21ec7b3402388260022010c6a7007d007e0228602803b016400380052ad61954aaa805901f2001408983e12d6d00561fb8da6801f0054575800f08322d6200ac01d14de2d5c02c8adf080600540018189044e56a44728b4b167e1c6461b8b3901aa10dc84e9527258d005656f8b57001e2d6400a805a803b003c5ac8adb001e2d6402c8b5715be017c2098b30802b008c2ac400f8fa2002600786a50011003e0048059003a00542018c2300b200541fe80390806002401e800f1c26280c00f400f801218cc19280090c66077c038800f25c220ec4148839105a06a402c801507fa00e4201803d0ec2050c7d28b5714be03f43d2811f0f0216dc4128519004205c40c8965f038a070c06480cf01aa0edc03c859f1bca))) (q (ReplayFast.packedGroup 6 0xcac0744013802e16fc209800b00261f7c20b87b70eca012c01382a9053601a2009c413084a004a00bc4250826190432285ef0fbe5ffc009c00300b2025c38c8bf0800b074c002807f14d2022c041400b800617243bf80130016104c19680c10102110c0478425135a53c4074400b8efe172400594b7011d002e02c841300161724060841900264bac3bf80030c5e04a44f2806d00ca1a5c09880e9017602fc3d586cd0c3a007a009c0370b9204cc5c38013044e528a009c77f0b92000c0aa815b0a8a14f498b85ef2a2610ec05987ab0d5e008433889ac801717240018233046e002c9798b87135a28dc00981512b59002e11b82330b92000c0058035146e06ec5c3400b8b92000c0054013846e08cc00b8025170e011a005c0290cd208dc11980250cc6196c3bf9455011e1c7400c89ad0656532a003c55701ee004c00580072be21a4c12b842700ad004e0058013003a3a2c2c585970f56052c38c858b037617e42cb802a803b10942f58013001601642c586410002240c0644013884a002c0098c73003a60442f5858b082619040008e551d36388476081f5037e202a009c425001631cc00e86930aae004c9b082330bf617e402795d101de0b1c03080bd07de0e0405b402b8fbe01d200ec00b00a631cc21285570aba021c0ca400b8aae157400e802b003a155c0099361006600f41c0802f0066155c0099361003a00f41c082ef005a08cc027805905ce002c9a680bd007e35cc039403f817a4d3402782330caa4db404c8060807b155c0099361006600f44c5801c807b03441774033803a001c0c0402d803a155c0099361005a262c0b2402d8aae1574015c05306fe066a00ec02b1ece3d6400e80f9009a0d4c9508f96803b00ac7ac8f670aae004c9b08f830bee17ac00e84ef0b2e16647ba803300164d341d78f0d073200b40248b99172d00b69a68f0d007e3d9c1cc80590462155c00993611f0610ac95080430d021cf401683d1066e21d44398855120e00f4372936d1d2d00fe2ad86a30d423e4c7c5868d004100f678680630026165c2c5826504c60c4c13880b51f26025436f8f8a805b1cf41cc80972f623e4c74b86a30626018c03d86e5059d00ae00e802b269a002c14d802d0067015402c402d81f201644de88fb05d202aa015c5570aba0114029802b000e066a015c059005601142cb8599075e17dc2f5855700264d8400e84ef0bf600b4020806f25420e6401982fd1ee23df471b84bd06a635c46bc8d3708ee019c01f40338aae004c9b08e6d007a35e421b8d74805701142cb8599075e17dc2f5855700264d8400e84ef0b160404153962700b25ab403780950056010c17e87cd0065011600e804502020a9c02886972d55011600e85f70bd6155c009936109de0164c0885970b320ebc2ab801326c2011400380f9306a01dc7b08e651c663a947b184bd08ee05ec59b407780ee0ecc04880891cc502461a883991d3d02262ab801326c23d4c7188f57097a11dc59b40778aae004c9b08077011205ec1a888771ea502262ab801326c23aa47558e1f097a11dc6b840778aae004c9b08e6d1ca205ec43b4045b022165c2cc83af0bf617e42fb85eb005a0104037839900ee2c3417e8e51037e011203bc55700264d8456c8b2710ee0354736406f9cca0bf47ae40419ea20bf4731402d9e060bf472d401d846617ec2fc804f008200b4049806f003a0fbc9a680bd00e70b1c030406f808200b404998111d16155c00993610b2e16647c18f671d5a3d640b28f8b1c8a1a5c23b81bf01de0ebc0398f0c805b013c11985fb0bf215742ca859902060fbc037934d017a19540168d73058e01da020c0591d16155c00993610b2e162c048800b0112040c95087a901360b9c7ae8f711ee63df43cc809d0576027c0208e3708ee05cc630829b1e0501060818040813f0a641418e37024a3c0a04ec0590122002c1738f5d1d163dcc3cc87208137165c2c58e8b0f5202440058f5904763dd47cb83d30f9236c2044c09100163a2c027855700264d84049981101363e0c7b38ead1eb205947c58e45142e11dc0df808907a62cba04dc059003a0b9c0444093adb604749244091809e08cc9a680bd1c965ec432a8d7300c10076213801c81133a2c2ab801326c2165c2cc8f5d05de3dc47a88f730d2e5b6c07798111c6e2c341d78f0308ee01ce1cc8b2480df17ec2fc956b07dd01462ab801326c200ba009c01300a24d1202ac0d31eea0ba473440518026521c00385572dae165c9798e610111010e73b82fd1f2d00ce73b8e631cde00cc72d401380260162020c2bd1d8900ce1cc87991b1500ae2cb858b0f523dc47be8f5d1ee639a478184bd0f320a0c6334013802600cc1bf838b0b2a162c0158067094231cc015858b0b2a004c019838b06fe019c25082a70b2e1ea400380510086010417e82e91ee23df47ae8f73001612f43cc934d18ce0a0c7814041802600cc1c5837f0056019c02080071eea0154069934d0015019e346806e80ab004c0198f6706fe3d6478683990b2e16641d7838b0b2a162c25087a904763e2c15380b518b1010e0098033000e00ac020837f0b2e16647348e631cca034c005934d075e250472d402b808200cc00980070056019c02a8e691ce20bcc72f402b8b2e162c00980330716010c2ca84a1000e0104053800b00a601442ae824b0126) (q (ReplayFast.packedGroup 5 0x2c00180070b221e143c38789002e001438c81bb25e64e549b396f309ae104c481800d00361a3c30e9375254206dc0658766801b001402c80070b221c649b387870826240c30e8641272a135c00592f32de62c040dd80170b2e1064001862f1eda03dc006869315fe1094046961302d5003600d8058800b005c00385910b42165c2d284190826001407480bb0c3a4e5426692fc800b002c0038785000a104c007800313ca00342129328801f000cb5b80a9001900162098005000e1e243c2800e800b001c2c880050c3a190400b8597000618bc209807d084a1f644f292df00c900162098007002e03a43c2800b00060014112801113ca5ec499e82cd124e02a41d3801280231094002c0070b22005c07487890f0a168420c800b00064ca421486410c8a5b5c06285ed00220aa415384a12a12151c28b95cd2f6228e40ca80048023016407480030021005e00385910f121e1402c800b000600dc1138189065604cc20986450e325ffc006800f002315245f8400f800604bc03c8038801b5af43b282cf0d2e26b2003c00f000e089cad48719000619540428059001a1a5c4fb400d800e089cad48719006e2394005832b0dc2105c0c48011001e195c209800d2a4e1a6c4ee89d500d64e7a006c00f000e089c00195a90e32195404280b8800f005c0078655010a0034212805d002e10940068003001e19540428059000e2fc2002c05900060012003c007160203a2003c00f002e109499484170cae104c003800b0c5e03a4aba889d0c3a0d2496f80130095005e0068003001e1954042865708260164005862f085228dc4f2806d082e089434b95750d3222741a480e91eda004c30e804b25bd00362098903001e1a3c38c970d25e62c0434386930d2201640058003001a0e0c9288031113a137c05080c2801b003c349868f0e325c3430e8b010826106400580170e320164317889d09a6003405d972f0c06031c0254017801e1a4c21280030159003e00780170146000c11982372c3e26b200bc011031201c2007c41300b2000c3178017001e00dc2148417044a04a400c80970fb62794036806501d2187496f40198016000c3ef8cab0bde1edc02589e500ca03a444e8349003e004eb0980ca801f005c009861d001e007400c842501de3a2c0348640803b1f6c00e401f8b7e525c26c847c803b004c00780070c3a33ec00b80030c5e1094ad4805f0171006697987df084a334c9949360801f33ec00b8003001e26b200bc71526d21ee43ef400f802618745808cfb083201640058003084a105cad486430a6a137c088805b015e4cb4458800e8027004c38c800319f63442009c0131c52) (ReplayFast.packedGroup 1 0x90006104c0028001000e00340058b9e801b0014000805907ee001c5de400b80b200ec00a400780b2100c0d6400580460432001c41900b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38198 : (runProg 6 (evenMask 217) (s38198,get4 s38198 0) p38198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3159 := (m.upC 61 0 [60, 63, 57] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 29] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6365 := (m.poolC false [18, 29] [40] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6367 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6381 := (m.poolC false [18, 51] [40] 0 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h86 h87 h92 h95 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u31 := (R u95 Z1572 95)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38198 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3357,Z6850,(R u1 Z3 1)⟩,⟨(R Z697 u16 16),(R (R Z4416 u87 87) u126 126),(R Z7448 u92 92),(R Z697 u16 16)⟩,⟨Z1538,Z5267,Z1538,Z1538⟩,⟨(R u109 Z2327 109),(R (R (R Z5858 u56 56) u120 120) u126 126),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z161,Z3581,Z6975,Z161⟩,⟨Z997,Z4783,(R Z7647 u92 92),Z997⟩,⟨Z1862,(R (R Z5418 u86 86) u87 87),Z1862,Z1862⟩,⟨(R u49 Z2530 49),Z6118,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z328,Z3765,Z7191,Z328⟩,⟨Z1149,(R Z4953 u86 86),Z1149,Z1149⟩,⟨Z2020,(R Z5554 u87 87),Z2020,Z2020⟩,⟨Z2731,Z6365,Z2731,Z2731⟩⟩,⟨⟨Z483,(R (R Z4108 u56 56) u120 120),(R (R Z7333 u16 16) u92 92),Z483⟩,⟨Z1342,(R (R Z5101 u78 78) u86 86),Z1342,Z1342⟩,⟨(R u43 Z2213 43),(R (R Z5698 u56 56) u120 120),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3033 107),Z6637,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3418,Z6897,(R u65 Z27 65)⟩,⟨(R u96 Z820 96),Z4520,Z7503,(R u96 Z820 96)⟩,⟨(R u96 (R u95 Z1653 95) 96),(R (R Z5307 u56 56) u120 120),(R u96 (R u95 Z1653 95) 96),(R u96 (R u95 Z1653 95) 96)⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z5966 u16 16),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z188,Z3620,Z7007,Z188⟩,⟨Z1021,(R (R Z4834 u56 56) u120 120),(R Z7694 u92 92),Z1021⟩,⟨Z1887,(R (R (R Z5450 u56 56) u86 86) u120 120),Z1887,Z1887⟩,⟨(R u49 Z2579 49),Z6182,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z360,Z3818,Z7229,Z360⟩,⟨(R Z1222 u32 32),Z4988,(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨Z2054,(R Z5576 u87 87),Z2054,Z2054⟩,⟨Z2801,Z6416,Z2801,Z2801⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4184 u78 78) u126 126),(R (R Z7356 u16 16) u92 92),(R u43 Z516 43)⟩,⟨(R Z1383 u31 31),(R Z5145 u78 78),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u107 Z2238 107),(R Z5741 u126 126),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3080,Z6719,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,(R Z6923 u16 16),(R u1 Z44 1)⟩,⟨Z905,Z4640,Z7537,Z905⟩,⟨Z1755,(R Z5335 u87 87),Z1755,Z1755⟩,⟨(R Z2484 u128 128),Z6010,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u65 Z232 65),Z3679,Z7073,(R u65 Z232 65)⟩,⟨Z1063,(R (R Z4885 u56 56) u120 120),(R Z7761 u92 92),Z1063⟩,⟨Z1965,(R Z5496 u86 86),Z1965,Z1965⟩,⟨(R Z2650 u56 56),(R (R Z6254 u16 16) u92 92),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z385,Z3868,(R Z7294 u16 16),Z385⟩,⟨Z1301,(R Z5034 u126 126),Z1301,Z1301⟩,⟨Z2088,Z5603,Z2088,Z2088⟩,⟨(R u113 Z2928 113),Z6460,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z586 u16 16),Z4268,(R Z7390 u16 16),(R Z586 u16 16)⟩,⟨Z1429,(R (R Z5190 u78 78) u126 126),Z1429,Z1429⟩,⟨(R u107 Z2270 107),(R Z5800 u126 126),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3153 u126 126),(R Z6765 u16 16),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3525,(R Z6949 u92 92),(R u1 Z92 1)⟩,⟨Z959,(R (R (R Z4716 u56 56) u120 120) u126 126),(R Z7593 u92 92),Z959⟩,⟨(R u107 Z1827 107),Z5387,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2513 113),Z6056,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z286,Z3721,Z7141,Z286⟩,⟨Z1101,(R (R Z4919 u78 78) u126 126),Z1101,Z1101⟩,⟨Z1987,(R Z5523 u87 87),Z1987,Z1987⟩,⟨(R Z2679 u120 120),(R Z6310 u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z405,Z3984,(R Z7314 u16 16),Z405⟩,⟨Z1318,(R (R (R Z5069 u56 56) u78 78) u120 120),Z1318,Z1318⟩,⟨Z2170,(R Z5645 u126 126),Z2170,Z2170⟩,⟨Z2988,(R Z6542 u92 92),Z2988,Z2988⟩⟩,⟨⟨(R u45 Z627 45),(R Z4378 u87 87),Z7418,(R u45 Z627 45)⟩,⟨Z1497,Z5235,Z1497,Z1497⟩,⟨(R u45 Z2309 45),(R (R Z5828 u56 56) u120 120),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u64 Z3265 64),Z6797,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3378,Z6854,(R u1 Z8 1)⟩,⟨(R (R Z748 u16 16) u31 31),Z4448,Z7454,(R (R Z748 u16 16) u31 31)⟩,⟨(R Z1545 u32 32),Z5284,(R Z1545 u32 32),(R Z1545 u32 32)⟩,⟨(R u45 Z2331 45),(R (R (R Z5864 u56 56) u120 120) u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z166,Z3586,Z6983,Z166⟩,⟨Z1001,(R (R Z4799 u86 86) u87 87),Z7654,Z1001⟩,⟨Z1873,(R (R (R (R Z5427 u56 56) u86 86) u87 87) u120 120),Z1873,Z1873⟩,⟨(R u113 Z2550 113),(R Z6130 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z344,Z3793,Z7200,Z344⟩,⟨Z1155,(R Z4960 u86 86),Z1155,Z1155⟩,⟨Z2028,(R Z5558 u87 87),Z2028,Z2028⟩,⟨(R Z2755 u56 56),Z6374,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z495,(R (R Z4134 u78 78) u87 87),(R Z7338 u16 16),Z495⟩,⟨Z1352,(R (R Z5110 u78 78) u87 87),Z1352,Z1352⟩,⟨(R u43 Z2225 43),(R (R Z5704 u56 56) u120 120),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3044 107),Z6664,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3434,Z6906,(R u65 Z31 65)⟩,⟨(R Z825 u78 78),(R (R Z4540 u56 56) u120 120),Z7513,(R Z825 u78 78)⟩,⟨(R (R u96 (R Z1677 u92 92) 96) u128 128),(R Z5312 u126 126),(R (R u96 (R Z1677 u92 92) 96) u128 128),(R (R u96 (R Z1677 u92 92) 96) u128 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5976,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z192,Z3637,Z7027,Z192⟩,⟨Z1028,(R (R Z4845 u56 56) u120 120),Z7703,Z1028⟩,⟨(R u45 Z1892 45),(R (R Z5479 u86 86) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2603 113),Z6206,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z369,Z3830,(R Z7238 u92 92),Z369⟩,⟨(R (R Z1227 u32 32) u56 56),Z4997,(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨Z2062,(R (R (R Z5581 u56 56) u87 87) u120 120),Z2062,Z2062⟩,⟨(R Z2809 u56 56),Z6430,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u43 Z531 43),Z4210,(R (R Z7360 u16 16) u92 92),(R u43 Z531 43)⟩,⟨Z1400,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1400,Z1400⟩,⟨Z2242,Z5746,Z2242,Z2242⟩,⟨(R Z3102 u92 92),Z6727,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3493,(R Z6928 u16 16),(R u65 Z64 65)⟩,⟨Z923,Z4676,Z7567,Z923⟩,⟨Z1774,Z5343,Z1774,Z1774⟩,⟨(R u49 Z2491 49),Z6018,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z247,Z3684,Z7092,Z247⟩,⟨Z1068,(R Z4892 u126 126),Z7779,Z1068⟩,⟨Z1969,(R (R (R (R Z5504 u56 56) u86 86) u120 120) u126 126),Z1969,Z1969⟩,⟨(R Z2654 u56 56),(R Z6266 u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z389,Z3876,(R Z7298 u16 16),Z389⟩,⟨Z1306,Z5041,Z1306,Z1306⟩,⟨(R Z2099 u120 120),Z5622,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2958,Z6480,Z2958,Z2958⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4300 u56 56) u120 120),Z7398,(R Z591 u16 16)⟩,⟨(R Z1436 u32 32),(R Z5209 u86 86),(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨(R u107 Z2274 107),(R (R Z5807 u56 56) u120 120),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u64 Z3171 64),(R (R Z6769 u16 16) u92 92),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3546,Z6959,(R u65 Z117 65)⟩,⟨(R Z984 u87 87),(R Z4733 u78 78),Z7600,(R Z984 u87 87)⟩,⟨Z1838,(R Z5395 u126 126),Z1838,Z1838⟩,⟨(R u113 Z2517 113),Z6066,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3735,(R Z7174 u16 16),(R (R Z297 u78 78) u86 86)⟩,⟨Z1105,Z4932,Z1105,Z1105⟩,⟨Z1991,(R (R (R Z5528 u56 56) u87 87) u120 120),Z1991,Z1991⟩,⟨(R u49 Z2687 49),Z6330,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4020,(R Z7318 u16 16),(R u65 Z434 65)⟩,⟨Z1322,(R Z5079 u78 78),Z1322,Z1322⟩,⟨Z2177,(R Z5650 u126 126),Z2177,Z2177⟩,⟨(R Z2995 u126 126),(R Z6556 u92 92),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4390 u87 87),(R Z7424 u92 92),(R u109 Z657 109)⟩,⟨(R u95 Z1504 95),Z5244,(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨(R u109 Z2313 109),(R Z5835 u126 126),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R (R Z3286 u32 32) u56 56) 64),Z6812,(R u64 (R (R Z3286 u32 32) u56 56) 64),(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3392,Z6871,(R u65 Z19 65)⟩,⟨(R u95 Z767 95),Z4472,Z7458,(R u95 Z767 95)⟩,⟨(R u96 (R u95 Z1601 95) 96),(R (R Z5294 u56 56) u120 120),(R u96 (R u95 Z1601 95) 96),(R u96 (R u95 Z1601 95) 96)⟩,⟨(R u45 Z2335 45),(R (R Z5870 u56 56) u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z176,Z3593,(R Z6994 u92 92),Z176⟩,⟨Z1005,(R Z4806 u86 86),Z7658,Z1005⟩,⟨Z1879,(R Z5434 u86 86),Z1879,Z1879⟩,⟨(R u113 Z2554 113),Z6135,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3799,Z7215,(R Z350 u87 87)⟩,⟨Z1164,(R (R Z4964 u86 86) u126 126),Z1164,Z1164⟩,⟨Z2043,(R (R (R Z5568 u56 56) u87 87) u120 120),Z2043,Z2043⟩,⟨(R Z2760 u56 56),Z6392,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z505,(R Z4160 u78 78),(R Z7344 u16 16),Z505⟩,⟨(R Z1356 u92 92),(R Z5115 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2229 107),(R Z5723 u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 Z3057 64),Z6682,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3455,Z6913,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4592,(R Z7526 u92 92),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5324 u86 86),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5986,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u1 Z199 1),Z3652,(R Z7054 u16 16),(R u1 Z199 1)⟩,⟨(R Z1037 u92 92),Z4858,(R Z7735 u92 92),(R Z1037 u92 92)⟩,⟨(R u109 Z1931 109),(R Z5485 u86 86),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2613 113),Z6226,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3847,(R Z7253 u92 92),(R Z377 u16 16)⟩,⟨Z1255,(R (R Z5008 u56 56) u120 120),Z1255,Z1255⟩,⟨(R Z2072 u56 56),(R Z5585 u87 87),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R Z2834 u120 120),Z6440,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u107 Z548 107),Z4234,(R Z7366 u16 16),(R u107 Z548 107)⟩,⟨Z1415,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1415,Z1415⟩,⟨(R u43 Z2246 43),(R Z5750 u126 126),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u45 Z3108 45),Z6737,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3500,Z6934,(R u65 Z68 65)⟩,⟨(R Z931 u86 86),(R Z4688 u126 126),Z7573,(R Z931 u86 86)⟩,⟨Z1780,Z5349,Z1780,Z1780⟩,⟨(R u49 Z2505 49),Z6034,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z262,Z3708,Z7109,Z262⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R Z4900 u56 56) u120 120),Z7788,(R (R Z1091 u86 86) u87 87)⟩,⟨Z1976,(R Z5510 u87 87),Z1976,Z1976⟩,⟨Z2668,(R Z6280 u16 16),Z2668,Z2668⟩⟩,⟨⟨Z393,Z3881,(R Z7303 u16 16),Z393⟩,⟨Z1310,(R (R Z5047 u56 56) u120 120),Z1310,Z1310⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5631,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2968,Z6498,Z2968,Z2968⟩⟩,⟨⟨Z609,(R Z4340 u86 86),Z7405,Z609⟩,⟨Z1466,(R Z5215 u86 86),Z1466,Z1466⟩,⟨(R u107 Z2278 107),(R Z5814 u126 126),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3211,(R Z6775 u16 16),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3557,Z6964,(R u65 Z127 65)⟩,⟨Z989,Z4750,Z7619,Z989⟩,⟨Z1850,Z5405,Z1850,Z1850⟩,⟨Z2522,Z6086,Z2522,Z2522⟩⟩,⟨⟨Z308,Z3741,(R (R Z7178 u16 16) u92 92),Z308⟩,⟨Z1109,(R Z4938 u87 87),Z1109,Z1109⟩,⟨Z1995,(R Z5533 u87 87),Z1995,Z1995⟩,⟨(R u113 Z2712 113),Z6340,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z459,Z4056,(R Z7323 u16 16),Z459⟩,⟨Z1326,(R (R Z5086 u78 78) u126 126),Z1326,Z1326⟩,⟨Z2198,Z5672,Z2198,Z2198⟩,⟨Z2999,Z6574,Z2999,Z2999⟩⟩,⟨⟨(R u109 Z664 109),(R Z4398 u87 87),Z7430,(R u109 Z664 109)⟩,⟨Z1519,(R (R Z5254 u56 56) u120 120),Z1519,Z1519⟩,⟨(R u109 Z2317 109),(R (R Z5843 u56 56) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3322,Z6823,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3401,Z6886,(R u65 Z23 65)⟩,⟨Z810,(R (R Z4498 u56 56) u120 120),Z7489,Z810⟩,⟨(R u96 (R u95 Z1608 95) 96),Z5300,(R u96 (R u95 Z1608 95) 96),(R u96 (R u95 Z1608 95) 96)⟩,⟨(R u45 Z2339 45),Z5954,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z184,Z3598,Z7003,Z184⟩,⟨Z1009,(R Z4821 u87 87),Z7683,Z1009⟩,⟨Z1883,(R (R Z5441 u86 86) u126 126),Z1883,Z1883⟩,⟨(R u113 Z2558 113),Z6160,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z354,Z3813,Z7223,Z354⟩,⟨Z1202,Z4982,Z1202,Z1202⟩,⟨Z2049,(R Z5572 u87 87),Z2049,Z2049⟩,⟨(R (R (R Z2784 u86 86) u120 120) u126 126),Z6406,(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z509,(R Z4172 u78 78),(R Z7350 u16 16),Z509⟩,⟨Z1362,(R Z5130 u78 78),Z1362,Z1362⟩,⟨(R u107 Z2234 107),Z5731,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3067,Z6702,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3462,(R Z6919 u16 16),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4620,Z7533,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1743,(R Z5331 u87 87),Z1743,Z1743⟩,⟨Z2476,Z5996,Z2476,Z2476⟩⟩,⟨⟨(R u65 Z221 65),Z3672,(R Z7059 u16 16),(R u65 Z221 65)⟩,⟨Z1042,(R (R Z4879 u56 56) u120 120),(R Z7739 u92 92),Z1042⟩,⟨Z1956,(R (R Z5492 u86 86) u126 126),Z1956,Z1956⟩,⟨Z2626,(R Z6236 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z381,Z3858,Z7276,Z381⟩,⟨Z1278,(R (R Z5025 u56 56) u120 120),Z1278,Z1278⟩,⟨Z2080,Z5591,Z2080,Z2080⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z6456 u92 92),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z559,(R Z4248 u126 126),(R Z7383 u16 16),Z559⟩,⟨Z1422,(R (R Z5185 u78 78) u126 126),Z1422,Z1422⟩,⟨(R u43 Z2250 43),(R Z5794 u126 126),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 Z3145 109),(R Z6748 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z87,Z3506,Z6940,Z87⟩,⟨Z936,(R Z4702 u126 126),Z7579,Z936⟩,⟨(R u43 Z1789 43),Z5360,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2509 113),Z6044,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z270,Z3715,(R Z7128 u92 92),Z270⟩,⟨Z1097,(R Z4909 u78 78),Z1097,Z1097⟩,⟨Z1982,(R (R (R Z5517 u56 56) u87 87) u120 120),Z1982,Z1982⟩,⟨(R Z2675 u120 120),Z6296,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z398,Z3885,(R Z7308 u16 16),Z398⟩,⟨Z1314,(R (R Z5053 u56 56) u120 120),Z1314,Z1314⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5639 u56 56) u120 120),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2975,Z6518,Z2975,Z2975⟩⟩,⟨⟨(R Z615 u92 92),(R Z4370 u87 87),Z7412,(R Z615 u92 92)⟩,⟨(R u95 Z1493 95),(R (R Z5220 u86 86) u126 126),(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨(R u45 Z2301 45),(R Z5821 u126 126),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u95 Z3250 95),Z6784,(R u95 Z3250 95),(R u95 Z3250 95)⟩⟩⟩,⟨⟨⟨Z141,Z3569,Z6969,Z141⟩,⟨Z993,(R Z4765 u78 78),Z7639,Z993⟩,⟨Z1856,(R (R Z5412 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u49 Z2526 49),Z6102,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z318,Z3760,(R Z7184 u16 16),Z318⟩,⟨Z1113,Z4947,Z1113,Z1113⟩,⟨Z2012,(R Z5539 u87 87),Z2012,Z2012⟩,⟨(R u113 Z2719 113),Z6356,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z472,Z4088,(R Z7328 u16 16),Z472⟩,⟨Z1338,(R (R Z5095 u78 78) u86 86),Z1338,Z1338⟩,⟨Z2204,(R Z5685 u126 126),Z2204,Z2204⟩,⟨(R u43 Z3015 43),Z6590,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4406 u56 56) u87 87) u120 120),Z7441,(R Z693 u16 16)⟩,⟨Z1528,Z5262,Z1528,Z1528⟩,⟨(R u109 Z2323 109),(R Z5850 u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3327,(R Z6842 u92 92),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3359,Z6851,(R u1 Z4 1)⟩,⟨Z724,(R Z4418 u87 87),(R Z7449 u92 92),Z724⟩,⟨Z1539,(R (R Z5281 u56 56) u120 120),Z1539,Z1539⟩,⟨(R u109 Z2328 109),(R (R Z5859 u56 56) u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z162,Z3582,Z6977,Z162⟩,⟨Z998,Z4790,(R Z7648 u92 92),Z998⟩,⟨Z1863,(R (R Z5419 u86 86) u87 87),Z1863,Z1863⟩,⟨(R u49 Z2531 49),Z6120,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z330,Z3767,(R Z7192 u92 92),Z330⟩,⟨Z1151,(R Z4954 u86 86),Z1151,Z1151⟩,⟨Z2021,(R (R (R Z5555 u56 56) u87 87) u120 120),Z2021,Z2021⟩,⟨Z2734,Z6366,Z2734,Z2734⟩⟩,⟨⟨Z484,(R Z4114 u126 126),(R Z7334 u16 16),Z484⟩,⟨Z1343,(R (R Z5106 u78 78) u87 87),Z1343,Z1343⟩,⟨(R u43 Z2214 43),(R Z5700 u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3035 107),Z6638,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3420,(R Z6901 u16 16),(R u65 Z28 65)⟩,⟨Z821,Z4524,Z7506,Z821⟩,⟨(R u96 (R u95 Z1654 95) 96),(R (R (R Z5308 u56 56) u120 120) u126 126),(R u96 (R u95 Z1654 95) 96),(R u96 (R u95 Z1654 95) 96)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5968 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z189,Z3632,Z7018,Z189⟩,⟨Z1022,Z4835,(R Z7695 u92 92),Z1022⟩,⟨Z1888,(R Z5455 u86 86),Z1888,Z1888⟩,⟨(R u49 Z2588 49),Z6186,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z363,Z3820,Z7233,Z363⟩,⟨(R (R Z1223 u32 32) u56 56),(R Z4989 u126 126),(R (R Z1223 u32 32) u56 56),(R (R Z1223 u32 32) u56 56)⟩,⟨Z2056,(R (R (R Z5577 u56 56) u87 87) u120 120),Z2056,Z2056⟩,⟨Z2804,Z6422,Z2804,Z2804⟩⟩,⟨⟨(R u43 Z519 43),(R Z4188 u78 78),(R (R Z7357 u16 16) u92 92),(R u43 Z519 43)⟩,⟨(R Z1385 u31 31),(R (R Z5146 u78 78) u126 126),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u107 Z2239 107),(R (R Z5743 u56 56) u120 120),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3092,Z6722,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,(R Z6925 u16 16),(R u1 Z45 1)⟩,⟨Z906,(R Z4644 u126 126),Z7552,Z906⟩,⟨Z1756,(R (R (R Z5336 u56 56) u87 87) u120 120),Z1756,Z1756⟩,⟨(R Z2485 u128 128),Z6012,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u65 Z237 65),Z3680,Z7078,(R u65 Z237 65)⟩,⟨Z1064,(R Z4887 u126 126),(R Z7764 u92 92),Z1064⟩,⟨Z1966,(R (R Z5497 u86 86) u126 126),Z1966,Z1966⟩,⟨(R Z2651 u56 56),(R (R Z6256 u16 16) u92 92),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z386,Z3873,(R Z7295 u16 16),Z386⟩,⟨Z1302,Z5035,Z1302,Z1302⟩,⟨Z2090,(R (R Z5604 u56 56) u120 120),Z2090,Z2090⟩,⟨(R u113 Z2934 113),Z6466,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4270,(R Z7392 u16 16),(R Z587 u16 16)⟩,⟨Z1433,(R Z5194 u87 87),Z1433,Z1433⟩,⟨(R u107 Z2271 107),Z5801,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u64 Z3159 64),(R Z6766 u16 16),(R u64 Z3159 64),(R u64 Z3159 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3531,Z6950,(R u1 Z100 1)⟩,⟨Z960,(R (R Z4718 u56 56) u120 120),(R Z7595 u92 92),Z960⟩,⟨(R u107 Z1828 107),(R Z5388 u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2514 113),Z6058,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3722,Z7142,(R (R Z294 u78 78) u86 86)⟩,⟨Z1102,(R Z4920 u78 78),Z1102,Z1102⟩,⟨Z1988,(R Z5525 u87 87),Z1988,Z1988⟩,⟨(R Z2680 u120 120),(R Z6312 u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z406,Z4004,(R Z7315 u16 16),Z406⟩,⟨Z1319,(R (R Z5071 u78 78) u126 126),Z1319,Z1319⟩,⟨Z2172,(R (R Z5647 u56 56) u120 120),Z2172,Z2172⟩,⟨Z2992,(R Z6550 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u45 Z628 45),(R Z4380 u87 87),Z7419,(R u45 Z628 45)⟩,⟨Z1500,Z5239,Z1500,Z1500⟩,⟨(R u45 Z2310 45),(R (R Z5832 u56 56) u120 120),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 Z3267 64),Z6800,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3380,Z6863,(R u1 Z9 1)⟩,⟨(R (R Z749 u16 16) u31 31),(R (R Z4454 u56 56) u120 120),Z7455,(R (R Z749 u16 16) u31 31)⟩,⟨(R u96 Z1546 96),(R (R Z5288 u56 56) u120 120),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u45 Z2332 45),(R (R Z5865 u56 56) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z167,Z3587,Z6985,Z167⟩,⟨Z1002,(R Z4800 u86 86),Z7655,Z1002⟩,⟨Z1875,(R (R Z5428 u86 86) u87 87),Z1875,Z1875⟩,⟨(R u113 Z2551 113),(R Z6132 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3794,Z7202,(R Z347 u87 87)⟩,⟨Z1158,(R Z4961 u86 86),Z1158,Z1158⟩,⟨Z2029,(R (R (R Z5562 u56 56) u87 87) u120 120),Z2029,Z2029⟩,⟨(R Z2756 u56 56),Z6381,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z499,(R (R Z4136 u78 78) u87 87),(R Z7339 u16 16),Z499⟩,⟨Z1353,(R (R (R (R Z5111 u56 56) u78 78) u87 87) u120 120),Z1353,Z1353⟩,⟨(R u107 Z2226 107),(R Z5705 u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3047,Z6674,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3451,(R Z6907 u92 92),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4546 u126 126),Z7516,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5313 u86 86) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5978,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z193,Z3639,Z7032,Z193⟩,⟨Z1031,Z4846,Z7712,Z1031⟩,⟨(R u109 Z1918 109),(R Z5480 u86 86),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2604 113),Z6214,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z372,Z3842,Z7244,Z372⟩,⟨(R u96 Z1244 96),(R (R Z4998 u56 56) u120 120),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2064,(R (R (R (R Z5582 u56 56) u87 87) u120 120) u126 126),Z2064,Z2064⟩,⟨(R Z2810 u56 56),Z6432,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u107 Z542 107),Z4220,(R Z7363 u16 16),(R u107 Z542 107)⟩,⟨(R u95 Z1403 95),(R Z5169 u78 78),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨(R u43 Z2243 43),(R (R Z5747 u56 56) u120 120),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z6732 u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,(R Z6930 u16 16),(R u65 Z65 65)⟩,⟨Z924,(R (R Z4677 u56 56) u120 120),(R Z7568 u92 92),Z924⟩,⟨Z1775,Z5346,Z1775,Z1775⟩,⟨(R u49 Z2495 49),Z6020,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z249,Z3688,Z7098,Z249⟩,⟨Z1088,(R (R Z4894 u56 56) u120 120),Z7783,Z1088⟩,⟨Z1972,(R (R (R Z5505 u56 56) u86 86) u120 120),Z1972,Z1972⟩,⟨Z2662,(R Z6272 u16 16),Z2662,Z2662⟩⟩,⟨⟨Z390,Z3878,(R Z7300 u16 16),Z390⟩,⟨Z1307,(R (R Z5043 u56 56) u120 120),Z1307,Z1307⟩,⟨(R Z2100 u120 120),(R (R Z5628 u56 56) u120 120),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2959,Z6482,Z2959,Z2959⟩⟩,⟨⟨Z596,(R Z4306 u126 126),Z7399,Z596⟩,⟨Z1437,(R Z5211 u86 86),Z1437,Z1437⟩,⟨(R u107 Z2275 107),(R (R Z5811 u56 56) u120 120),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u64 Z3173 64),(R Z6770 u16 16),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3547,Z6960,(R u65 Z118 65)⟩,⟨(R Z985 u87 87),(R Z4736 u86 86),Z7601,(R Z985 u87 87)⟩,⟨Z1840,(R (R Z5399 u56 56) u120 120),Z1840,Z1840⟩,⟨(R u113 Z2518 113),Z6068,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3737,(R Z7175 u16 16),(R (R Z298 u78 78) u86 86)⟩,⟨Z1106,(R (R Z4933 u56 56) u120 120),Z1106,Z1106⟩,⟨Z1992,(R Z5529 u87 87),Z1992,Z1992⟩,⟨(R u49 Z2688 49),Z6332,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4032,(R Z7320 u16 16),(R u65 Z437 65)⟩,⟨Z1323,(R Z5080 u78 78),Z1323,Z1323⟩,⟨Z2178,(R Z5652 u126 126),Z2178,Z2178⟩,⟨Z2996,(R Z6558 u92 92),Z2996,Z2996⟩⟩,⟨⟨(R u109 Z659 109),(R Z4392 u87 87),Z7425,(R u109 Z659 109)⟩,⟨(R u95 Z1506 95),(R Z5245 u126 126),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u109 Z2314 109),(R Z5837 u126 126),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3317,Z6813,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3393,Z6872,(R u65 Z20 65)⟩,⟨Z772,Z4492,Z7459,Z772⟩,⟨(R u96 (R u95 Z1602 95) 96),Z5295,(R u96 (R u95 Z1602 95) 96),(R u96 (R u95 Z1602 95) 96)⟩,⟨(R u45 Z2336 45),(R (R (R Z5871 u56 56) u120 120) u126 126),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z177,Z3594,(R Z6996 u92 92),Z177⟩,⟨Z1006,(R (R (R Z4809 u56 56) u86 86) u120 120),Z7669,Z1006⟩,⟨Z1880,(R Z5435 u86 86),Z1880,Z1880⟩,⟨(R u113 Z2555 113),Z6148,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3800,Z7216,(R Z351 u87 87)⟩,⟨Z1167,(R Z4965 u86 86),Z1167,Z1167⟩,⟨Z2044,(R Z5569 u87 87),Z2044,Z2044⟩,⟨(R (R Z2781 u120 120) u126 126),Z6394,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4166 u78 78),(R Z7347 u16 16),(R Z506 u78 78)⟩,⟨(R Z1357 u92 92),(R (R (R Z5123 u56 56) u78 78) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2230 107),Z5724,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3061,Z6690,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,Z6915,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4600,(R Z7527 u92 92),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5327 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2435,(R Z5990 u92 92),Z2435,Z2435⟩⟩,⟨⟨(R u1 Z200 1),Z3653,(R Z7055 u16 16),(R u1 Z200 1)⟩,⟨(R Z1039 u92 92),(R (R Z4872 u56 56) u120 120),(R Z7736 u92 92),(R Z1039 u92 92)⟩,⟨Z1943,(R Z5487 u86 86),Z1943,Z1943⟩,⟨(R u113 Z2614 113),(R Z6233 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3848,(R Z7255 u92 92),(R Z378 u16 16)⟩,⟨Z1270,Z5009,Z1270,Z1270⟩,⟨Z2076,(R (R Z5586 u87 87) u126 126),Z2076,Z2076⟩,⟨(R (R Z2835 u87 87) u120 120),Z6442,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4238 u56 56) u120 120),(R Z7367 u16 16),(R u107 Z551 107)⟩,⟨Z1416,(R Z5175 u78 78),Z1416,Z1416⟩,⟨(R u43 Z2247 43),Z5751,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3115 45),(R Z6738 u92 92),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3501,Z6935,(R u65 Z69 65)⟩,⟨(R Z932 u86 86),Z4692,Z7574,(R Z932 u86 86)⟩,⟨Z1781,(R Z5350 u126 126),Z1781,Z1781⟩,⟨(R u113 Z2506 113),(R Z6037 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z263,Z3710,Z7115,Z263⟩,⟨(R Z1093 u86 86),(R Z4901 u126 126),Z7791,(R Z1093 u86 86)⟩,⟨Z1979,(R Z5512 u87 87),Z1979,Z1979⟩,⟨Z2669,(R Z6284 u16 16),Z2669,Z2669⟩⟩,⟨⟨Z394,Z3882,(R Z7304 u16 16),Z394⟩,⟨Z1311,(R Z5049 u126 126),Z1311,Z1311⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5634 u56 56) u120 120),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2970,Z6506,Z2970,Z2970⟩⟩,⟨⟨(R Z612 u92 92),(R (R (R Z4354 u56 56) u86 86) u120 120),Z7406,(R Z612 u92 92)⟩,⟨Z1471,(R Z5217 u86 86),Z1471,Z1471⟩,⟨Z2294,Z5815,Z2294,Z2294⟩,⟨(R u64 Z3213 64),(R Z6777 u16 16),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3559,Z6965,(R u65 Z128 65)⟩,⟨Z990,(R Z4752 u78 78),Z7628,Z990⟩,⟨Z1851,Z5407,Z1851,Z1851⟩,⟨(R u49 Z2523 49),Z6088,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z309,Z3756,(R Z7179 u16 16),Z309⟩,⟨Z1110,Z4939,Z1110,Z1110⟩,⟨Z1996,(R Z5535 u87 87),Z1996,Z1996⟩,⟨(R u113 Z2713 113),Z6350,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z463,Z4076,(R Z7325 u16 16),Z463⟩,⟨Z1327,(R (R (R Z5088 u78 78) u86 86) u87 87),Z1327,Z1327⟩,⟨Z2201,(R (R Z5676 u56 56) u120 120),Z2201,Z2201⟩,⟨(R u43 Z3005 43),Z6582,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4400 u87 87),Z7432,(R Z665 u78 78)⟩,⟨Z1525,Z5255,Z1525,Z1525⟩,⟨(R u109 Z2319 109),(R (R Z5847 u56 56) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3324,Z6830,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3412,Z6888,(R u65 Z24 65)⟩,⟨(R u96 Z811 96),(R (R Z4499 u56 56) u120 120),Z7492,(R u96 Z811 96)⟩,⟨(R u95 Z1611 95),(R Z5301 u126 126),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u109 Z2356 109),Z5956,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z185,Z3601,Z7004,Z185⟩,⟨Z1016,(R (R (R Z4822 u56 56) u87 87) u120 120),(R Z7688 u92 92),Z1016⟩,⟨Z1884,(R Z5442 u86 86),Z1884,Z1884⟩,⟨Z2574,(R Z6170 u16 16),Z2574,Z2574⟩⟩,⟨⟨Z356,Z3814,Z7225,Z356⟩,⟨Z1204,Z4983,Z1204,Z1204⟩,⟨Z2050,(R (R (R Z5573 u56 56) u87 87) u120 120),Z2050,Z2050⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z6410 u92 92),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4174 u56 56) u78 78) u120 120),(R Z7351 u16 16),(R Z510 u78 78)⟩,⟨Z1364,(R (R (R Z5134 u56 56) u78 78) u120 120),Z1364,Z1364⟩,⟨(R u107 Z2235 107),(R (R Z5734 u56 56) u120 120),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u64 Z3070 64),(R Z6715 u16 16),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3463,(R Z6920 u16 16),(R u1 Z41 1)⟩,⟨Z883,Z4626,Z7534,Z883⟩,⟨Z1744,(R Z5332 u87 87),Z1744,Z1744⟩,⟨Z2479,Z6002,Z2479,Z2479⟩⟩,⟨⟨(R u65 Z225 65),Z3674,(R Z7065 u16 16),(R u65 Z225 65)⟩,⟨Z1044,Z4880,(R Z7749 u92 92),Z1044⟩,⟨Z1959,(R Z5493 u86 86),Z1959,Z1959⟩,⟨Z2628,(R Z6240 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z382,Z3859,Z7285,Z382⟩,⟨Z1279,Z5026,Z1279,Z1279⟩,⟨Z2082,Z5592,Z2082,Z2082⟩,⟨(R Z2839 u87 87),Z6457,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z565,Z4252,(R Z7386 u16 16),Z565⟩,⟨Z1423,(R (R (R Z5187 u56 56) u78 78) u120 120),Z1423,Z1423⟩,⟨(R u43 Z2251 43),Z5795,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3147 109),Z6755,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,Z6941,(R u1 Z89 1)⟩,⟨Z941,(R Z4704 u126 126),Z7584,Z941⟩,⟨Z1807,(R Z5361 u126 126),Z1807,Z1807⟩,⟨(R u113 Z2510 113),Z6046,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z272,Z3716,Z7138,Z272⟩,⟨Z1098,(R Z4913 u78 78),Z1098,Z1098⟩,⟨Z1983,(R (R Z5519 u87 87) u126 126),Z1983,Z1983⟩,⟨(R Z2676 u120 120),Z6298,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z399,Z3889,(R Z7309 u16 16),Z399⟩,⟨Z1315,(R Z5054 u126 126),Z1315,Z1315⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5640,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2976,Z6526,Z2976,Z2976⟩⟩,⟨⟨(R Z616 u92 92),(R Z4374 u87 87),(R Z7413 u92 92),(R Z616 u92 92)⟩,⟨(R u95 Z1494 95),(R Z5221 u86 86),(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨(R u45 Z2305 45),Z5822,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u95 Z3252 95),Z6787,(R u95 Z3252 95),(R u95 Z3252 95)⟩⟩⟩,⟨⟨⟨Z158,Z3574,Z6971,Z158⟩,⟨Z994,(R Z4769 u86 86),Z7641,Z994⟩,⟨Z1857,(R (R (R Z5413 u56 56) u120 120) u126 126),Z1857,Z1857⟩,⟨(R u49 Z2527 49),(R Z6108 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z320,Z3761,(R Z7186 u16 16),Z320⟩,⟨Z1114,(R (R Z4948 u56 56) u120 120),Z1114,Z1114⟩,⟨Z2015,(R (R Z5540 u87 87) u126 126),Z2015,Z2015⟩,⟨(R u113 Z2720 113),Z6358,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z475,Z4092,(R Z7329 u16 16),Z475⟩,⟨Z1339,(R (R Z5096 u78 78) u86 86),Z1339,Z1339⟩,⟨Z2205,Z5686,Z2205,Z2205⟩,⟨(R u43 Z3018 43),Z6592,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4408 u56 56) u87 87) u120 120),Z7442,(R Z694 u16 16)⟩,⟨Z1529,(R (R Z5264 u56 56) u120 120),Z1529,Z1529⟩,⟨(R u109 Z2324 109),(R Z5852 u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3328,(R Z6844 u92 92),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3373,Z6852,(R u1 Z5 1)⟩,⟨(R Z746 u16 16),(R Z4420 u87 87),(R Z7450 u92 92),(R Z746 u16 16)⟩,⟨(R Z1540 u32 32),Z5282,(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨Z2329,(R Z5860 u126 126),Z2329,Z2329⟩⟩,⟨⟨Z164,Z3583,Z6978,Z164⟩,⟨Z999,Z4791,(R Z7650 u92 92),Z999⟩,⟨Z1866,(R (R Z5420 u86 86) u87 87),Z1866,Z1866⟩,⟨(R u49 Z2532 49),Z6122,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z333,Z3773,Z7193,Z333⟩,⟨Z1152,(R Z4955 u86 86),Z1152,Z1152⟩,⟨Z2025,(R Z5556 u87 87),Z2025,Z2025⟩,⟨Z2751,Z6367,Z2751,Z2751⟩⟩,⟨⟨Z488,(R Z4116 u126 126),(R Z7336 u16 16),Z488⟩,⟨Z1350,(R (R Z5107 u78 78) u87 87),Z1350,Z1350⟩,⟨(R u43 Z2216 43),(R (R Z5702 u56 56) u120 120),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3037 107),Z6642,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3432,Z6904,(R u65 Z29 65)⟩,⟨(R u96 Z822 96),Z4532,Z7507,(R u96 Z822 96)⟩,⟨(R u96 (R u95 Z1659 95) 96),(R (R Z5309 u56 56) u120 120),(R u96 (R u95 Z1659 95) 96),(R u96 (R u95 Z1659 95) 96)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5970,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z190,Z3633,Z7019,Z190⟩,⟨Z1025,(R Z4836 u126 126),Z7701,Z1025⟩,⟨Z1889,(R (R (R Z5460 u56 56) u86 86) u120 120),Z1889,Z1889⟩,⟨(R u49 Z2590 49),(R Z6194 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z365,Z3823,Z7234,Z365⟩,⟨(R Z1224 u56 56),Z4993,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2058,(R (R Z5579 u87 87) u126 126),Z2058,Z2058⟩,⟨Z2807,Z6426,Z2807,Z2807⟩⟩,⟨⟨(R u43 Z521 43),Z4190,(R (R Z7358 u16 16) u92 92),(R u43 Z521 43)⟩,⟨(R u95 Z1397 95),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u107 Z2240 107),Z5744,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3100 u92 92) u128 128),Z6725,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3489,(R Z6926 u16 16),(R u65 Z62 65)⟩,⟨Z907,Z4648,Z7557,Z907⟩,⟨Z1768,(R (R Z5338 u87 87) u126 126),Z1768,Z1768⟩,⟨(R Z2486 u128 128),Z6014,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R u65 Z239 65),Z3682,Z7086,(R u65 Z239 65)⟩,⟨Z1065,Z4888,Z7776,Z1065⟩,⟨Z1967,(R (R (R Z5499 u56 56) u86 86) u120 120),Z1967,Z1967⟩,⟨Z2652,(R Z6258 u16 16),Z2652,Z2652⟩⟩,⟨⟨Z387,Z3874,(R Z7296 u16 16),Z387⟩,⟨Z1304,(R (R Z5038 u56 56) u120 120),Z1304,Z1304⟩,⟨Z2093,(R Z5606 u126 126),Z2093,Z2093⟩,⟨Z2946,Z6476,Z2946,Z2946⟩⟩,⟨⟨(R Z588 u16 16),Z4280,(R Z7393 u16 16),(R Z588 u16 16)⟩,⟨(R Z1434 u32 32),(R (R Z5204 u56 56) u120 120),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u107 Z2272 107),(R (R Z5803 u56 56) u120 120),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u64 Z3160 64),(R Z6767 u16 16),(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3540,Z6952,(R u65 Z115 65)⟩,⟨Z962,(R (R Z4720 u56 56) u120 120),Z7598,Z962⟩,⟨Z1833,(R (R Z5393 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u113 Z2515 113),(R Z6062 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3724,Z7167,(R Z295 u78 78)⟩,⟨Z1103,(R Z4922 u86 86),Z1103,Z1103⟩,⟨Z1989,(R Z5526 u87 87),Z1989,Z1989⟩,⟨Z2681,Z6314,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z414 1),Z4008,(R Z7316 u16 16),(R u1 Z414 1)⟩,⟨Z1320,(R (R Z5074 u78 78) u87 87),Z1320,Z1320⟩,⟨Z2175,(R (R (R Z5648 u56 56) u120 120) u126 126),Z2175,Z2175⟩,⟨(R Z2993 u126 126),(R Z6552 u92 92),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4386 u87 87),Z7421,(R u45 Z634 45)⟩,⟨Z1501,Z5241,Z1501,Z1501⟩,⟨(R u45 Z2311 45),(R (R (R Z5833 u56 56) u120 120) u126 126),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u64 Z3270 64),Z6802,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3382,Z6869,(R u1 Z12 1)⟩,⟨(R u95 Z756 95),(R (R Z4456 u56 56) u120 120),Z7456,(R u95 Z756 95)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u126 126),(R Z5290 u126 126),(R (R (R Z1570 u78 78) u86 86) u126 126),(R (R (R Z1570 u78 78) u86 86) u126 126)⟩,⟨(R u45 Z2333 45),(R Z5866 u126 126),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z172,Z3589,Z6988,Z172⟩,⟨Z1003,(R Z4801 u86 86),Z7656,Z1003⟩,⟨Z1876,(R (R (R Z5429 u86 86) u87 87) u126 126),Z1876,Z1876⟩,⟨(R u113 Z2552 113),Z6133,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z348,Z3795,Z7203,Z348⟩,⟨Z1160,(R (R (R Z4962 u56 56) u86 86) u120 120),Z1160,Z1160⟩,⟨Z2032,(R (R Z5564 u87 87) u126 126),Z2032,Z2032⟩,⟨(R Z2757 u56 56),Z6386,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z500,(R Z4146 u78 78),(R Z7341 u16 16),Z500⟩,⟨(R Z1354 u92 92),(R (R (R Z5113 u78 78) u87 87) u126 126),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2227 107),(R (R Z5721 u56 56) u120 120),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3052,Z6676,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3452,Z6908,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4548 u126 126),(R Z7522 u92 92),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5321 u86 86),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5980,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z194,Z3641,Z7044,Z194⟩,⟨Z1034,(R (R Z4855 u56 56) u120 120),Z7728,Z1034⟩,⟨(R u109 Z1924 109),(R Z5482 u86 86),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2605 113),Z6218,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3843,Z7246,(R Z375 u16 16)⟩,⟨(R (R (R Z1250 u86 86) u87 87) u120 120),(R Z5000 u126 126),(R (R (R Z1250 u86 86) u87 87) u120 120),(R (R (R Z1250 u86 86) u87 87) u120 120)⟩,⟨Z2067,(R (R (R Z5583 u56 56) u87 87) u120 120),Z2067,Z2067⟩,⟨Z2827,Z6434,Z2827,Z2827⟩⟩,⟨⟨(R u107 Z545 107),Z4224,(R Z7364 u16 16),(R u107 Z545 107)⟩,⟨(R u95 Z1404 95),(R (R Z5170 u78 78) u126 126),(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨(R u43 Z2244 43),(R (R (R Z5748 u56 56) u120 120) u126 126),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z3104 u92 92) u128 128),Z6734,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3496,Z6932,(R u65 Z66 65)⟩,⟨Z925,(R (R Z4679 u56 56) u120 120),Z7569,Z925⟩,⟨Z1778,Z5347,Z1778,Z1778⟩,⟨(R u49 Z2496 49),Z6022,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z258,Z3691,Z7103,Z258⟩,⟨(R (R Z1089 u86 86) u87 87),(R (R Z4898 u56 56) u120 120),Z7784,(R (R Z1089 u86 86) u87 87)⟩,⟨Z1973,(R Z5507 u86 86),Z1973,Z1973⟩,⟨Z2663,(R Z6276 u16 16),Z2663,Z2663⟩⟩,⟨⟨Z391,Z3879,(R Z7301 u16 16),Z391⟩,⟨Z1308,Z5044,Z1308,Z1308⟩,⟨(R Z2101 u120 120),Z5629,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2962,Z6484,Z2962,Z2962⟩⟩,⟨⟨Z602,Z4310,(R Z7401 u92 92),Z602⟩,⟨(R Z1438 u32 32),(R Z5213 u86 86),(R Z1438 u32 32),(R Z1438 u32 32)⟩,⟨(R u107 Z2276 107),(R (R (R Z5812 u56 56) u120 120) u126 126),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3176,(R Z6773 u16 16),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3553,(R Z6961 u92 92),(R u65 Z125 65)⟩,⟨Z986,Z4743,Z7602,Z986⟩,⟨Z1841,Z5403,Z1841,Z1841⟩,⟨(R u113 Z2519 113),Z6074,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3738,(R Z7176 u16 16),(R (R Z299 u78 78) u86 86)⟩,⟨Z1107,(R Z4935 u126 126),Z1107,Z1107⟩,⟨Z1993,(R (R Z5530 u87 87) u126 126),Z1993,Z1993⟩,⟨(R u49 Z2694 49),Z6334,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4036 u56 56) u120 120),(R Z7321 u16 16),(R u65 Z440 65)⟩,⟨Z1324,(R Z5081 u78 78),Z1324,Z1324⟩,⟨Z2180,(R (R Z5659 u56 56) u120 120),Z2180,Z2180⟩,⟨(R Z2997 u126 126),(R Z6560 u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4394 u87 87),Z7428,(R u109 Z660 109)⟩,⟨(R u95 Z1507 95),Z5246,(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u109 Z2315 109),(R (R Z5839 u56 56) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3318,(R Z6819 u92 92),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,Z6874,(R u65 Z21 65)⟩,⟨Z808,Z4496,Z7475,Z808⟩,⟨(R u96 (R u95 Z1604 95) 96),Z5297,(R u96 (R u95 Z1604 95) 96),(R u96 (R u95 Z1604 95) 96)⟩,⟨(R u45 Z2337 45),(R Z5872 u126 126),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z178,Z3595,(R Z6997 u92 92),Z178⟩,⟨Z1007,(R (R Z4811 u86 86) u126 126),Z7673,Z1007⟩,⟨Z1881,(R Z5436 u86 86),Z1881,Z1881⟩,⟨(R u113 Z2556 113),Z6152,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3810,(R Z7217 u92 92),(R Z352 u87 87)⟩,⟨(R Z1173 u31 31),(R Z4974 u87 87),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z2046,(R (R Z5570 u87 87) u126 126),Z2046,Z2046⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),Z6402,(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4168 u78 78),(R Z7348 u16 16),(R Z507 u78 78)⟩,⟨(R Z1359 u92 92),(R Z5124 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2232 107),(R (R Z5728 u56 56) u120 120),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 Z3063 64),Z6692,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3458,(R Z6917 u16 16),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4608 u56 56) u120 120),(R Z7529 u92 92),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1731,(R Z5328 u87 87),Z1731,Z1731⟩,⟨(R u64 Z2452 64),(R Z5992 u92 92),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R u1 Z201 1),Z3654,(R Z7056 u16 16),(R u1 Z201 1)⟩,⟨(R Z1040 u92 92),(R Z4874 u126 126),(R Z7737 u92 92),(R Z1040 u92 92)⟩,⟨Z1949,(R (R (R Z5490 u56 56) u86 86) u120 120),Z1949,Z1949⟩,⟨(R u113 Z2616 113),(R Z6234 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3849,Z7261,(R Z379 u16 16)⟩,⟨Z1275,(R Z5010 u126 126),Z1275,Z1275⟩,⟨Z2077,Z5589,Z2077,Z2077⟩,⟨(R (R Z2836 u87 87) u120 120),Z6450,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4240 u56 56) u120 120),(R Z7368 u16 16),(R u107 Z556 107)⟩,⟨Z1417,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1417,Z1417⟩,⟨(R u43 Z2248 43),(R Z5752 u126 126),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u45 Z3121 45),Z6739,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3503,(R Z6936 u92 92),(R u65 Z70 65)⟩,⟨Z933,(R (R Z4694 u56 56) u120 120),Z7576,Z933⟩,⟨Z1782,Z5351,Z1782,Z1782⟩,⟨(R u113 Z2507 113),(R Z6038 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z267,Z3712,Z7119,Z267⟩,⟨(R Z1094 u87 87),(R Z4903 u126 126),Z7792,(R Z1094 u87 87)⟩,⟨Z1980,(R Z5514 u87 87),Z1980,Z1980⟩,⟨Z2670,(R Z6286 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z395,Z3883,(R Z7305 u16 16),Z395⟩,⟨Z1312,(R (R Z5051 u56 56) u120 120),Z1312,Z1312⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5635,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2971,Z6511,Z2971,Z2971⟩⟩,⟨⟨Z613,(R (R (R Z4356 u56 56) u86 86) u120 120),Z7407,Z613⟩,⟨(R Z1489 u31 31),(R (R (R Z5218 u56 56) u86 86) u120 120),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u45 Z2299 45),(R Z5816 u126 126),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3216 64),Z6780,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3561,Z6966,(R u65 Z130 65)⟩,⟨Z991,(R (R Z4754 u78 78) u87 87),(R Z7633 u92 92),Z991⟩,⟨Z1852,(R (R Z5408 u56 56) u120 120),Z1852,Z1852⟩,⟨(R u49 Z2524 49),Z6092,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z310,Z3758,(R Z7182 u16 16),Z310⟩,⟨Z1111,Z4943,Z1111,Z1111⟩,⟨Z2002,(R Z5536 u87 87),Z2002,Z2002⟩,⟨(R u113 Z2714 113),Z6352,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z466,Z4078,(R Z7326 u16 16),Z466⟩,⟨Z1330,(R (R Z5090 u78 78) u86 86),Z1330,Z1330⟩,⟨Z2202,(R Z5678 u126 126),Z2202,Z2202⟩,⟨(R u43 Z3009 43),Z6586,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z688,(R Z4402 u87 87),(R Z7434 u92 92),Z688⟩,⟨Z1526,(R Z5256 u126 126),Z1526,Z1526⟩,⟨(R u109 Z2320 109),(R (R (R Z5848 u56 56) u120 120) u126 126),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3325,Z6833,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3413,(R Z6891 u92 92),(R u65 Z25 65)⟩,⟨Z812,(R (R Z4500 u56 56) u120 120),Z7496,Z812⟩,⟨(R u95 Z1614 95),(R (R Z5303 u56 56) u120 120),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u109 Z2357 109),Z5960,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z186,Z3602,Z7005,Z186⟩,⟨Z1018,(R Z4823 u87 87),(R Z7691 u92 92),Z1018⟩,⟨Z1885,(R Z5445 u86 86),Z1885,Z1885⟩,⟨Z2575,Z6174,Z2575,Z2575⟩⟩,⟨⟨Z357,Z3816,Z7227,Z357⟩,⟨Z1207,Z4985,Z1207,Z1207⟩,⟨Z2051,(R Z5574 u87 87),Z2051,Z2051⟩,⟨(R (R (R Z2786 u86 86) u120 120) u126 126),(R Z6412 u92 92),(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R Z511 u78 78),(R (R (R Z4176 u56 56) u78 78) u120 120),(R (R Z7353 u16 16) u92 92),(R Z511 u78 78)⟩,⟨Z1368,(R Z5135 u78 78),Z1368,Z1368⟩,⟨(R u107 Z2236 107),(R Z5736 u126 126),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u64 Z3071 64),Z6716,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3464,(R Z6921 u16 16),(R u1 Z42 1)⟩,⟨Z894,Z4628,Z7535,Z894⟩,⟨Z1752,(R Z5333 u87 87),Z1752,Z1752⟩,⟨(R Z2482 u128 128),Z6006,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u65 Z226 65),Z3675,(R Z7066 u16 16),(R u65 Z226 65)⟩,⟨Z1045,(R Z4881 u126 126),(R Z7754 u92 92),Z1045⟩,⟨Z1962,(R Z5494 u86 86),Z1962,Z1962⟩,⟨Z2648,(R Z6242 u16 16),Z2648,Z2648⟩⟩,⟨⟨Z383,Z3861,Z7288,Z383⟩,⟨Z1281,(R Z5027 u126 126),Z1281,Z1281⟩,⟨Z2084,(R (R Z5594 u56 56) u120 120),Z2084,Z2084⟩,⟨(R u49 Z2902 49),Z6458,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z573,(R Z4258 u87 87),(R Z7388 u16 16),Z573⟩,⟨Z1427,(R (R (R (R Z5188 u56 56) u78 78) u120 120) u126 126),Z1427,Z1427⟩,⟨(R u43 Z2252 43),(R (R Z5798 u56 56) u120 120),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u109 Z3150 109),Z6758,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3519,Z6942,(R u1 Z90 1)⟩,⟨Z957,(R (R Z4712 u56 56) u120 120),Z7586,Z957⟩,⟨(R u107 Z1815 107),(R (R Z5369 u56 56) u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2511 113),Z6050,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z273,Z3718,Z7139,Z273⟩,⟨Z1099,(R Z4916 u78 78),Z1099,Z1099⟩,⟨Z1984,(R Z5520 u87 87),Z1984,Z1984⟩,⟨(R Z2677 u120 120),Z6300,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z402,Z3976,(R (R Z7310 u16 16) u92 92),Z402⟩,⟨Z1316,(R Z5056 u126 126),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5643 u56 56) u120 120),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2986,(R Z6534 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R Z617 u92 92),(R Z4375 u87 87),Z7414,(R Z617 u92 92)⟩,⟨(R u95 Z1495 95),(R (R (R Z5231 u56 56) u87 87) u120 120),(R u95 Z1495 95),(R u95 Z1495 95)⟩,⟨(R u45 Z2306 45),(R (R Z5824 u56 56) u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u95 Z3255 95),Z6789,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩⟩,⟨⟨⟨Z159,Z3575,(R Z6972 u92 92),Z159⟩,⟨Z995,(R (R Z4780 u56 56) u120 120),(R Z7643 u92 92),Z995⟩,⟨Z1858,(R (R Z5414 u56 56) u120 120),Z1858,Z1858⟩,⟨(R u49 Z2528 49),Z6112,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z321,Z3763,Z7189,Z321⟩,⟨Z1115,(R Z4950 u126 126),Z1115,Z1115⟩,⟨Z2017,(R Z5541 u87 87),Z2017,Z2017⟩,⟨(R u113 Z2725 113),(R Z6362 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z478,Z4100,(R Z7330 u16 16),Z478⟩,⟨Z1340,(R (R Z5097 u78 78) u86 86),Z1340,Z1340⟩,⟨Z2206,(R (R Z5689 u56 56) u120 120),Z2206,Z2206⟩,⟨(R u107 Z3028 107),Z6594,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4410 u87 87),(R Z7444 u92 92),(R Z695 u16 16)⟩,⟨Z1536,Z5265,Z1536,Z1536⟩,⟨(R u109 Z2325 109),(R (R Z5853 u56 56) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3351,(R Z6846 u92 92),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3375,Z6853,(R u1 Z7 1)⟩,⟨(R (R Z747 u16 16) u31 31),Z4422,(R Z7451 u92 92),(R (R Z747 u16 16) u31 31)⟩,⟨(R Z1541 u32 32),(R Z5283 u126 126),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u45 Z2330 45),(R (R Z5863 u56 56) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z165,Z3585,Z6980,Z165⟩,⟨Z1000,(R (R Z4795 u56 56) u120 120),Z7653,Z1000⟩,⟨Z1869,(R (R Z5424 u86 86) u87 87),Z1869,Z1869⟩,⟨(R u113 Z2549 113),Z6124,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z335,Z3774,Z7198,Z335⟩,⟨Z1154,(R Z4958 u86 86),Z1154,Z1154⟩,⟨Z2026,(R (R Z5557 u87 87) u126 126),Z2026,Z2026⟩,⟨Z2754,Z6368,Z2754,Z2754⟩⟩,⟨⟨Z489,(R Z4124 u78 78),(R Z7337 u16 16),Z489⟩,⟨Z1351,(R (R Z5108 u78 78) u87 87),Z1351,Z1351⟩,⟨(R u43 Z2223 43),(R (R (R Z5703 u56 56) u120 120) u126 126),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3042 107),Z6646,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3433,Z6905,(R u65 Z30 65)⟩,⟨(R u96 Z823 96),(R (R Z4538 u56 56) u120 120),(R Z7512 u92 92),(R u96 Z823 96)⟩,⟨(R u96 Z1665 96),(R Z5310 u126 126),(R u96 Z1665 96),(R u96 Z1665 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5972,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z191,Z3635,Z7023,Z191⟩,⟨Z1027,Z4844,Z7702,Z1027⟩,⟨Z1890,(R (R (R Z5477 u56 56) u86 86) u120 120),Z1890,Z1890⟩,⟨(R u113 Z2602 113),Z6198,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z366,Z3825,Z7235,Z366⟩,⟨(R (R Z1226 u32 32) u56 56),Z4994,(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨Z2060,(R Z5580 u87 87),Z2060,Z2060⟩,⟨(R Z2808 u56 56),Z6428,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4196 u86 86),(R (R Z7359 u16 16) u92 92),(R u43 Z522 43)⟩,⟨(R u95 Z1399 95),(R Z5162 u78 78),(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨(R u107 Z2241 107),(R Z5745 u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3101 u92 92) u128 128),Z6726,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3491,(R Z6927 u16 16),(R u65 Z63 65)⟩,⟨Z908,(R (R Z4660 u56 56) u120 120),Z7561,Z908⟩,⟨Z1772,(R Z5339 u87 87),Z1772,Z1772⟩,⟨(R u49 Z2490 49),Z6016,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z244,Z3683,Z7091,Z244⟩,⟨Z1067,(R (R Z4890 u56 56) u120 120),Z7778,Z1067⟩,⟨Z1968,(R (R (R Z5503 u56 56) u86 86) u120 120),Z1968,Z1968⟩,⟨(R Z2653 u56 56),(R Z6260 u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z388,Z3875,(R (R Z7297 u16 16) u92 92),Z388⟩,⟨Z1305,(R Z5040 u126 126),Z1305,Z1305⟩,⟨(R Z2098 u120 120),(R (R Z5621 u56 56) u120 120),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2953,Z6478,Z2953,Z2953⟩⟩,⟨⟨(R Z590 u16 16),Z4294,(R Z7395 u16 16),(R Z590 u16 16)⟩,⟨(R Z1435 u32 32),(R Z5206 u126 126),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u107 Z2273 107),(R Z5805 u126 126),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u64 Z3169 64),(R Z6768 u16 16),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3545,Z6954,(R u65 Z116 65)⟩,⟨(R Z983 u87 87),(R Z4732 u126 126),Z7599,(R Z983 u87 87)⟩,⟨Z1837,Z5394,Z1837,Z1837⟩,⟨(R u113 Z2516 113),(R Z6064 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3733,(R Z7173 u16 16),(R Z296 u86 86)⟩,⟨Z1104,Z4929,Z1104,Z1104⟩,⟨Z1990,(R Z5527 u87 87),Z1990,Z1990⟩,⟨(R u49 Z2682 49),Z6316,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z429,Z4016,(R Z7317 u16 16),Z429⟩,⟨Z1321,(R Z5075 u78 78),Z1321,Z1321⟩,⟨Z2176,(R (R Z5649 u56 56) u120 120),Z2176,Z2176⟩,⟨(R Z2994 u126 126),(R Z6554 u92 92),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u45 Z637 45),(R Z4388 u87 87),Z7423,(R u45 Z637 45)⟩,⟨(R u95 Z1503 95),(R (R Z5243 u56 56) u120 120),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u45 Z2312 45),(R (R Z5834 u56 56) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3276 64),Z6809,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3388,Z6870,(R u1 Z18 1)⟩,⟨(R u95 Z758 95),(R Z4462 u126 126),Z7457,(R u95 Z758 95)⟩,⟨(R u96 (R u95 Z1599 95) 96),Z5291,(R u96 (R u95 Z1599 95) 96),(R u96 (R u95 Z1599 95) 96)⟩,⟨(R u45 Z2334 45),(R (R (R Z5869 u56 56) u120 120) u126 126),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z175,Z3591,(R Z6992 u92 92),Z175⟩,⟨Z1004,(R Z4802 u86 86),Z7657,Z1004⟩,⟨Z1877,(R Z5432 u86 86),Z1877,Z1877⟩,⟨(R u113 Z2553 113),Z6134,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3797,Z7206,(R Z349 u87 87)⟩,⟨Z1161,(R Z4963 u86 86),Z1161,Z1161⟩,⟨Z2041,(R Z5566 u87 87),Z2041,Z2041⟩,⟨(R Z2758 u56 56),Z6388,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z501,(R Z4148 u78 78),(R (R Z7343 u16 16) u92 92),Z501⟩,⟨(R Z1355 u92 92),(R (R Z5114 u78 78) u87 87),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2228 107),Z5722,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3056,Z6680,Z3056,Z3056⟩⟩⟩,⟨⟨⟨Z35,Z3454,Z6911,Z35⟩,⟨(R u49 (R u1 Z849 1) 49),Z4552,(R Z7525 u92 92),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5323 u56 56) u86 86) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5984,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3649,(R Z7053 u16 16),(R u1 Z195 1)⟩,⟨(R Z1036 u92 92),(R Z4857 u126 126),(R Z7734 u92 92),(R Z1036 u92 92)⟩,⟨(R u109 Z1925 109),(R (R (R Z5484 u56 56) u86 86) u120 120),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2612 113),Z6222,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z376,Z3845,(R Z7248 u92 92),Z376⟩,⟨Z1254,Z5003,Z1254,Z1254⟩,⟨(R Z2070 u56 56),(R (R Z5584 u87 87) u126 126),(R Z2070 u56 56),(R Z2070 u56 56)⟩,⟨Z2830,Z6438,Z2830,Z2830⟩⟩,⟨⟨(R u107 Z547 107),Z4232,(R Z7365 u16 16),(R u107 Z547 107)⟩,⟨(R Z1410 u92 92),(R Z5171 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2245 43),(R (R Z5749 u56 56) u120 120),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3105,Z6735,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3498,Z6933,(R u65 Z67 65)⟩,⟨(R Z930 u86 86),(R (R Z4680 u56 56) u120 120),Z7571,(R Z930 u86 86)⟩,⟨Z1779,(R (R Z5348 u56 56) u120 120),Z1779,Z1779⟩,⟨(R u49 Z2499 49),Z6030,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z261,Z3707,Z7104,Z261⟩,⟨(R (R Z1090 u86 86) u87 87),(R (R (R Z4899 u56 56) u120 120) u126 126),Z7787,(R (R Z1090 u86 86) u87 87)⟩,⟨Z1975,(R (R Z5508 u86 86) u126 126),Z1975,Z1975⟩,⟨Z2664,(R Z6278 u16 16),Z2664,Z2664⟩⟩,⟨⟨Z392,Z3880,(R Z7302 u16 16),Z392⟩,⟨Z1309,(R Z5045 u126 126),Z1309,Z1309⟩,⟨Z2102,(R Z5630 u126 126),Z2102,Z2102⟩,⟨Z2965,Z6486,Z2965,Z2965⟩⟩,⟨⟨Z606,(R Z4328 u86 86),Z7402,Z606⟩,⟨(R Z1439 u32 32),(R Z5214 u86 86),(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨(R u107 Z2277 107),(R (R Z5813 u56 56) u120 120),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3183,(R Z6774 u16 16),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3555,Z6962,(R u65 Z126 65)⟩,⟨(R Z988 u87 87),(R (R Z4747 u56 56) u120 120),Z7603,(R Z988 u87 87)⟩,⟨Z1849,(R (R Z5404 u56 56) u120 120),Z1849,Z1849⟩,⟨(R u113 Z2521 113),Z6082,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z300,Z3739,(R Z7177 u16 16),Z300⟩,⟨Z1108,Z4936,Z1108,Z1108⟩,⟨Z1994,(R Z5531 u87 87),Z1994,Z1994⟩,⟨(R u113 Z2708 113),Z6336,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z455,(R Z4044 u126 126),(R (R Z7322 u16 16) u92 92),Z455⟩,⟨Z1325,(R (R (R Z5084 u56 56) u78 78) u120 120),Z1325,Z1325⟩,⟨Z2197,(R Z5661 u126 126),Z2197,Z2197⟩,⟨(R Z2998 u126 126),(R Z6562 u92 92),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4396 u87 87),Z7429,(R u109 Z663 109)⟩,⟨Z1517,Z5250,Z1517,Z1517⟩,⟨(R u109 Z2316 109),(R Z5841 u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3320,Z6820,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3399,(R Z6885 u16 16),(R u65 Z22 65)⟩,⟨(R u96 Z809 96),(R (R Z4497 u56 56) u120 120),Z7479,(R u96 Z809 96)⟩,⟨(R u96 (R u95 Z1605 95) 96),(R (R Z5299 u56 56) u120 120),(R u96 (R u95 Z1605 95) 96),(R u96 (R u95 Z1605 95) 96)⟩,⟨(R u45 Z2338 45),Z5903,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z181,Z3596,Z7002,Z181⟩,⟨Z1008,(R Z4812 u86 86),Z7674,Z1008⟩,⟨Z1882,(R (R (R Z5439 u56 56) u86 86) u120 120),Z1882,Z1882⟩,⟨(R u113 Z2557 113),Z6154,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z353,Z3811,Z7218,Z353⟩,⟨Z1201,(R (R (R Z4975 u56 56) u87 87) u120 120),Z1201,Z1201⟩,⟨Z2048,(R Z5571 u87 87),Z2048,Z2048⟩,⟨(R (R Z2783 u86 86) u120 120),Z6404,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4170 u78 78),(R Z7349 u16 16),(R Z508 u78 78)⟩,⟨Z1360,(R Z5129 u78 78),Z1360,Z1360⟩,⟨(R u107 Z2233 107),(R Z5730 u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 Z3065 64),Z6694,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3460,(R Z6918 u16 16),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4616 u126 126),Z7532,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1742,(R Z5329 u87 87),Z1742,Z1742⟩,⟨(R Z2457 u16 16),Z5994,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u1 Z206 1),Z3671,(R Z7057 u16 16),(R u1 Z206 1)⟩,⟨(R Z1041 u92 92),Z4875,(R Z7738 u92 92),(R Z1041 u92 92)⟩,⟨Z1955,(R Z5491 u86 86),Z1955,Z1955⟩,⟨(R u113 Z2617 113),(R Z6235 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z380,Z3854,Z7263,Z380⟩,⟨Z1276,Z5021,Z1276,Z1276⟩,⟨Z2079,Z5590,Z2079,Z2079⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z6454 u92 92),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4246 u126 126),(R Z7379 u16 16),(R u107 Z557 107)⟩,⟨Z1421,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1421,Z1421⟩,⟨(R u43 Z2249 43),(R (R Z5792 u56 56) u120 120),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3143 109),Z6742,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3505,Z6937,(R u65 Z71 65)⟩,⟨(R Z934 u86 86),(R (R Z4696 u56 56) u120 120),(R Z7578 u92 92),(R Z934 u86 86)⟩,⟨Z1784,(R (R Z5359 u56 56) u120 120),Z1784,Z1784⟩,⟨(R u113 Z2508 113),(R Z6040 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z268,Z3713,Z7125,Z268⟩,⟨Z1096,(R Z4908 u78 78),Z7837,Z1096⟩,⟨Z1981,(R Z5515 u87 87),Z1981,Z1981⟩,⟨Z2674,Z6294,Z2674,Z2674⟩⟩,⟨⟨Z397,Z3884,(R Z7307 u16 16),Z397⟩,⟨Z1313,(R (R (R Z5052 u56 56) u120 120) u126 126),Z1313,Z1313⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5636 u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2972,Z6514,Z2972,Z2972⟩⟩,⟨⟨(R Z614 u92 92),(R Z4359 u86 86),Z7411,(R Z614 u92 92)⟩,⟨(R Z1490 u31 31),(R Z5219 u86 86),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u45 Z2300 45),(R (R Z5819 u56 56) u120 120),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3237 u31 31),(R Z6783 u92 92),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨Z139,Z3566,Z6967,Z139⟩,⟨Z992,(R (R (R Z4764 u56 56) u78 78) u120 120),Z7634,Z992⟩,⟨Z1853,(R Z5410 u126 126),Z1853,Z1853⟩,⟨(R u49 Z2525 49),Z6094,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z315,Z3759,(R Z7183 u16 16),Z315⟩,⟨Z1112,Z4946,Z1112,Z1112⟩,⟨Z2006,(R (R (R Z5538 u56 56) u87 87) u120 120),Z2006,Z2006⟩,⟨(R u113 Z2718 113),Z6354,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z471,Z4080,(R Z7327 u16 16),Z471⟩,⟨Z1333,(R (R Z5094 u78 78) u86 86),Z1333,Z1333⟩,⟨Z2203,(R (R Z5683 u56 56) u120 120),Z2203,Z2203⟩,⟨(R u43 Z3011 43),Z6588,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4404 u87 87),Z7435,(R Z692 u16 16)⟩,⟨Z1527,Z5260,Z1527,Z1527⟩,⟨(R u109 Z2322 109),(R (R Z5849 u56 56) u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3326,(R Z6839 u92 92),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3417,Z6892,(R u65 Z26 65)⟩,⟨(R u96 Z813 96),(R Z4508 u126 126),(R Z7502 u92 92),(R u96 Z813 96)⟩,⟨(R u95 (R Z1624 u87 87) 95),(R Z5305 u126 126),(R u95 (R Z1624 u87 87) 95),(R u95 (R Z1624 u87 87) 95)⟩,⟨(R u109 Z2360 109),Z5962,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z187,Z3613,Z7006,Z187⟩,⟨Z1019,(R (R Z4824 u87 87) u126 126),(R Z7693 u92 92),Z1019⟩,⟨Z1886,(R Z5446 u86 86),Z1886,Z1886⟩,⟨(R u49 Z2576 49),Z6178,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z359,Z3817,(R Z7228 u92 92),Z359⟩,⟨Z1213,(R (R Z4987 u56 56) u120 120),Z1213,Z1213⟩,⟨Z2053,(R (R Z5575 u87 87) u126 126),Z2053,Z2053⟩,⟨Z2787,Z6414,Z2787,Z2787⟩⟩,⟨⟨Z512,(R (R Z4182 u78 78) u126 126),(R (R Z7355 u16 16) u92 92),Z512⟩,⟨Z1369,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1369,Z1369⟩,⟨(R u107 Z2237 107),(R (R Z5739 u56 56) u120 120),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3076,Z6718,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3465,(R (R Z6922 u16 16) u92 92),(R u1 Z43 1)⟩,⟨Z904,(R (R Z4636 u56 56) u120 120),Z7536,Z904⟩,⟨Z1754,(R Z5334 u87 87),Z1754,Z1754⟩,⟨Z2483,Z6008,Z2483,Z2483⟩⟩,⟨⟨(R u65 Z227 65),Z3677,Z7069,(R u65 Z227 65)⟩,⟨Z1057,Z4882,(R Z7759 u92 92),Z1057⟩,⟨Z1964,(R (R (R Z5495 u56 56) u86 86) u120 120),Z1964,Z1964⟩,⟨(R Z2649 u56 56),(R Z6244 u16 16),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z384,Z3866,(R Z7293 u16 16),Z384⟩,⟨Z1287,(R (R Z5032 u56 56) u120 120),Z1287,Z1287⟩,⟨Z2086,(R Z5596 u126 126),Z2086,Z2086⟩,⟨(R u113 Z2921 113),Z6459,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z579,(R Z4260 u87 87),(R Z7389 u16 16),Z579⟩,⟨Z1428,(R (R (R Z5189 u56 56) u78 78) u120 120),Z1428,Z1428⟩,⟨(R u107 Z2269 107),Z5799,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3151 109),(R Z6764 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3521,Z6944,(R u1 Z91 1)⟩,⟨Z958,(R (R (R Z4714 u56 56) u120 120) u126 126),(R Z7588 u92 92),Z958⟩,⟨(R u107 Z1819 107),(R Z5371 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2512 113),Z6054,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z277,Z3719,Z7140,Z277⟩,⟨Z1100,(R (R (R Z4917 u56 56) u78 78) u120 120),Z1100,Z1100⟩,⟨Z1985,(R Z5521 u87 87),Z1985,Z1985⟩,⟨Z2678,Z6304,Z2678,Z2678⟩⟩,⟨⟨Z404,(R Z3980 u78 78),(R Z7311 u16 16),Z404⟩,⟨Z1317,(R (R Z5058 u78 78) u86 86),Z1317,Z1317⟩,⟨Z2155,Z5644,Z2155,Z2155⟩,⟨Z2987,(R Z6536 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u45 Z622 45),(R Z4376 u87 87),Z7417,(R u45 Z622 45)⟩,⟨(R u95 Z1496 95),(R (R Z5233 u87 87) u126 126),(R u95 Z1496 95),(R u95 Z1496 95)⟩,⟨(R u45 Z2308 45),Z5825,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3258 u128 128),(R Z6796 u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z160,Z3578,Z6973,Z160⟩,⟨Z996,(R Z4782 u126 126),(R Z7646 u92 92),Z996⟩,⟨Z1859,(R Z5417 u126 126),Z1859,Z1859⟩,⟨(R u49 Z2529 49),Z6116,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z323,Z3764,Z7190,Z323⟩,⟨Z1119,Z4951,Z1119,Z1119⟩,⟨Z2018,(R Z5553 u87 87),Z2018,Z2018⟩,⟨(R u113 Z2726 113),(R Z6364 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z480,Z4102,(R Z7332 u16 16),Z480⟩,⟨Z1341,(R (R (R (R Z5098 u56 56) u78 78) u86 86) u120 120),Z1341,Z1341⟩,⟨(R u43 Z2212 43),(R (R Z5694 u56 56) u120 120),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3031 107),Z6634,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z696,(R (R Z4414 u87 87) u126 126),(R Z7447 u92 92),Z696⟩,⟨Z1537,(R Z5266 u126 126),Z1537,Z1537⟩,⟨(R u109 Z2326 109),(R (R Z5857 u56 56) u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3353,Z6849,Z3353,Z3353⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38198 ok38198)
