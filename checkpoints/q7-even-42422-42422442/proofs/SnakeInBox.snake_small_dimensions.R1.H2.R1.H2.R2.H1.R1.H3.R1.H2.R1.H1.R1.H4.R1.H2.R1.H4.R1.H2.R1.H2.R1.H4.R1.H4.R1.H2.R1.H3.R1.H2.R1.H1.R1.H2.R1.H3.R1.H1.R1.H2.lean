import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s35005 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 8781587004781436207116) (lf 57349)) (node (lf 88255274414894044026257412) (lf 13826023502) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685099180) (lf 9371729702649489375262) (lf 12685099180) (lf 12685099180)) (node (lf 1827037) (lf 9371900864724097204300) (lf 1827037) (lf 1827037))) (node (node (lf 79791760605864921497911300) (lf 3277107) (lf 1062940782262845478) (lf 79791760605864921497911300)) (node (lf 11611234469) (lf 102258876825616) (lf 11611234469) (lf 11611234469)) (node (lf 8412670172896167502018) (lf 900822184887795752) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 1004406080526581774) (lf 7315726437) (lf 7315726437))) (node (node (lf 927837191354310790) (lf 3309929) (lf 9002857874867945439268) (lf 927837191354310790)) (node (lf 6863008549520194945170) (lf 6715398552731947221016) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 130306155323533) (lf 8264979110216524578862) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846250155) (lf 1098994319501459506) (lf 16846250155) (lf 16846250155))) (node (node (lf 88520954929301) (lf 113260637044764) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120705079) (lf 927837185984806940) (lf 8120705079) (lf 8120705079)) (node (lf 102762974726248130400632900) (lf 9371954895824997842998) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641205941) (lf 7231979435594699227144) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 1204363) (lf 3162383) (lf 6936741461720796839950) (lf 1204363)) (node (lf 127005875364007) (lf 837753097467133968) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823216705591) (lf 927828389891932190) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321741) (lf 136353669906516) (lf 6510321741) (lf 6510321741))) (node (node (lf 10403029131) (lf 3178821) (lf 936852087324147772) (lf 10403029131)) (node (lf 8707709974640019669132) (lf 1117002666804314128) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1646665) (lf 13422362664) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 122608164274236) (lf 15906676901) (lf 15906676901))) (node (node (lf 12013707411) (lf 3228021) (lf 8560136018197622521894) (lf 12013707411)) (node (lf 4094074917) (lf 9150404799263056248856) (lf 4094074917) (lf 4094074917)) (node (lf 100948774286038799349235726) (lf 139649654702126) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438291535) (lf 6936606350433440595976) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10671579283) (lf 13087522846) (lf 10671579283) (lf 10671579283)) (node (lf 11511308769138041061400) (lf 927841584031383580) (lf 11511308769138041061400) (lf 11511308769138041061400)) (node (lf 581655) (lf 9150512904345811009594) (lf 581655) (lf 581655)) (node (lf 16712130743) (lf 6936642381429482881036) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630814725) (lf 3440925) (lf 846764700808478740) (lf 4630814725)) (node (lf 7046766601) (lf 136347495137296) (lf 7046766601) (lf 7046766601)) (node (lf 140200551833775) (lf 9150539910550412492830) (lf 140200551833775) (lf 140200551833775)) (node (lf 1843297) (lf 1004406080123928584) (lf 1843297) (lf 1843297))) (node (node (lf 81000833945388945089052676) (lf 3539277) (lf 1071986464424575084) (lf 81000833945388945089052676)) (node (lf 11745452175) (lf 17046683664) (lf 11745452175) (lf 11745452175)) (node (lf 128107668971721) (lf 95669054717996) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911047) (lf 1004407181514620964) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516071190675) (lf 107212987154448) (lf 8707800044979138199594) (lf 99516071190675)) (node (lf 103915996881045) (lf 8265042148516679974936) (lf 103915996881045) (lf 103915996881045)) (node (lf 44535523156041) (lf 112162266251316) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773485263) (lf 846764700003172360) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10551960982613777399822) (lf 819754099167117364) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 138001394393267) (lf 139646432968732) (lf 138001394393267) (lf 138001394393267)) (node (lf 2023575) (lf 1008918473160097856) (lf 2023575) (lf 2023575)) (node (lf 136905708437720) (lf 6567779557548658819084) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 10134560903) (lf 3162407) (lf 747687708834709540) (lf 10134560903)) (node (lf 6862972516324592599178) (lf 327696) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1630403) (lf 900815587817930792) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 1004406080392364044) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 25840603766799) (lf 3359067) (lf 8707628904894762926116) (lf 25840603766799)) (node (lf 1433773) (lf 774702701744554008) (lf 1433773) (lf 1433773)) (node (lf 15772278987) (lf 9371864818334892130348) (lf 15772278987) (lf 15772278987)) (node (lf 16712016101) (lf 950362886877184042) (lf 16712016101) (lf 16712016101))) (node (node (lf 3691241495) (lf 918841536568459288) (lf 7674728343549600366652) (lf 3691241495)) (node (lf 105015642841239) (lf 10603446300) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101206735) (lf 927841584031465526) (lf 15101206735) (lf 15101206735)) (node (lf 16846332147) (lf 7674593206973476683784) (lf 16846332147) (lf 16846332147))) (node (node (lf 123156108132504) (lf 12483584058) (lf 123156108132504) (lf 123156108132504)) (node (lf 35738222026797) (lf 774706000279437342) (lf 35738222026797) (lf 35738222026797)) (node (lf 14564368537) (lf 17046683712) (lf 14564368537) (lf 14564368537)) (node (lf 140204578889967) (lf 8707628891700623392780) (lf 140204578889967) (lf 140204578889967))))) (node (node (node (node (lf 155655) (lf 3293443) (lf 720657313769357326) (lf 155655)) (node (lf 1026919682631049378) (lf 1117015865977405536) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 35738356244535) (lf 98966650126366) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810587) (lf 9372062994310682837068) (lf 1810587) (lf 1810587))) (node (node (lf 83572078723204) (lf 3277113) (lf 882798996190953514) (lf 83572078723204)) (node (lf 95119232770189) (lf 12482723856) (lf 95119232770189) (lf 95119232770189)) (node (lf 8412670172895966150788) (lf 109955995140136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 950352989795991572) (lf 7852630117) (lf 7852630117))) (node (node (lf 44531361898505) (lf 3244397) (lf 9002947946860493013028) (lf 44531361898505)) (node (lf 8929061901273685835922) (lf 9150368770466037219352) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8707854109071898132676) (lf 927837185984954414) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1639370194860933196) (lf 1062972120223285308) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 119307817394325) (lf 1597468) (lf 119307817394325) (lf 119307817394325)) (node (lf 4362510377) (lf 1144009971319816220) (lf 4362510377) (lf 4362510377)) (node (lf 134704470204565) (lf 927843783054721082) (lf 134704470204565) (lf 134704470204565)) (node (lf 1117027414004498612) (lf 8560226073697495678984) (lf 1117027414004498612) (lf 1117027414004498612)))) (node (node (node (lf 1597587) (lf 3408145) (lf 7010609502809062080526) (lf 1597587)) (node (lf 1035923583015338118) (lf 1008889885857349648) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 34638307647519) (lf 10603724830) (lf 34638307647519) (lf 34638307647519)) (node (lf 6241755165) (lf 139653010145376) (lf 6241755165) (lf 6241755165))) (node (node (lf 11476787339) (lf 3293509) (lf 1098981673909780540) (lf 11476787339)) (node (lf 61026049810471) (lf 1008918473160097808) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729796874249) (lf 1008919572671741992) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074085041038983332) (lf 122609506451536) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1220629) (lf 3252619) (lf 8560226090190170095654) (lf 1220629)) (node (lf 7852171301) (lf 7379535382582227583000) (lf 7852171301) (lf 7852171301)) (node (lf 114912858300559) (lf 9371765743541136310324) (lf 114912858300559) (lf 114912858300559)) (node (lf 13503516619794991923246) (lf 8559919828922833928200) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12550627467) (lf 109964249595944) (lf 12550627467) (lf 12550627467)) (node (lf 34638710399027) (lf 1144014369366392860) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827033) (lf 123157785346106) (lf 1827033) (lf 1827033)) (node (lf 17114783927) (lf 765699906978791436) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13221568645) (lf 3359007) (lf 1044923084413141012) (lf 13221568645)) (node (lf 58827831894059) (lf 1116979577059786768) (lf 58827831894059) (lf 58827831894059)) (node (lf 1144019321196298414) (lf 9372062969021915398174) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 8302034753247350751392) (lf 1004417075240370184) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 81000834017453136398098436) (lf 3457359) (lf 6567788577942053109796) (lf 81000834017453136398098436)) (node (lf 16040452263) (lf 837753097467166744) (lf 16040452263) (lf 16040452263)) (node (lf 8560262142083443769540) (lf 98967589650476) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266164902) (lf 1071979317867429924) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108257235077) (lf 1597456) (lf 8781496953679609561138) (lf 117108257235077)) (node (lf 846776247694688404) (lf 112160387203096) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 44535523123217) (lf 9150539922645040398388) (lf 44535523123217) (lf 44535523123217)) (node (lf 9372022478413690945710) (lf 1062937482117349384) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 88521357582479) (lf 837769597188259894) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015911211163) (lf 1008918473160097820) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385289) (lf 954876376337989696) (lf 5973385289) (lf 5973385289)) (node (lf 2056315) (lf 8560027917512914272268) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208351879) (lf 3326247) (lf 855774099891798052) (lf 11208351879)) (node (lf 8633913991695749628042) (lf 1144008871808172048) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 55530505183301) (lf 1144009971319816232) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876163) (lf 1004410478438940684) (lf 1876163) (lf 1876163))) (node (node (lf 81604190059559036492267526) (lf 3375457) (lf 7231925407792333471780) (lf 81604190059559036492267526)) (node (lf 63225610002451) (lf 837753097467265048) (lf 63225610002451) (lf 63225610002451)) (node (lf 1679437) (lf 123156845821996) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425608) (lf 950367284923760682) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 12282175639) (lf 10939990040) (lf 8560226102284798001212) (lf 12282175639)) (node (lf 855784546461073558) (lf 109955994943516) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101206729) (lf 12214337590) (lf 15101206729) (lf 15101206729)) (node (lf 9224480056519836713138) (lf 6936741458422261956616) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 352291) (lf 116559171977280) (lf 352291) (lf 352291)) (node (lf 35738221977645) (lf 86865713889310) (lf 35738221977645) (lf 35738221977645)) (node (lf 16711885001) (lf 9150512912042392404040) (lf 16711885001) (lf 16711885001)) (node (lf 1148555360443678942) (lf 7231970430594467725324) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1138821) (lf 3178761) (lf 801728704132038670) (lf 1138821)) (node (lf 1368103) (lf 16643981347) (lf 1368103) (lf 1368103)) (node (lf 35738356211759) (lf 100066161770526) (lf 35738356211759) (lf 35738356211759)) (node (lf 1728715) (lf 9371900865823608832078) (lf 1728715) (lf 1728715))) (node (node (lf 109961364447366) (lf 3178813) (lf 1071950180540858410) (lf 109961364447366)) (node (lf 11611185293) (lf 113254932676624) (lf 11611185293) (lf 11611185293)) (node (lf 98531217785703672605851654) (lf 123151745286184) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564517) (lf 116009483894820) (lf 7852564517) (lf 7852564517))) (node (node (lf 1225023080250851340) (lf 3211631) (lf 8781713118765142343716) (lf 1225023080250851340)) (node (lf 3557187605) (lf 7379508360984463310872) (lf 3557187605) (lf 3557187605)) (node (lf 8707854107422429315212) (lf 11677466670) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726093) (lf 1071979319612260414) (lf 15906726093) (lf 15906726093))) (node (node (lf 7969714099905612644488) (lf 89620801388574) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8120606761) (lf 918833285130780700) (lf 8120606761) (lf 8120606761)) (node (lf 9002984002601856041108) (lf 1144016568389730362) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523817079) (lf 8707908112678497615880) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1409359877) (lf 3358995) (lf 8707709957593427836942) (lf 1409359877)) (node (lf 22542605918217) (lf 2684583952) (lf 22542605918217) (lf 22542605918217)) (node (lf 96114251527134608856891438) (lf 9371846796239801221150) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 794719) (lf 1004379691844468744) (lf 794719) (lf 794719))) (node (node (lf 7453250302387237781643) (lf 3408201) (lf 936856485370658884) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 1117005965339246608) (lf 34637770711055) (lf 34637770711055)) (node (lf 99135754527527676485861384) (lf 14227767336) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927751) (lf 130856044986478) (lf 7449927751) (lf 7449927751))) (node (node (lf 46731190542357) (lf 3416479) (lf 7010609518202224869418) (lf 46731190542357)) (node (lf 64325524299797) (lf 918817891968090136) (lf 64325524299797) (lf 64325524299797)) (node (lf 131405532717199) (lf 900818886352961588) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 7674485120582419595272) (lf 16040943823) (lf 16040943823))) (node (node (lf 10478164980977407000588) (lf 139651063988264) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 94905178124558541550665754) (lf 1144016568389681180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728711) (lf 918844280247222336) (lf 1728711) (lf 1728711)) (node (lf 8121131113) (lf 882793497290637324) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 11074183301) (lf 3490079) (lf 6936714443421567451156) (lf 11074183301)) (node (lf 90068884532266470469812234) (lf 102258474024976) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 9371806279240076607646) (lf 819749693805658152) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 843877) (lf 1004384090159480844) (lf 843877) (lf 843877))) (node (node (lf 112159649513604) (lf 3391829) (lf 8560036937906308562980) (lf 112159649513604)) (node (lf 96218744414351) (lf 954846689523630104) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262142083443769480) (lf 837764092986343468) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282196222757368004648) (lf 1004396186532397094) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 954846693886673028) (lf 89620398538776) (lf 9003056040948131495986) (lf 954846693886673028)) (node (lf 9002857884217955877012) (lf 123155503644696) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750395921) (lf 136351522422836) (lf 53331750395921) (lf 53331750395921)) (node (lf 1958121) (lf 6272631650169745866760) (lf 1958121) (lf 1958121))) (node (node (lf 8191210140627843104918) (lf 954870335600754742) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7010609527555859234970) (lf 1117005965339246620) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8120967257) (lf 1144027563506122816) (lf 8120967257) (lf 8120967257)) (node (lf 17114816699) (lf 6936723446222775697420) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 7305658333200028598407) (lf 3260715) (lf 1062939682751217700) (lf 7305658333200028598407)) (node (lf 59926403964965) (lf 11677319184) (lf 59926403964965) (lf 59926403964965)) (node (lf 97926681115941660810297348) (lf 12080021544) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 1071979316256817164) (lf 1892547) (lf 1892547))) (node (node (lf 113810124955787) (lf 3514795) (lf 8781451909986754379812) (lf 113810124955787)) (node (lf 92487031319405306755432466) (lf 954846689523728408) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535388872717) (lf 810743594733699118) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960491) (lf 1044957720505810986) (lf 7449960491) (lf 7449960491))) (node (node (lf 12282224791) (lf 107212987154460) (lf 8707908141265799938108) (lf 12282224791)) (node (lf 1107989974220062870) (lf 139646432772124) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 942163) (lf 9150503894947532996662) (lf 942163) (lf 942163)) (node (lf 13724918087124272316468) (lf 9002812823478508863496) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1400995) (lf 524323) (lf 1400995) (lf 1400995)) (node (lf 95507501207548606221221916) (lf 1144001175226744862) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 761883) (lf 123158724870216) (lf 761883) (lf 761883)) (node (lf 9408965512754617893054) (lf 8781496932788888633356) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138823) (lf 3178765) (lf 1098966279539032078) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 17046986878) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823350956079) (lf 102265185058846) (lf 69823350956079) (lf 69823350956079)) (node (lf 1663131) (lf 9372062995410194464846) (lf 1663131) (lf 1663131))) (node (node (lf 2885787659) (lf 3211583) (lf 1044932980823097394) (lf 2885787659)) (node (lf 15906218125) (lf 139646432968720) (lf 15906218125) (lf 15906218125)) (node (lf 15503843527) (lf 918844280247222312) (lf 15503843527) (lf 15503843527)) (node (lf 15638241477) (lf 116009886548010) (lf 15638241477) (lf 15638241477))) (node (node (lf 3422724115) (lf 3342703) (lf 9002812839971183280166) (lf 3422724115)) (node (lf 64325524299827) (lf 9150395792063801491480) (lf 64325524299827) (lf 64325524299827)) (node (lf 61028331806735) (lf 116559910174766) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906480301) (lf 1071986468652433516) (lf 15906480301) (lf 15906480301))) (node (node (lf 972865490711117960) (lf 1008913529518686238) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8120705049) (lf 837769590141796380) (lf 8120705049) (lf 8120705049)) (node (lf 680007) (lf 7822338323837052616762) (lf 680007) (lf 680007)) (node (lf 8523800631) (lf 6936615359831718608908) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 2483134469) (lf 3408153) (lf 738678309751390228) (lf 2483134469)) (node (lf 57727112241161) (lf 4295196688) (lf 57727112241161) (lf 57727112241161)) (node (lf 105015911243935) (lf 9371864810638310735902) (lf 105015911243935) (lf 105015911243935)) (node (lf 1843423) (lf 1004392885984198664) (lf 1843423) (lf 1843423))) (node (node (lf 42333143965709) (lf 3375437) (lf 1062963872007028816) (lf 42333143965709)) (node (lf 11142328842320922066958) (lf 1117015860944044048) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107132035269) (lf 17046683688) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 950357388916310052) (lf 16040927463) (lf 16040927463))) (node (node (lf 83417800140907063963435012) (lf 3506559) (lf 8707709972986590625834) (lf 83417800140907063963435012)) (node (lf 134702859460787) (lf 1116976278525181976) (lf 134702859460787) (lf 134702859460787)) (node (lf 8781650092566125297806) (lf 1116991671687970868) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911023) (lf 738678308946083848) (lf 16040911023) (lf 16040911023))) (node (node (lf 10478164998020038557708) (lf 878301994572759086) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 105016045559963) (lf 116553870213148) (lf 105016045559963) (lf 105016045559963)) (node (lf 2023647) (lf 1117002666804314176) (lf 2023647) (lf 2023647)) (node (lf 136905775554793) (lf 1071944681640542220) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1006706695) (lf 3227941) (lf 7010609506107596963860) (lf 1006706695)) (node (lf 129205167038635) (lf 113254932480016) (lf 129205167038635) (lf 129205167038635)) (node (lf 532541) (lf 1116987273641295912) (lf 532541) (lf 532541)) (node (lf 876647) (lf 1004393985764278284) (lf 876647) (lf 876647))) (node (node (lf 112161729912964) (lf 3359063) (lf 6936741473815424745508) (lf 112161729912964)) (node (lf 131404458746023) (lf 6641539518842936737816) (lf 131404458746023) (lf 131404458746023)) (node (lf 99740291179273090748661770) (lf 1144008871808335916) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196222757233557544) (lf 1044957720237375526) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1237015) (lf 107212584779800) (lf 7674701321951836094524) (lf 1237015)) (node (lf 3691405351) (lf 810734797835190300) (lf 3691405351) (lf 3691405351)) (node (lf 123709085573325) (lf 102266795671606) (lf 123709085573325) (lf 123709085573325)) (node (lf 1908945) (lf 8560027915313891016712) (lf 1908945) (lf 1908945))) (node (node (lf 123705863954585) (lf 13087719478) (lf 123705863954585) (lf 123705863954585)) (node (lf 9224218816401005428890) (lf 14227767324) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8120901657) (lf 1117015860944044096) (lf 8120901657) (lf 8120901657)) (node (lf 2089087) (lf 6936741460621285212172) (lf 2089087) (lf 2089087)))) (node (node (node (lf 40134926016521) (lf 3522863) (lf 801732003874881574) (lf 40134926016521)) (node (lf 33538124849165) (lf 100059853537296) (lf 33538124849165) (lf 33538124849165)) (node (lf 112713432342661) (lf 1116992771199516712) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 1004393985898496014) (lf 1990851) (lf 1990851))) (node (node (lf 783713206178758790) (lf 3309923) (lf 7674692301558441803812) (lf 783713206178758790)) (node (lf 102816485367955) (lf 6862963498122637312024) (lf 102816485367955) (lf 102816485367955)) (node (lf 100344237589254090412032012) (lf 9150404811357684154414) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 1071979318270083114) (lf 15906726059) (lf 15906726059))) (node (node (lf 1677910037) (lf 107214597963804) (lf 9003074060844199149628) (lf 1677910037)) (node (lf 3691421721) (lf 11543085084) (lf 3691421721) (lf 3691421721)) (node (lf 1990867) (lf 113261912113206) (lf 1990867) (lf 1990867)) (node (lf 136905641320661) (lf 8560136001704948105224) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 88253503491431971867082756) (lf 139648916504640) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103916399665325) (lf 6715398556030482104350) (lf 103916399665325) (lf 103916399665325)) (node (lf 1007691) (lf 9150512914241415659596) (lf 1007691) (lf 1007691)) (node (lf 8120967233) (lf 8707718963693170966540) (lf 8120967233) (lf 8120967233)))))) (node (node (node (node (node (lf 90117) (lf 3227907) (lf 8707908114877520871436) (lf 90117)) (node (lf 99517413499013) (lf 14228414548) (lf 99517413499013) (lf 99517413499013)) (node (lf 103916332548268) (lf 810734798640676894) (lf 103916332548268) (lf 103916332548268)) (node (lf 1810643) (lf 9150593979034708475980) (lf 1810643) (lf 1810643))) (node (node (lf 79791760605869319544422404) (lf 3326259) (lf 1098969579281874982) (lf 79791760605869319544422404)) (node (lf 12684992683) (lf 900822184887795728) (lf 12684992683) (lf 12684992683)) (node (lf 7822338331541218279556) (lf 1008908577555300392) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 1004407180038225934) (lf 7852597349) (lf 7852597349))) (node (node (lf 7600842271574514024582) (lf 3342697) (lf 8707718976887310499876) (lf 7600842271574514024582)) (node (lf 8929061901273753084066) (lf 783709902341521432) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 121509793800333) (lf 102266258800686) (lf 121509793800333) (lf 121509793800333)) (node (lf 15772246187) (lf 1099000916571226162) (lf 15772246187) (lf 15772246187))) (node (node (lf 84122774184073) (lf 286748) (lf 84122774184073) (lf 84122774184073)) (node (lf 3691323417) (lf 1008901980485435420) (lf 3691323417) (lf 3691323417)) (node (lf 102762089264516544363790356) (lf 136351656640566) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641074869) (lf 7674701293364533772296) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 1335435) (lf 3293455) (lf 7674611224670521081870) (lf 1335435)) (node (lf 127005875298439) (lf 83567178874896) (lf 127005875298439) (lf 127005875298439)) (node (lf 34638576082975) (lf 954849988058808350) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510321693) (lf 139652204838996) (lf 6510321693) (lf 6510321693))) (node (node (lf 11476770955) (lf 3195205) (lf 1044938478381236284) (lf 11476770955)) (node (lf 1433647) (lf 13422362640) (lf 1433647) (lf 1433647)) (node (lf 57729796874309) (lf 954875276826345512) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 122608298491966) (lf 16443547845) (lf 16443547845))) (node (node (lf 12013723795) (lf 3277173) (lf 8707709970787567370278) (lf 12013723795)) (node (lf 4094074901) (lf 100065759117336) (lf 4094074901) (lf 4094074901)) (node (lf 100949364644900102929465358) (lf 819754092523339828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438094895) (lf 7010393326728413020168) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10671579275) (lf 102265520603176) (lf 10671579275) (lf 10671579275)) (node (lf 11511308763640348606488) (lf 954863182198259740) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 974871) (lf 113262180548666) (lf 974871) (lf 974871)) (node (lf 17114783987) (lf 7231790286609372577804) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 9463472261) (lf 3473693) (lf 855771900063236116) (lf 9463472261)) (node (lf 1400875) (lf 229392) (lf 1400875) (lf 1400875)) (node (lf 140200551833759) (lf 116558836432926) (lf 140200551833759) (lf 140200551833759)) (node (lf 12986944728738600517712) (lf 855758701561626632) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 81000834017446539126980612) (lf 3359055) (lf 1099008062188847212) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 83565568294936) (lf 16040452267) (lf 16040452267)) (node (lf 119311039013001) (lf 6715425585324827770924) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911015) (lf 1044957720103157796) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108257235091) (lf 107214597963792) (lf 8707908131370195288106) (lf 117108257235091)) (node (lf 134702859460773) (lf 9150485864056349065240) (lf 134702859460773) (lf 134702859460773)) (node (lf 53331750412365) (lf 9371864822732938641460) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773485231) (lf 882793497022201864) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10551960982613777367054) (lf 1116999922052169780) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105015911276715) (lf 927851479636181020) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076798002143725928598) (lf 1117004865827602496) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1121531563521933528) (lf 6936714439023520940044) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 11208302727) (lf 3211559) (lf 765702107344224292) (lf 11208302727)) (node (lf 8633913991695816810658) (lf 139646432772112) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1663171) (lf 927837185984806952) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 855760900584882188) (lf 1892581) (lf 1892581))) (node (node (lf 43432789811215) (lf 3391835) (lf 8781415881189735350308) (lf 43432789811215)) (node (lf 1425580) (lf 783709901133512728) (lf 1425580) (lf 1425580)) (node (lf 13893197963) (lf 113261241024556) (lf 13893197963) (lf 13893197963)) (node (lf 15638241481) (lf 1004406082405629994) (lf 15638241481) (lf 15638241481))) (node (node (lf 10268893331) (lf 927831143637172248) (lf 8560172059089269456956) (lf 10268893331)) (node (lf 135802505322675) (lf 100059182333980) (lf 135802505322675) (lf 135802505322675)) (node (lf 123709085556937) (lf 954863182198341686) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662515) (lf 8560036922513145774088) (lf 16443662515) (lf 16443662515))) (node (node (lf 15033704600) (lf 13087752250) (lf 15033704600) (lf 15033704600)) (node (lf 35738222026781) (lf 783713199668396062) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101272265) (lf 9150503904843137646664) (lf 15101272265) (lf 15101272265)) (node (lf 140204578889919) (lf 8781415867995595816972) (lf 140204578889919) (lf 140204578889919))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 738678309348737038) (lf 155659)) (node (lf 1026915284114751620) (lf 15033720928) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356244527) (lf 6863008537417445982238) (lf 35738356244527) (lf 35738356244527)) (node (lf 1827019) (lf 139651667968076) (lf 1827019) (lf 1827019))) (node (node (lf 900803497552822404) (lf 3359035) (lf 936842191719497770) (lf 900803497552822404)) (node (lf 130304812884139) (lf 1144016568389681168) (lf 130304812884139) (lf 130304812884139)) (node (lf 1630279) (lf 112155286831144) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 1004407180440879124) (lf 7315693637) (lf 7315693637))) (node (node (lf 44531361882121) (lf 3309933) (lf 8707908128071660404772) (lf 44531361882121)) (node (lf 1482805) (lf 95667712540696) (lf 1482805) (lf 1482805)) (node (lf 8117504253868195217548) (lf 954858784151830574) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1639370194860933164) (lf 1071979319478042684) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 119307280490633) (lf 89620801191966) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362510361) (lf 819754091852234780) (lf 4362510361) (lf 4362510361)) (node (lf 9003002018649834406084) (lf 954865381221597242) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1117027414004367540) (lf 8707800026287440527368) (lf 1117027414004367540) (lf 1117027414004367540)))) (node (node (node (lf 7158066364012550996100) (lf 3440913) (lf 7231970431693979353102) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 1116976278524854288) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 69823216672815) (lf 1144001175226941470) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101305045) (lf 139654620758136) (lf 15101305045) (lf 15101305045))) (node (node (lf 13624270987) (lf 3342661) (lf 882809991307231294) (lf 13624270987)) (node (lf 34637770743823) (lf 1117004865827602448) (lf 34637770743823) (lf 34637770743823)) (node (lf 99135754527527676485877828) (lf 1117005965339246632) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892455) (lf 127558315409512) (lf 1892455) (lf 1892455))) (node (node (lf 46730922074131) (lf 3449251) (lf 8781695105466144456742) (lf 46730922074131)) (node (lf 7852171285) (lf 8264979098121896673304) (lf 7852171285) (lf 7852171285)) (node (lf 131405666967751) (lf 837768491032854580) (lf 131405666967751) (lf 131405666967751)) (node (lf 13503584176538449985582) (lf 8707493781512778776584) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 837756402512576650) (lf 123158389325864) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638710399019) (lf 102258876825628) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777863) (lf 136351925076026) (lf 1777863) (lf 1777863)) (node (lf 16577781943) (lf 801728703997820940) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000375941) (lf 3408159) (lf 1062937482922655764) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 10603446288) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1144019321196298398) (lf 139648580960286) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1013431976714764448) (lf 1044957718224109576) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 112711552835723) (lf 3539279) (lf 6936723459416915230756) (lf 112711552835723)) (node (lf 12819226767) (lf 83567178907672) (lf 12819226767) (lf 12819226767)) (node (lf 7969930299079227113608) (lf 819749694476828716) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 1098994318561935396) (lf 1908841) (lf 1908841))) (node (node (lf 117110136316053) (lf 89620398440472) (lf 9002857882564526833714) (lf 117110136316053)) (node (lf 1098981675319574692) (lf 113259898847256) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 53331750412305) (lf 116560312827956) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040960233) (lf 1071944681372106760) (lf 16040960233) (lf 16040960233))) (node (node (lf 105014166282391) (lf 878304194132918326) (lf 105014166282391) (lf 105014166282391)) (node (lf 138001528610987) (lf 1117004865827602460) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901717) (lf 1008919572671742016) (lf 8120901717) (lf 8120901717)) (node (lf 8523833403) (lf 8707601870102859120652) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13355835527) (lf 3162411) (lf 882795697656070180) (lf 13355835527)) (node (lf 1417261) (lf 95661806960656) (lf 1417261) (lf 1417261)) (node (lf 42336097181701) (lf 98960341893160) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876131) (lf 950373879980359692) (lf 1876131) (lf 1876131))) (node (node (lf 81605370651179753903570950) (lf 3408225) (lf 7674647265562168016932) (lf 81605370651179753903570950)) (node (lf 92484965266054652776169490) (lf 83567179005976) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 44535388921869) (lf 136350985551916) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925227) (lf 950373881993625642) (lf 1925227) (lf 1925227))) (node (node (lf 10671546515) (lf 13087473688) (lf 8707800054874742849596) (lf 10671546515)) (node (lf 1107989974220161190) (lf 123151745089564) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1008921229322191048) (lf 1144014369366474806) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007157) (lf 7674611221371986198536) (lf 2007157) (lf 2007157))) (node (node (lf 417827) (lf 116561319460928) (lf 417827) (lf 417827)) (node (lf 35738221977629) (lf 927828389891735582) (lf 35738221977629) (lf 35738221977629)) (node (lf 14564270233) (lf 113263120072776) (lf 14564270233) (lf 14564270233)) (node (lf 1148555360443547838) (lf 7674692288364302270476) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 846764700405825550) (lf 1204357)) (node (lf 30239724216359) (lf 16644333688) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356211743) (lf 9371765731446508404766) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056403) (lf 9150593980134220103758) (lf 2056403) (lf 2056403))) (node (node (lf 109961364447364) (lf 3195197) (lf 1098971778305130538) (lf 109961364447364)) (node (lf 15906218149) (lf 123151745286160) (lf 15906218149) (lf 15906218149)) (node (lf 13893181639) (lf 136347495432232) (lf 13893181639) (lf 13893181639)) (node (lf 6778560549) (lf 122606553661476) (lf 6778560549) (lf 6778560549))) (node (node (lf 1225023080250851336) (lf 3244399) (lf 6936741474914936373286) (lf 1225023080250851336)) (node (lf 7852171315) (lf 7600869289869380583448) (lf 7852171315) (lf 7852171315)) (node (lf 8707854109071898083468) (lf 1144009971319963694) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726061) (lf 1062972120760156228) (lf 15906726061) (lf 15906726061))) (node (node (lf 972865490711134356) (lf 900827138461597726) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8120606745) (lf 927840484519739420) (lf 8120606745) (lf 8120606745)) (node (lf 9003002017000365523092) (lf 9150485882748046737466) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147447) (lf 8781695088973470040072) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2483101701) (lf 3178773) (lf 8781496933888400261134) (lf 2483101701)) (node (lf 57727112241189) (lf 95660598853648) (lf 57727112241189) (lf 57727112241189)) (node (lf 105015911309487) (lf 7822338308443889827870) (lf 105015911309487) (lf 105015911309487)) (node (lf 778319) (lf 950340894362599432) (lf 778319) (lf 778319))) (node (node (lf 1155085) (lf 3424585) (lf 1044942876427747396) (lf 1155085)) (node (lf 61027123585063) (lf 13825064976) (lf 61027123585063) (lf 61027123585063)) (node (lf 128107132035271) (lf 15033172008) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927719) (lf 130856850292846) (lf 7449927719) (lf 7449927719))) (node (node (lf 46732801155093) (lf 3359103) (lf 7231970447087142141994) (lf 46732801155093)) (node (lf 64324987297813) (lf 927825091357048856) (lf 64324987297813) (lf 64324987297813)) (node (lf 131405532684431) (lf 918833285130879028) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943791) (lf 720657313366704136) (lf 16040943791) (lf 16040943791))) (node (node (lf 10478164998020038606868) (lf 918828892922937388) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 94905178124558541550600218) (lf 109955995140124) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023635) (lf 927851479636181056) (lf 2023635) (lf 2023635)) (node (lf 991349) (lf 936836692819181580) (lf 991349) (lf 991349)))) (node (node (node (lf 13221666949) (lf 3522847) (lf 9002749779680795328532) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 4295294992) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 4362592317) (lf 837764092583575592) (lf 4362592317) (lf 4362592317)) (node (lf 876645) (lf 87970326142988) (lf 876645) (lf 876645))) (node (node (lf 918828891447050372) (lf 3424597) (lf 8707610890496253411364) (lf 918828891447050372)) (node (lf 131403384971431) (lf 1116976278524887064) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262142083443753096) (lf 102266124582956) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282128667113555558440) (lf 950362886608748582) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 954862087250813074) (lf 819744752580083736) (lf 9003074055346641010738) (lf 954862087250813074)) (node (lf 1098981675319459988) (lf 136349643374616) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 53331750363153) (lf 139650057355316) (lf 53331750363153) (lf 53331750363153)) (node (lf 1958097) (lf 6567779555349635563528) (lf 1958097) (lf 1958097))) (node (node (lf 8191210140627843104910) (lf 1008906383028650038) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9224227824150620029098) (lf 13825064988) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288921) (lf 1008922871206674496) (lf 6510288921) (lf 6510288921)) (node (lf 16846315707) (lf 7010510422517748121612) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1122313) (lf 3309867) (lf 1071946882005975076) (lf 1122313)) (node (lf 33538124898317) (lf 98960341893136) (lf 33538124898317) (lf 33538124898317)) (node (lf 97926681115943859833552900) (lf 1144013269854748712) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 1099000914021089292) (lf 1990891) (lf 1990891))) (node (node (lf 96217938911367) (lf 3539297) (lf 9002812838871671652388) (lf 96217938911367)) (node (lf 102816619602099) (lf 1008889885857480728) (lf 102816619602099) (lf 102816619602099)) (node (lf 59928820162573) (lf 98967723868206) (lf 59928820162573) (lf 59928820162573)) (node (lf 7181262891) (lf 1062965521945559082) (lf 7181262891) (lf 7181262891))) (node (node (lf 12282159239) (lf 94568939094044) (lf 8781695117560772362300) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 783720896249823260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 679955) (lf 112162400469046) (lf 679955) (lf 679955)) (node (lf 112434528969722038816768052) (lf 7010609499510527197192) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1466531) (lf 1335360) (lf 1466531) (lf 1466531)) (node (lf 11658630518499585720364) (lf 6420241643651337650206) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 778267) (lf 136352864600136) (lf 778267) (lf 778267)) (node (lf 8523817057) (lf 9002857861673805905932) (lf 8523817057) (lf 8523817057))))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 6936714440123032567822) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 17047249022) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823350956063) (lf 9371783745845017919518) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056347) (lf 139651802185806) (lf 2056347) (lf 2056347))) (node (node (lf 2885804043) (lf 3244351) (lf 1098976176351641650) (lf 2885804043)) (node (lf 103915460010125) (lf 918844280247222288) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893165191) (lf 954873077803057192) (lf 13893165191) (lf 13893165191)) (node (lf 15638241445) (lf 122606956314666) (lf 15638241445) (lf 15638241445))) (node (node (lf 82814444134824463330082835) (lf 3482023) (lf 7010609516003201613862) (lf 82814444134824463330082835)) (node (lf 29140480991253) (lf 98966247473176) (lf 29140480991253) (lf 29140480991253)) (node (lf 61028197556295) (lf 9150593962542034059310) (lf 61028197556295) (lf 61028197556295)) (node (lf 1067481769849749676) (lf 1099008066416705644) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 2080612379) (lf 1116979577059827742) (lf 2080612379) (lf 2080612379)) (node (lf 8120508441) (lf 100059853537308) (lf 8120508441) (lf 8120508441)) (node (lf 679959) (lf 9150503897146556252218) (lf 679959) (lf 679959)) (node (lf 16712130803) (lf 7674485122781442850828) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 4630618117) (lf 3424537) (lf 747685509006147604) (lf 4630618117)) (node (lf 2751766537) (lf 109955994845200) (lf 2751766537) (lf 2751766537)) (node (lf 140200551866543) (lf 9150512888952648220702) (lf 140200551866543) (lf 140200551866543)) (node (lf 1827023) (lf 950352988990685192) (lf 1827023) (lf 1827023))) (node (node (lf 42334217707533) (lf 3391821) (lf 1098992669026058320) (lf 42334217707533)) (node (lf 11142328850567594819598) (lf 15033171984) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 114912455598217) (lf 6862972516317008347180) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 1004400584444756004) (lf 16577798375) (lf 16577798375))) (node (node (lf 83418980840614172431630340) (lf 107212584452112) (lf 8781496949281563050026) (lf 83418980840614172431630340)) (node (lf 99517816152213) (lf 10201071640) (lf 99517816152213) (lf 99517816152213)) (node (lf 8781650092566125265038) (lf 12080119860) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718415) (lf 747685508200841224) (lf 17114718415) (lf 17114718415))) (node (node (lf 1302559) (lf 95668450885678) (lf 1302559) (lf 1302559)) (node (lf 138001528627387) (lf 123151745286172) (lf 138001528627387) (lf 138001528627387)) (node (lf 1826967) (lf 13422362688) (lf 1826967) (lf 1826967)) (node (lf 136905641238745) (lf 1098966279404814348) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 2617319431) (lf 3260709) (lf 7674692292762348781588) (lf 2617319431)) (node (lf 102816082649227) (lf 116553870016528) (lf 102816082649227) (lf 102816082649227)) (node (lf 565315) (lf 11543085096) (lf 565315) (lf 565315)) (node (lf 942183) (lf 950352989259120652) (lf 942183) (lf 942183))) (node (node (lf 1171471) (lf 3424599) (lf 7010528450110397169700) (lf 1171471)) (node (lf 131403384938639) (lf 711652308303462424) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893214411) (lf 109962706092076) (lf 13893214411) (lf 13893214411)) (node (lf 16712016103) (lf 1062972118746890278) (lf 16712016103) (lf 16712016103))) (node (node (lf 1677910035) (lf 900809545872900120) (lf 8560145037491505184828) (lf 1677910035)) (node (lf 4228309031) (lf 86865713807388) (lf 4228309031) (lf 4228309031)) (node (lf 14027448525) (lf 9371783759039157452854) (lf 14027448525) (lf 14027448525)) (node (lf 130857723298000) (lf 8707601867903835865096) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10805821592) (lf 1144021519950659638) (lf 10805821592) (lf 10805821592)) (node (lf 9224227823600260169882) (lf 15033171996) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272277) (lf 15033172032) (lf 15101272277) (lf 15101272277)) (node (lf 8523833455) (lf 7010528436916257636364) (lf 8523833455) (lf 8523833455)))) (node (node (node (lf 40134926082057) (lf 3162419) (lf 846768000148668454) (lf 40134926082057)) (node (lf 59927477723173) (lf 1116992771199516688) (lf 59927477723173) (lf 59927477723173)) (node (lf 125908377215173) (lf 12214255656) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990819) (lf 950352989393338382) (lf 1990819) (lf 1990819))) (node (node (lf 927828394254614662) (lf 3178857) (lf 8560136017098110894116) (lf 927828394254614662)) (node (lf 133603213615283) (lf 774702703086764056) (lf 133603213615283) (lf 133603213615283)) (node (lf 130305886871693) (lf 100067235512366) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846282987) (lf 1098994318964588586) (lf 16846282987) (lf 16846282987))) (node (node (lf 1677893641) (lf 10939269148) (lf 7674728344649111994430) (lf 1677893641)) (node (lf 8120623157) (lf 810743593928343580) (lf 8120623157) (lf 8120623157)) (node (lf 1728659) (lf 8265096208204882935862) (lf 1728659) (lf 1728659)) (node (lf 136905641320629) (lf 8707709954294892953608) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 88255274414894044227608610) (lf 13423370312) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 103916332548268) (lf 6862972508620426952734) (lf 103916332548268) (lf 103916332548268)) (node (lf 614427) (lf 113263388508236) (lf 614427) (lf 614427)) (node (lf 3162371) (lf 7674728317161321299980) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 9003056020057410568204) (lf 155653)) (node (lf 125906229436549) (lf 14228676692) (lf 125906229436549) (lf 125906229436549)) (node (lf 12685050028) (lf 7822230222052832739358) (lf 12685050028) (lf 12685050028)) (node (lf 1810635) (lf 123158993305676) (lf 1810635) (lf 1810635))) (node (node (lf 110511187370119) (lf 3178809) (lf 801734202898137130) (lf 110511187370119)) (node (lf 11611234445) (lf 1008908577555300368) (lf 11611234445) (lf 11611234445)) (node (lf 8412634141899923931268) (lf 12482723880) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 1062972117136277518) (lf 7047258181) (lf 7047258181))) (node (node (lf 9346855575561) (lf 3178861) (lf 8560226089090658467876) (lf 9346855575561)) (node (lf 8929043885775664726162) (lf 7379481339386699038744) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886822541) (lf 9371783754641110941742) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 1004407183125233724) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 88520954929289) (lf 1335324) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120623145) (lf 1116988373152940060) (lf 8120623145) (lf 8120623145)) (node (lf 102762974726248130400632852) (lf 139650191573046) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134705544077493) (lf 8560145008904202862600) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1597579) (lf 3326223) (lf 6936777490517815869454) (lf 1597579)) (node (lf 819750800901554310) (lf 918817891967762448) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 69823216705583) (lf 1008893184392560670) (lf 69823216705583) (lf 69823216705583)) (node (lf 6241820749) (lf 136354475212896) (lf 6241820749) (lf 6241820749))) (node (node (lf 13624254603) (lf 3227973) (lf 1062952876890751036) (lf 13624254603)) (node (lf 34637770743847) (lf 1144024264971190288) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535120437257) (lf 1008918473160097832) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 116011631378500) (lf 16443547813) (lf 16443547813))) (node (node (lf 12013756563) (lf 3309941) (lf 8781496947082539794470) (lf 12013756563)) (node (lf 7852236853) (lf 9371765728147973521432) (lf 7852236853) (lf 7852236853)) (node (lf 100949364644900102929432590) (lf 9150404814656219037748) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13503584176538450182222) (lf 7231754255613330292744) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 12550660251) (lf 107214866432040) (lf 12550660251) (lf 12550660251)) (node (lf 11511308769137906745368) (lf 1116992771199516700) (lf 11511308769137906745368) (lf 11511308769137906745368)) (node (lf 103367511432038938879508502) (lf 9371873833230728282170) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577880247) (lf 738678309214519308) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10000343173) (lf 3490077) (lf 882793497827508244) (lf 10000343173)) (node (lf 32438747504683) (lf 139646432673808) (lf 32438747504683) (lf 32438747504683)) (node (lf 140200551768223) (lf 123155906297886) (lf 140200551768223) (lf 140200551768223)) (node (lf 123709622460577) (lf 1004407179635572744) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 81000834017453136398098442) (lf 3408207) (lf 1099009161700474990) (lf 81000834017453136398098442)) (node (lf 12819226791) (lf 774702701744455704) (lf 12819226791) (lf 12819226791)) (node (lf 128107132035209) (lf 810742495222071340) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 1062965521542905892) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136283283) (lf 13086752784) (lf 9003074050948594499626) (lf 117110136283283)) (node (lf 134702859460757) (lf 109961363914776) (lf 134702859460757) (lf 134702859460757)) (node (lf 44535523155985) (lf 9150512901047276126260) (lf 44535523155985) (lf 44535523155985)) (node (lf 140203773452495) (lf 936836692550746120) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 86441664369572064459407374) (lf 12080930868) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105015911276699) (lf 1117002666804314140) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777753) (lf 13690830912) (lf 1777753) (lf 1777753)) (node (lf 136905708339416) (lf 7010501415318493364236) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 13355786375) (lf 3227943) (lf 801730904363253796) (lf 13355786375)) (node (lf 8633859947400709554314) (lf 1008900880973791248) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1613893) (lf 1008901980485435432) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 950363984375562252) (lf 1925349) (lf 1925349))) (node (node (lf 43433863553039) (lf 3539291) (lf 9002776810074652622884) (lf 43433863553039)) (node (lf 1466419) (lf 810731499300388888) (lf 1466419) (lf 1466419)) (node (lf 15772246155) (lf 116559775957036) (lf 15772246155) (lf 15772246155)) (node (lf 136904835899593) (lf 950363986388828202) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10671562903) (lf 954870333587488792) (lf 8707746011679214305340) (lf 10671562903)) (node (lf 135801968418983) (lf 102258474024988) (lf 135801968418983) (lf 135801968418983)) (node (lf 14027432137) (lf 1008906378532094006) (lf 14027432137) (lf 14027432137)) (node (lf 16577880243) (lf 8707610875103090622472) (lf 16577880243) (lf 16577880243))) (node (node (lf 303139) (lf 109964249595968) (lf 303139) (lf 303139)) (node (lf 33539064504349) (lf 810734797835272222) (lf 33539064504349) (lf 33539064504349)) (node (lf 16711950553) (lf 112163608428616) (lf 16711950553) (lf 16711950553)) (node (lf 140204578824383) (lf 9002812825677532119052) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326211) (lf 747685508603494414) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 15033983072) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 35738356244511) (lf 819741997895434270) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056415) (lf 9150539936938691559502) (lf 2056415) (lf 2056415))) (node (node (lf 109960357789828) (lf 3391803) (lf 1044928582776586282) (lf 109960357789828)) (node (lf 130303739125901) (lf 109955995140112) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302198343) (lf 113254932676648) (lf 5302198343) (lf 5302198343)) (node (lf 7315693605) (lf 950367283447365652) (lf 7315693605) (lf 7315693605))) (node (node (lf 1224988445433233416) (lf 3342701) (lf 8781695104366632828964) (lf 1224988445433233416)) (node (lf 4094074931) (lf 6715425574329711493144) (lf 4094074931) (lf 4094074931)) (node (lf 8707800064226900869260) (lf 1008901980485582894) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13429720636300764741676) (lf 1044957721847988286) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 119307817394313) (lf 819744752982736926) (lf 119307817394313) (lf 119307817394313)) (node (lf 8120705077) (lf 837768490630152220) (lf 8120705077) (lf 8120705077)) (node (lf 8117540287063797563540) (lf 1116994970222854202) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1103514964915290292) (lf 8781587002582412951560) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1089541) (lf 3457297) (lf 7674692289463813898254) (lf 1089541)) (node (lf 8486322024707295297670) (lf 10200743952) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823216672799) (lf 9150485867354883948574) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305037) (lf 116009886015530) (lf 15101305037) (lf 15101305037))) (node (node (lf 11476885643) (lf 3293511) (lf 1062953976402378814) (lf 11476885643)) (node (lf 61027123585067) (lf 13690830864) (lf 61027123585067) (lf 61027123585067)) (node (lf 99135164195684672269221896) (lf 1144027563506122792) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 129756533358700) (lf 7449944167) (lf 7449944167))) (node (node (lf 46731190509587) (lf 3187075) (lf 6936777505910978658346) (lf 46731190509587)) (node (lf 33538661720085) (lf 102264782405656) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912858267791) (lf 9150422829054728552500) (lf 114912858267791) (lf 114912858267791)) (node (lf 13503584176538181550126) (lf 720654014831771656) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 33537050976269) (lf 1335336) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064487979) (lf 1116994970222805020) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023641) (lf 9372062984415078187066) (lf 2023641) (lf 2023641)) (node (lf 9372063017957968363702) (lf 846764700271607820) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 11074117765) (lf 3440927) (lf 1098966279941685268) (lf 11074117765)) (node (lf 90068884532267570048622626) (lf 1144001175226662928) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1144019321196232862) (lf 783720896249823272) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1013431976714698912) (lf 1062972116733624328) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 112711552835717) (lf 3244369) (lf 7010510435711887654948) (lf 112711552835717)) (node (lf 16040583343) (lf 900803493189877784) (lf 16040583343) (lf 16040583343)) (node (lf 8560226109437932765320) (lf 7527091331768779194412) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500509225) (lf 1099000915631702052) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 117110136283269) (lf 107212584484888) (lf 9002893911361545863218) (lf 117110136283269)) (node (lf 1098981675319574676) (lf 8265096191712208519192) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53331750395977) (lf 9371900851529957670964) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958125) (lf 1098966279136378888) (lf 1958125) (lf 1958125))) (node (node (lf 105014166282383) (lf 900827140072210486) (lf 105014166282383) (lf 105014166282383)) (node (lf 102816351084699) (lf 13690830876) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385241) (lf 1117005965339246656) (lf 5973385241) (lf 5973385241)) (node (lf 17114816755) (lf 8781388846397831544844) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 11208417415) (lf 3195179) (lf 936838893184614436) (lf 11208417415)) (node (lf 33538124898341) (lf 900815587817930768) (lf 33538124898341) (lf 33538124898341)) (node (lf 97926681115943860034904130) (lf 1008905279020367912) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925351) (lf 1044957718492545036) (lf 1925351) (lf 1925351))) (node (node (lf 81605370723237347941498886) (lf 3440993) (lf 8560090981101837107236) (lf 81605370723237347941498886)) (node (lf 92487031319406406334308386) (lf 900803493189976088) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 59928551710789) (lf 9372062976718496792620) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976939) (lf 1004417077522071594) (lf 7449976939) (lf 7449976939))) (node (node (lf 12282159251) (lf 1144021517937393688) (lf 8781587031169715273788) (lf 12282159251)) (node (lf 1107989974220161174) (lf 136347495235612) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728595) (lf 109963377180726) (lf 1728595) (lf 1728595)) (node (lf 64329148440629) (lf 6936777487219280986120) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1351843) (lf 123156241842240) (lf 1351843) (lf 1351843)) (node (lf 35738221912093) (lf 1116979577059868702) (lf 35738221912093) (lf 35738221912093)) (node (lf 16711884953) (lf 116561655005256) (lf 16711884953) (lf 16711884953)) (node (lf 1148555359906676926) (lf 8560136003903971360780) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1335429) (lf 3293449) (lf 855771899660582926) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 16643981379) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823350956087) (lf 837756396404949022) (lf 69823350956087) (lf 69823350956087)) (node (lf 1728667) (lf 123159127523406) (lf 1728667) (lf 1728667))) (node (node (lf 1138699) (lf 3244349) (lf 846774597218435122) (lf 1138699)) (node (lf 12684992653) (lf 136347495432208) (lf 12684992653) (lf 12684992653)) (node (lf 15503794375) (lf 524328) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 116009618112550) (lf 15906709733) (lf 15906709733))) (node (node (lf 1225023080250834952) (lf 3285391) (lf 7010528451209908797478) (lf 1225023080250834952)) (node (lf 33538661834789) (lf 7822230218754297856024) (lf 33538661834789) (lf 33538661834789)) (node (lf 1695823) (lf 9150512897748741242926) (lf 1695823) (lf 1695823)) (node (lf 15906676941) (lf 1062977070374420584) (lf 15906676941) (lf 15906676941))) (node (node (lf 972861642219094152) (lf 918841536971112478) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362412057) (lf 1116991671687872540) (lf 4362412057) (lf 4362412057)) (node (lf 729159) (lf 109963645616186) (lf 729159) (lf 729159)) (node (lf 7986896951) (lf 6051171644292049518604) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 7674701296663068655630) (lf 4630585349)) (node (lf 2751782921) (lf 98959536390160) (lf 2751782921) (lf 2751782921)) (node (lf 105015911309471) (lf 9150503881753393463326) (lf 105015911309471) (lf 105015911309471)) (node (lf 1040479) (lf 116009215262728) (lf 1040479) (lf 1040479))) (node (node (lf 15944059559941) (lf 3457353) (lf 1062957274937262148) (lf 15944059559941)) (node (lf 61026049777679) (lf 1144027563506122768) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614601) (lf 16643981352) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798631) (lf 1004393987374891044) (lf 7986798631) (lf 7986798631))) (node (node (lf 46731190509573) (lf 3383707) (lf 7674692304856976687146) (lf 46731190509573)) (node (lf 103915996995749) (lf 954846689523925016) (lf 103915996995749) (lf 103915996995749)) (node (lf 8781650092566125297862) (lf 927840484519837748) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718439) (lf 6936642379230459625480) (lf 17114718439) (lf 17114718439))) (node (node (lf 10478164998020038606860) (lf 11544059948) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 105016045559987) (lf 112155286831132) (lf 105016045559987) (lf 105016045559987)) (node (lf 1728663) (lf 954873077803057216) (lf 1728663) (lf 1728663)) (node (lf 8121131113) (lf 1044923083876270092) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 13221798021) (lf 3178789) (lf 6936777493816350752788) (lf 13221798021)) (node (lf 102816082665643) (lf 109955994943504) (lf 102816082665643) (lf 102816082665643)) (node (lf 4362592317) (lf 94562295316520) (lf 4362592317) (lf 4362592317)) (node (lf 942181) (lf 122606285062156) (lf 942181) (lf 942181))) (node (node (lf 112161729912970) (lf 3473749) (lf 8781397866791225835556) (lf 112161729912970)) (node (lf 105015105904783) (lf 10200776728) (lf 105015105904783) (lf 105015105904783)) (node (lf 1663051) (lf 1116987273641459756) (lf 1663051) (lf 1663051)) (node (lf 108807751456828358694338600) (lf 1004406082137194534) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 954862087049461892) (lf 878304192119652376) (lf 9003083062545895768114) (lf 954862087049461892)) (node (lf 1499191) (lf 139648178307096) (lf 1499191) (lf 1499191)) (node (lf 12396576851988690042896) (lf 837769590544482358) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1941737) (lf 6936714436824497684488) (lf 1941737) (lf 1941737))) (node (node (lf 8191210140627843072142) (lf 1008913531129298998) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9224227824150620029082) (lf 1144027563506122780) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120901705) (lf 1117009263874179136) (lf 8120901705) (lf 8120901705)) (node (lf 16846250171) (lf 7674593209172499939340) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 22541666230281) (lf 3326251) (lf 1098968479770247204) (lf 22541666230281)) (node (lf 59927477723179) (lf 1116991671687872528) (lf 59927477723179) (lf 59927477723179)) (node (lf 117111747322053) (lf 100059853537320) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 122606285078542) (lf 1925315) (lf 1925315))) (node (node (lf 113810124955783) (lf 3162467) (lf 7010609514903689986084) (lf 113810124955783)) (node (lf 100617462112403) (lf 1116976278524985368) (lf 100617462112403) (lf 100617462112403)) (node (lf 59928551661581) (lf 6863008546213539004462) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 1062972119015325738) (lf 16040960235) (lf 16040960235))) (node (node (lf 6715326495144419672198) (lf 100066497314844) (lf 9003056046445689634876) (lf 6715326495144419672198)) (node (lf 4362526773) (lf 810742494416699420) (lf 4362526773) (lf 4362526773)) (node (lf 1745107) (lf 9371864823832450269238) (lf 1745107) (lf 1745107)) (node (lf 13724904574675183108148) (lf 7231970428395444469768) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1351717) (lf 548928) (lf 1351717) (lf 1351717)) (node (lf 11658630518499585720348) (lf 7527046288075924013086) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 680011) (lf 9372062992111659581512) (lf 680011) (lf 680011)) (node (lf 8523817025) (lf 7674701295563557027852) (lf 8523817025) (lf 8523817025))))) (node (node (node (node (lf 1335431) (lf 3260685) (lf 8707601871202370748430) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 83564762955792) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638576148527) (lf 900806791725056030) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956932425629850) (lf 9150593983432754987092) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 5033287691) (lf 3350935) (lf 855787294031331388) (lf 5033287691)) (node (lf 130303739076749) (lf 954873077803057168) (lf 130303739076749) (lf 130303739076749)) (node (lf 15503777927) (lf 1008916274136809512) (lf 15503777927) (lf 15503777927)) (node (lf 16443613413) (lf 122607493185586) (lf 16443613413) (lf 16443613413))) (node (node (lf 10134659219) (lf 3178869) (lf 7231970444888118886438) (lf 10134659219)) (node (lf 64324987412517) (lf 819738699360550936) (lf 64324987412517) (lf 64324987412517)) (node (lf 61028197556239) (lf 123156980039726) (lf 61028197556239) (lf 61028197556239)) (node (lf 1957999) (lf 720652915320127496) (lf 1957999) (lf 1957999))) (node (node (lf 3959660571) (lf 1116979577060089886) (lf 3959660571) (lf 3959660571)) (node (lf 11511056562061215858712) (lf 900819985864507420) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 778311) (lf 112162668904506) (lf 778311) (lf 778311)) (node (lf 17114800375) (lf 8707502790911056789516) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 2483200005) (lf 3375389) (lf 765699907515662356) (lf 2483200005)) (node (lf 7046766629) (lf 112155286536208) (lf 7046766629) (lf 7046766629)) (node (lf 140200551866527) (lf 113260301500446) (lf 140200551866527) (lf 140200551866527)) (node (lf 2089183) (lf 1004400582565707784) (lf 2089183) (lf 2089183))) (node (node (lf 42334217805837) (lf 3457357) (lf 1062977066146562152) (lf 42334217805837)) (node (lf 11745452199) (lf 16643981328) (lf 11745452199) (lf 11745452199)) (node (lf 119310502109321) (lf 783720897457799212) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257863) (lf 950362886474530852) (lf 15638257863) (lf 15638257863))) (node (node (lf 83418980840616371454885892) (lf 10938974224) (lf 9002857878166480322602) (lf 83418980840616371454885892)) (node (lf 134702322573477) (lf 1143997876692058136) (lf 134702322573477) (lf 134702322573477)) (node (lf 8781650092016033906830) (lf 109963242962996) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718383) (lf 765699906710355976) (lf 17114718383) (lf 17114718383))) (node (node (lf 10551960965571011592206) (lf 11678277678) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 103916399648939) (lf 136347495432220) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023623) (lf 1144024264971190336) (lf 2023623) (lf 2023623)) (node (lf 1121531563521933528) (lf 6125057699778824273932) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 2617368583) (lf 3309861) (lf 9002857866071852417044) (lf 2617368583)) (node (lf 129205167055019) (lf 123151745089552) (lf 129205167055019) (lf 129205167055019)) (node (lf 581699) (lf 837765192095219752) (lf 581699) (lf 581699)) (node (lf 942187) (lf 1004396184787566604) (lf 942187) (lf 942187))) (node (node (lf 43431850270731) (lf 3473751) (lf 7674611236765148987428) (lf 43431850270731)) (node (lf 131404458745999) (lf 7600770210677578252312) (lf 131404458745999) (lf 131404458745999)) (node (lf 15772262603) (lf 7600977387255553949740) (lf 15772262603) (lf 15772262603)) (node (lf 15638257865) (lf 1071979318001647654) (lf 15638257865) (lf 15638257865))) (node (node (lf 2080579607) (lf 900827138058944536) (lf 8707718990081450033212) (lf 2080579607)) (node (lf 34638307680295) (lf 900806791724777500) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085573321) (lf 900819985864589366) (lf 123709085573321) (lf 123709085573321)) (node (lf 1990771) (lf 8781388844198808289288) (lf 1990771) (lf 1990771))) (node (node (lf 123156108132504) (lf 102265520652346) (lf 123156108132504) (lf 123156108132504)) (node (lf 1548349) (lf 16643981340) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 1144037459110920256) (lf 14564368585) (lf 14564368585)) (node (lf 8523735103) (lf 7674611223571009454092) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 79790579942186610048679940) (lf 3195187) (lf 882796797167697958) (lf 79790579942186610048679940)) (node (lf 59926403915789) (lf 12214255632) (lf 59926403915789) (lf 59926403915789)) (node (lf 125908377247941) (lf 1144014369366392872) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 1004396184921784334) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 927837190347636870) (lf 3211625) (lf 8707709969688055742500) (lf 927837190347636870)) (node (lf 102816619585683) (lf 94568200896536) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912724033677) (lf 9371765740242601426990) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943819) (lf 1004407182454145074) (lf 16040943819) (lf 16040943819))) (node (node (lf 5972893717) (lf 13086752796) (lf 8560172060188781084734) (lf 5972893717)) (node (lf 4362526761) (lf 837765192095219740) (lf 4362526761) (lf 4362526761)) (node (lf 1744981) (lf 116560447045686) (lf 1744981) (lf 1744981)) (node (lf 134706483601589) (lf 8781496930589865377800) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 88255274378863047984037892) (lf 13691805772) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103916332548268) (lf 783713200876404766) (lf 103916332548268) (lf 103916332548268)) (node (lf 1007643) (lf 9150539935839179931724) (lf 1007643) (lf 1007643)) (node (lf 3187075) (lf 8560226075896518934540) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90119) (lf 3285391) (lf 8781713105571002810380) (lf 90119)) (node (lf 810742502000967812) (lf 1117015863829921888) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1564735) (lf 9150395795362336374814) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 136353133035596) (lf 2056413) (lf 2056413))) (node (node (lf 110511187370117) (lf 3211577) (lf 846770199171924010) (lf 110511187370117)) (node (lf 15906218155) (lf 1116994970222805008) (lf 15906218155) (lf 15906218155)) (node (lf 8412670170696942895236) (lf 1144016568389681192) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 1071979316391034894) (lf 7047258149) (lf 7047258149))) (node (node (lf 44531361898509) (lf 3195245) (lf 8707800041680603316260) (lf 44531361898509)) (node (lf 8929061900174174208146) (lf 7600842268271616311320) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 130306960629901) (lf 900815587818078254) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941613) (lf 1062965523153518652) (lf 1941613) (lf 1941613))) (node (node (lf 88520954912905) (lf 548892) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120623129) (lf 11677319196) (lf 8120623129) (lf 8120623129)) (node (lf 134705007206549) (lf 900822184887844922) (lf 134705007206549) (lf 134705007206549)) (node (lf 1117027414004498644) (lf 7674728314962298044424) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 1335443) (lf 3375377) (lf 9002812826777043746830) (lf 1335443)) (node (lf 1035927981531652258) (lf 954846689523597328) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 69823216705567) (lf 1116979577060065310) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241820701) (lf 9372063005305799114848) (lf 6241820701) (lf 6241820701))) (node (node (lf 10403045515) (lf 3260741) (lf 1071960076145508412) (lf 10403045515)) (node (lf 25841409253391) (lf 927853678659469328) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729259970569) (lf 13690830888) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 116012436684880) (lf 15369543845) (lf 15369543845))) (node (node (lf 7748434236364146507923) (lf 3342709) (lf 8707718977986822127654) (lf 7748434236364146507923)) (node (lf 3557072917) (lf 837753097870065688) (lf 3557072917) (lf 3557072917)) (node (lf 100949364644899552838074382) (lf 100067638165556) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13503584176538450182190) (lf 7674476113383164837896) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 12550627475) (lf 10939269160) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 12214255644) (lf 1531963) (lf 1531963)) (node (lf 1777875) (lf 116560715481146) (lf 1777875) (lf 1777875)) (node (lf 17114783975) (lf 747685508469276684) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11074084997) (lf 3522845) (lf 936836693356052500) (lf 11074084997)) (node (lf 25841543503883) (lf 86865713807376) (lf 25841543503883) (lf 25841543503883)) (node (lf 860289795624386718) (lf 136350046027806) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1013431976714764496) (lf 950373879711924232) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 81000834017453136196747268) (lf 3440975) (lf 6272640672762163413028) (lf 81000834017453136196747268)) (node (lf 11745419407) (lf 810731499300290584) (lf 11745419407) (lf 11745419407)) (node (lf 128107668906121) (lf 7527082324569524437036) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 1062972118612672548) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516071190661) (lf 1335312) (lf 7010609522600271380530) (lf 99516071190661)) (node (lf 134702322458773) (lf 9150503878454858579992) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750412361) (lf 113261777895476) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773452463) (lf 1044923083607834632) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88521357615247) (lf 13087703092) (lf 88521357615247) (lf 88521357615247)) (node (lf 138001528610995) (lf 13422362652) (lf 138001528610995) (lf 138001528610995)) (node (lf 6510288981) (lf 1144026463994478656) (lf 6510288981) (lf 6510288981)) (node (lf 136905574121688) (lf 7674584201973245181964) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 10134610055) (lf 3260711) (lf 846766900637040676) (lf 10134610055)) (node (lf 8633913990596238000266) (lf 11543085072) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 46734412161093) (lf 11677319208) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 1004407179904008204) (lf 1990885) (lf 1990885))) (node (node (lf 43433863667727) (lf 3318163) (lf 6936777502612443775012) (lf 43433863667727)) (node (lf 32439284441139) (lf 819738698689347608) (lf 32439284441139) (lf 32439284441139)) (node (lf 8634004080183119200394) (lf 9150593961442522431532) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712016073) (lf 1004407181917274154) (lf 16712016073) (lf 16712016073))) (node (node (lf 10268893319) (lf 1008913529116033048) (lf 8781532987974186729532) (lf 10268893319)) (node (lf 135802505322663) (lf 4295295004) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101206733) (lf 1116992771199598646) (lf 15101206733) (lf 15101206733)) (node (lf 16846315699) (lf 8781397851398063046664) (lf 16846315699) (lf 16846315699))) (node (node (lf 319523) (lf 112163272884288) (lf 319523) (lf 319523)) (node (lf 33539064438813) (lf 837756396002148382) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101272217) (lf 7822347338732888768584) (lf 15101272217) (lf 15101272217)) (node (lf 140204310388927) (lf 7010609501709550452748) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 765699907113009166) (lf 1106053)) (node (lf 8412526040113556504708) (lf 1144037463741677664) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823350956091) (lf 9150404802561591132190) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826971) (lf 116562057658446) (lf 1826971) (lf 1826971))) (node (node (lf 900803497552822404) (lf 3506491) (lf 1062942981286101034) (lf 900803497552822404)) (node (lf 12684992677) (lf 112155286831120) (lf 12684992677) (lf 12684992677)) (node (lf 4899528711) (lf 116553870213160) (lf 4899528711) (lf 4899528711)) (node (lf 7852564549) (lf 1062972117538930708) (lf 7852564549) (lf 7852564549))) (node (node (lf 10035389073414974177288) (lf 3162479) (lf 9003056033251550101540) (lf 10035389073414974177288)) (node (lf 3557187621) (lf 810731500105793560) (lf 3557187621) (lf 3557187621)) (node (lf 8707854109071898132620) (lf 1116988373153087534) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13429720636300764741676) (lf 1062972120357503038) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 720660063086346376) (lf 878301993499017246) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3557105689) (lf 98960341893148) (lf 3557105689) (lf 3557105689)) (node (lf 9003002018649834406036) (lf 12482773050) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1117027413064843444) (lf 9002947931467330224136) (lf 1117027413064843444) (lf 1117027413064843444)))) (node (node (node (lf 872488965) (lf 3522833) (lf 8560136005003482988558) (lf 872488965)) (node (lf 2751782949) (lf 86863432089616) (lf 2751782949) (lf 2751782949)) (node (lf 69823216607263) (lf 109961766567966) (lf 69823216607263) (lf 69823216607263)) (node (lf 14832804045) (lf 630578720192692232) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624500363) (lf 3375433) (lf 1098982773421408318) (lf 13624500363)) (node (lf 61026049810447) (lf 1144026463994478608) (lf 61026049810447) (lf 61026049810447)) (node (lf 99135754527527676485877768) (lf 1117009263874179112) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274535) (lf 129757338665068) (lf 7047274535) (lf 7047274535))) (node (node (lf 29139004497941) (lf 3219847) (lf 9002812842170206535722) (lf 29139004497941)) (node (lf 64325524299813) (lf 900803493190172696) (lf 64325524299813) (lf 64325524299813)) (node (lf 113813078204559) (lf 102266661453876) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718443) (lf 6936615357632695353352) (lf 17114718443) (lf 17114718443))) (node (node (lf 10478020865789331144716) (lf 1597480) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 34638576115755) (lf 12482723868) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777815) (lf 139650460008506) (lf 1777815) (lf 1777815)) (node (lf 2039929) (lf 855771899526365196) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221601413) (lf 3473695) (lf 6567779561946705330196) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 95660598951952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1144019320927797406) (lf 810742494416699432) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1013431976446263456) (lf 1004380791624548364) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 94567463469188) (lf 3375445) (lf 7674593222366639472676) (lf 94567463469188)) (node (lf 16040452239) (lf 918817891967795224) (lf 16040452239) (lf 16040452239)) (node (lf 8560262138234951729288) (lf 100067101294636) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282196222757368004680) (lf 950352991003951142) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 810731505810817156) (lf 878288798956634136) (lf 9002947954557074407474) (lf 810731505810817156)) (node (lf 1098977826827436180) (lf 116558433779736) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 44535388905489) (lf 123157382692916) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040927441) (lf 6125057697579801018376) (lf 16040927441) (lf 16040927441))) (node (node (lf 8191075032088930599054) (lf 918841538581725238) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 138001260109995) (lf 1144026463994478620) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288969) (lf 13825065024) (lf 6510288969) (lf 6510288969)) (node (lf 17114816747) (lf 9002749775282748817420) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13356032135) (lf 3244331) (lf 1044925284241702948) (lf 13356032135)) (node (lf 24741897609229) (lf 1116988373152940048) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681079912863791333380) (lf 1116991671687872552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 1062972117002059788) (lf 1990887) (lf 1990887))) (node (node (lf 96217938911371) (lf 3473761) (lf 8707664933691781955620) (lf 96217938911371)) (node (lf 92487031301390908245950482) (lf 918817891967893528) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 59928820162629) (lf 139649520484396) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742763) (lf 1044951123436044330) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671546503) (lf 89620801110044) (lf 9002947960054632546364) (lf 10671546503)) (node (lf 1107986125593821334) (lf 327708) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 696403) (lf 9371846809433940754486) (lf 696403) (lf 696403)) (node (lf 66528305913909) (lf 7674647250169005228040) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1368227) (lf 123158389325888) (lf 1368227) (lf 1368227)) (node (lf 33538661785629) (lf 10603528222) (lf 33538661785629) (lf 33538661785629)) (node (lf 761931) (lf 9371900862525073948744) (lf 761931) (lf 761931)) (node (lf 1148553160883421374) (lf 8707709956493916209164) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 1062937482520002574) (lf 1597573)) (node (lf 88859811120685952419553314) (lf 16644595832) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35738356146207) (lf 9150422816960100646942) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056395) (lf 136353267253326) (lf 2056395) (lf 2056395))) (node (node (lf 1006739467) (lf 3277117) (lf 882803394237464626) (lf 1006739467)) (node (lf 15906349229) (lf 524304) (lf 15906349229) (lf 15906349229)) (node (lf 13490512007) (lf 139646432968744) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 122606687879206) (lf 16443580645) (lf 16443580645))) (node (node (lf 1204243) (lf 3309935) (lf 6936777503711955402790) (lf 1204243)) (node (lf 33538661834773) (lf 8264952076524132401176) (lf 33538661834773) (lf 33538661834773)) (node (lf 44535523139599) (lf 113261375242286) (lf 44535523139599) (lf 44535523139599)) (node (lf 15906676909) (lf 1071984269629177960) (lf 15906676909) (lf 15906676909))) (node (node (lf 972865490711134344) (lf 954870333990141982) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8120705065) (lf 12080021532) (lf 8120705065) (lf 8120705065)) (node (lf 729111) (lf 9371846811632964010042) (lf 729111) (lf 729111)) (node (lf 8523800679) (lf 6272532573176966791180) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1409392645) (lf 3293461) (lf 8707800029585975410702) (lf 1409392645)) (node (lf 7046766631) (lf 100059182235664) (lf 7046766631) (lf 7046766631)) (node (lf 140200551866551) (lf 112160789856286) (lf 140200551866551) (lf 140200551866551)) (node (lf 778271) (lf 122606285029384) (lf 778271) (lf 778271))) (node (node (lf 24740957921293) (lf 3342667) (lf 1098986071956291652) (lf 24740957921293)) (node (lf 61027123585039) (lf 14227767312) (lf 61027123585039) (lf 61027123585039)) (node (lf 128106595147913) (lf 1144050653250650152) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 950352990869733412) (lf 6912794663) (lf 6912794663))) (node (node (lf 46732801187861) (lf 3473791) (lf 8560136020396645777450) (lf 46732801187861)) (node (lf 103915996995733) (lf 1008889885857677336) (lf 103915996995733) (lf 103915996995733)) (node (lf 8191291231262545068174) (lf 954862082686713908) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911055) (lf 7674512142180183867400) (lf 16040911055) (lf 16040911055))) (node (node (lf 85837127663780156267462668) (lf 13087637548) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 105016045559979) (lf 113254932676636) (lf 105016045559979) (lf 105016045559979)) (node (lf 1827015) (lf 1008916274136809536) (lf 1827015) (lf 1827015)) (node (lf 991337) (lf 1062937482385784844) (lf 991337) (lf 991337)))) (node (node (node (lf 1105927) (lf 3195173) (lf 9002812830075578630164) (lf 1105927)) (node (lf 102815948431499) (lf 112155286634512) (lf 102815948431499) (lf 102815948431499)) (node (lf 532543) (lf 918828887084204072) (lf 532543) (lf 532543)) (node (lf 827459) (lf 1004392886252634124) (lf 827459) (lf 827459))) (node (node (lf 918828891447050372) (lf 3539285) (lf 6567806592340562624548) (lf 918828891447050372)) (node (lf 131403384971407) (lf 6420178589958019465240) (lf 131403384971407) (lf 131403384971407)) (node (lf 5302231115) (lf 11543248940) (lf 5302231115) (lf 5302231115)) (node (lf 13282196222757367775272) (lf 1004407181648838694) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 954862087250813060) (lf 89620398735384) (lf 7231979464182001549372) (lf 954862087250813060)) (node (lf 4228309043) (lf 86864103194652) (lf 4228309043) (lf 4228309043)) (node (lf 114912858317001) (lf 9150422830154240180278) (lf 114912858317001) (lf 114912858317001)) (node (lf 1941713) (lf 7674584199774221926408) (lf 1941713) (lf 1941713))) (node (node (lf 8191210140077751713934) (lf 12215148598) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224227824150619963546) (lf 1117009263874179100) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973286937) (lf 14227767360) (lf 5973286937) (lf 5973286937)) (node (lf 1144052310303654074) (lf 8707610877302113878028) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 40133852274697) (lf 3457327) (lf 765703206855852070) (lf 40133852274697)) (node (lf 59926403964941) (lf 12080021520) (lf 59926403964941) (lf 59926403964941)) (node (lf 125907840344261) (lf 927841584031383592) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 1004392886386851854) (lf 1925283) (lf 1925283))) (node (node (lf 113811198828687) (lf 3195235) (lf 7231970443788607258660) (lf 113811198828687)) (node (lf 133602945179827) (lf 10200875032) (lf 133602945179827) (lf 133602945179827)) (node (lf 100344827939109294114947140) (lf 819750793988456494) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846266603) (lf 1071972721200316458) (lf 16846266603) (lf 16846266603))) (node (node (lf 1253401) (lf 100060054863900) (lf 8781713131959281877052) (lf 1253401)) (node (lf 3691421737) (lf 918828887084204060) (lf 3691421737) (lf 3691421737)) (node (lf 1728707) (lf 9150512902146787754038) (lf 1728707) (lf 1728707)) (node (lf 13724918087123332661300) (lf 7674692286165279014920) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 24741763391493) (lf 1597504) (lf 24741763391493) (lf 24741763391493)) (node (lf 11658630518499183001628) (lf 94568603549726) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 679963) (lf 139651399532616) (lf 679963) (lf 679963)) (node (lf 8523620417) (lf 8560145011103226118156) (lf 8523620417) (lf 8523620417))))) (node (node (node (node (lf 1597575) (lf 3293453) (lf 6936723447322287325198) (lf 1597575)) (node (lf 100617059360903) (lf 783709901133381648) (lf 100617059360903) (lf 100617059360903)) (node (lf 34638576148511) (lf 918821190502973470) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321749) (lf 123159530176596) (lf 6510321749) (lf 6510321749))) (node (node (lf 9597722763) (lf 3547567) (lf 882808891795603516) (lf 9597722763)) (node (lf 130304812884109) (lf 1008916274136809488) (lf 130304812884109) (lf 130304812884109)) (node (lf 8486430125394151096454) (lf 1117002666804314152) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676933) (lf 116011094507580) (lf 15906676933) (lf 15906676933))) (node (node (lf 10403094675) (lf 3195253) (lf 7674692302657953431590) (lf 10403094675)) (node (lf 64324987412501) (lf 8264961083723387158552) (lf 64324987412501) (lf 64324987412501)) (node (lf 100949364644900102929465414) (lf 136351119769646) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438324303) (lf 6051162634893771505672) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3959676955) (lf 10940039198) (lf 3959676955) (lf 3959676955)) (node (lf 11511308769138041061416) (lf 918834384642424860) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 974919) (lf 9371864826031473524794) (lf 974919) (lf 974919)) (node (lf 16712130791) (lf 720657313635139596) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 4630683653) (lf 3391773) (lf 801728704534691860) (lf 4630683653)) (node (lf 57727112224777) (lf 113254932381712) (lf 57727112224777) (lf 57727112224777)) (node (lf 105015642808479) (lf 9371873817837565493278) (lf 105015642808479) (lf 105015642808479)) (node (lf 1826975) (lf 950362884595482632) (lf 1826975) (lf 1826975))) (node (node (lf 80999653353768227677749252) (lf 3490125) (lf 1099005863165591656) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 1144050653250650128) (lf 12819226795) (lf 12819226795)) (node (lf 128106595131529) (lf 7527055302971760164908) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 1004406082002976804) (lf 15638257831) (lf 15638257831))) (node (node (lf 83418980840616371656237060) (lf 13086457872) (lf 8707718980185845383210) (lf 83418980840616371656237060)) (node (lf 134702322573461) (lf 7822320290746845429784) (lf 134702322573461) (lf 134702322573461)) (node (lf 1712209) (lf 9150503893848021368884) (lf 1712209) (lf 1712209)) (node (lf 16040714415) (lf 801728703729385480) (lf 16040714415) (lf 16040714415))) (node (node (lf 10551960982613777399830) (lf 13087653934) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 103916399648923) (lf 524316) (lf 103916399648923) (lf 103916399648923)) (node (lf 1630359) (lf 927853678659469376) (lf 1630359) (lf 1630359)) (node (lf 136905708437736) (lf 6272631652368769122316) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 9597689991) (lf 3326245) (lf 7674728321559367811092) (lf 9597689991)) (node (lf 129205167022219) (lf 136347495235600) (lf 129205167022219) (lf 129205167022219)) (node (lf 1614019) (lf 95661806960680) (lf 1614019) (lf 1614019)) (node (lf 876611) (lf 1004400582834143244) (lf 876611) (lf 876611))) (node (node (lf 43431850270727) (lf 3539287) (lf 8560054952304818077732) (lf 43431850270727)) (node (lf 8781505959233624260750) (lf 86871619387416) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758980235) (lf 112161729380396) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915977) (lf 950357389318963242) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3691192343) (lf 918823944382414872) (lf 8781505966376422457404) (lf 3691192343)) (node (lf 105015642841255) (lf 954849988058529820) (lf 105015642841255) (lf 105015642841255)) (node (lf 14027448521) (lf 918834384642506806) (lf 14027448521) (lf 14027448521)) (node (lf 7852679219) (lf 6936723444023752441864) (lf 7852679219) (lf 7852679219))) (node (node (lf 15033704606) (lf 107214866481210) (lf 15033704606) (lf 15033704606)) (node (lf 35738222026805) (lf 17046683676) (lf 35738222026805) (lf 35738222026805)) (node (lf 16711885013) (lf 16643981376) (lf 16711885013) (lf 16711885013)) (node (lf 115457101795695841518534718) (lf 8560054939110678544396) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 79791760533807327459983364) (lf 3227955) (lf 1044926383753330726) (lf 79791760533807327459983364)) (node (lf 59927477723149) (lf 1144014369366392848) (lf 59927477723149) (lf 59927477723149)) (node (lf 117111747289221) (lf 102258876825640) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 950362884998135822) (lf 1876069) (lf 1876069))) (node (node (lf 927837191354310794) (lf 3228009) (lf 8781496945983028166692) (lf 927837191354310794)) (node (lf 133603213631667) (lf 6641611576436974796824) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510062301325) (lf 837765192497971246) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943787) (lf 1044957721042681906) (lf 16040943787) (lf 16040943787))) (node (node (lf 10330573011789929414664) (lf 109962102112284) (lf 8560226103384309628990) (lf 10330573011789929414664)) (node (lf 4362526745) (lf 95661806960668) (lf 4362526745) (lf 4362526745)) (node (lf 64327135043605) (lf 123157516910646) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205973) (lf 9002857859474782650376) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 88255274414891845003001860) (lf 13825761358) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685099188) (lf 95668115193886) (lf 12685099188) (lf 12685099188)) (node (lf 104576584825608356753915930) (lf 116561923440716) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3195139) (lf 8707800028486463782924) (lf 3195139) (lf 3195139)))))))
set_option maxRecDepth 524288 in
private def p35005 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1541328f271f0e143437f84f504fe097c7c652119f161a9466e81ed0686083c008804d00aa3c9c7c3850d09ea331c13b8f6b057e0edc13048378e123e3c3528cdd03da20dc904cf770686082241bc83707ba3d8462b8f3719ba07b43aa874d1f1247247c682370f6e48247b586f9057e099405480a31e623c9c0d682b516fd48263848f8f0d4a3d840f38c571e6e33740f682731e4e0134107833d1ede04641ac83ad05d60e7c8edc87b125a221241bc3dd1ec233748e487551f1208dc62a47099ec2315c66e81ed24123dbc41b835506b63e0c8ed8f770e123e2434d89b3041601343aa8b76a3b707b419a91da8e131ed434182370d5e1c24368520f88be01543538484920f15f42bf8f871127117c02a86a7090d1c2666e87b50d0648247b78c571e6e07b447e88011126241c48f87770ee215f42bf865d0eba3e1c22f80550d4e122410784e9066a483c3848f8aa41f3ddc1aa85051e4e06b48e483f507ee0e9c13983091ed6008437c8266906f20dc7b0520b8bbe164241bccdd13663e1c347920b1f121ed4357823723e608dc35781e7042e0a8c171480b901620da905cc571e6e33744d992091ede07b434d820b0412013419a8f271eee06b49054b779e4e3cdc0d68b771f0d4836496886aa4173ddc7938f870eaa2dde7c5850d09ea09fc5bb520983ce315c79b8cdd02321d7c1ac82ef10f61ff448e89b31f0e1a3c2bf92078f661dca902c6af0da1315e66e81ed00a2315c7c586a10415480e43191f9925e21f262bc05119ba07b462b8f2723f20c2c1a0833b068e3ddc7b78f8f03d61d7c344820b0cc6199434d8f890f6a1dc448e87fd10c221ec9008f6124060bb41d383ad1ed6028c133520386aa0d5c11382c51f0548060f5823706b248028f9c8610ffa23ec3684c5780a233740f6820723e63dac0288cdd06823ddc13f89b318ad4806269800905dd315e059870719ba07b47c3850d09ea082c66e81ed0cc6199434d8f8918ae08dc7b082bd23ff08a400c8264a3e7026413b91f923e60d047bb51f980a23374670c1ed040d144e2d783708a1b144c302850c99bb07b4149828f05220a047c58f771e4e3dac66e8ce11f0e1a9c8fc820ca3fb07340ed481f903e202c485870ea3f30a4c7c5828f1eee0a4479382811ed6026413591f323f23cda8fdc8e7103d47e60d68459177d47ce18586ef03d20cec1a38f6f1f1e0eb4344875f04a221ac43787fd100a224448e887f07e61dc41c082ec99c30a4479382811ed602641498f8b0dde07a41478f7704d61a2c27a8ce123de3dbc1d691dd04a147be01d845b06760cf479b8f8f035a15fc063847323c3206c452c929114933861488f2700760a4c7c584f50d16116c1478f7705023dac66e80990dde07a413581ed041a199c3528f8f0e1e241448487fd100a21ac452825108e60e9c1d6857f1ede478479b4cdd81321bbc0f4826b03da004c0168055040601447c38f3708b61a2c27a81ad018e206440d87fd100a21ac452825108e60e9c1d6857f1ede3e3c666c763060d32fe15f826097eb014479b804d1e4e00b4009801108b607b433286670cfe1a6c35086a5040a3e247c58f8f09ea15fc23988a1114a1ff4402886110d623d440d8bf51ed607a4377809904ee094406383a7035a100c7bb4bf584ca0a8c16182c1057a3e347988f610dda1ab402e81e70cc208743af8355060a3dba4d9c1ed00aa1a9c10547038f6e1b4212fccbf13660aa415a8f6b1e62097c054826084bf1bfc7c687031c92097412f8cbf17ea47cc7b082b31f060f0c7b78359199a10dc8f78ce100d61c8c29a8cdca3ef24248fac92910b147ce37f870304ba32fc5fa866d136647c60348228a3df10d407c4bf59f1a39247988539056e33747c1872301ce338421e8bf4a3db1a3401e8200a3d71c0c0578266a3d304843b183bd060d479e1de8f76a3cb1a948f1c763060e004c10751e182420c1a8efcf311f1a02a437f8264a3bb1c34435892d1209476e1da83010606004c333820ea3b318ac2ed8648a3af07a402e82a7043147560718dcca3a7209c8e8c935109104062d2884d1256236a07fc0ff003204028e7d17f08aa45a28e6c39707020e6457351cb870a0e6c58e51c988b23dda8e3c05b0d5e08628e2c7630d2e1e1a8e1c6390c8a1fa430b8534916b246c45a51c18c7215d42ed85c2a37f18e42f2864aa37b18e42ac84db0a6d468e31d91a2a377028c14280ce9ccb399473385c2a3730f648dbc7d50fa619f28dad18f03ae068c01544d38d5e086a266c4d30b56133256ec45f0b121a8c2444ad78546038456b46fd8dfa1bec30e4ad795ae039456e51b38bd6065a36cc93111a11b5e36c86510dad46c63138583235f06c48d6c8d3125621028d5c6230362190c8d4c83f126223aa8d3c4d709f146962f186390aba46843028646a347124c29d51a1892618e42ae8536a33f1f443f645638c72158c3168646a33b136c284519b8dfe09a28ccc7a90899465e2f68196a32b2144478893887a706741f283b083331c0c30e418f833216bc0c743d187a6186c1e851938dde1c2a8c8c6ad0de21ca28c7c16b0342075a8c6c637033634928c5c1a503a13496209918896432c846928d6706f234e2590cb3916420dd458c4d2587160dfc692518982c206fa8c3c0a1014a18728c2c1e9055a0eac126518382420c128c0c1e503f9) (ReplayFast.packedGroup 6 0x195637780990caa4834127525f8fba378292ec7510eaa3e347c586b30dda0acc92dc7dd0e4d495e12f8f5704f209ec92b8f26a4b309e4136827b1e4e3dac92bcf8b24ab028c37c924ca4a7017410e5251854a0eac126824b0cb2001c10e524f8d7619f2926c28504cd491e24b802aa48b116c2bf8470a47f3e347c191858de246121fac12103e6097c7ab81e523060c1c1aa83a7077a08547b5886307ea092a244c69d04be3d5c0168041007a00e47c38f371e4e117c2c48488900b0794348832f03f52006376870a8cab026412f8f571f06079432a824f04961bbc1d58f8b052e3dda32ac86f100a21fc32a8f6110da2004431885504be3d5c01c8f8304be3d5c0f2923f230219441ad8216a47f097c1178f568cff17742e1465590aa097c7ab80391f0648fc7c486551ede491433f92471f0e4774925c7551f15491e185825f1eae491c7c783271e6e0484924c0530b120552923c25f06523d5a33fc30b04be3d5c33f86910d263e3c7c387630f1a16241938f36a48b1afc0f7825f1eae0794100867f0d1a1a443498f8b1f1e3e1c3b1845f24831c4c33e465590aa097c7ab803903ca0ebc92082010caa490e1ab82eca483097c1878f56a47f215412f8f5700721a1c11e9180924f01bc115480f8ec6460a3e3c80f124d1efe3df85ad0f8d23fe49488fea47b06a40d3802aa47707a4430886b0432001c127523990de2fd48eb52378de23e323fdc7fb001948d60d383d4a46707347a252318546079c1ad8217042a1acc02e8f8d05ae3cc2917c91f125e23f2916c45f09131414244522b88b61a3c2bf8472a45307b40288341041d21ee496887aa44f185c287480b90162492912c6ed0d5a1c2c3308905125a23d2911c45f091148863d98776a43f01bc2e1521d8f661dc290dc45b08e61dd4403c8a70ffb2454491429b82321d7c0f588a1114e1ff4403887b106a248c14d82eea4330e1c3b9429b8ee60e1c09d420783da013414d8206a3bb1bbc0f4809909ea477290bcf61242b089411380190cda09a28f3c6bf1f1147768ee824ea3cb07b48f2490d901e243266ec92d10c1331e0f680550d4e083262bc68909ea1c3a5fac80510c92dde230806b0a661b0424f4921a3ce3daa483c6ef049920ce0108257060d1c263b1878884bf097c185870887eb24bc436425f98ae3cdc66e81ed04be26cc7c3870917ea47fc7b583f51f060b14483820b001e08a411286bf06aa0d7c7c48f6f0d0a046441983ad1eee0d0c7c7857f0f6a1d7c66382ee9067337412f91ff1ed60fd47c182c503da241c105800f04521b0c7c686f1044a0d7c7b7804d1e4e02641aa8bf50e1226cc7c38c571e6e20cc908834310fe3ddc402827310de09421fac25f17ea1c2490b83f4920f315c79b86a51f1e337412f89b30d3613344838f890f6a19fc33191ff1ed62fd43848f87007e116c0f682270452015c0348f31013648544908f8306be3dbc08c875f001a1dcc5bb87faa42b0d5462b8f370d4a3e3c66e825f13661a6c26689071f121ed433f8bf50e120fd47c1835f242947fe0f682bd2432082c331866523fd2fd63848cdd03da07a40f58f6b1ede0af490c820b0cc6199411382f317e948660078011045219b413252178e1233740f683a712423dac15e8bf504c2199490b492187560ebc4904bf5857a098a384ccdd13663e1c0f6820917ea081a1facc571e6e337412f89b31f0e1c247c7857f0d1e07b41fa80110032025410586630d361a841148f891f160a8c15e87b51ed61bbc129886b0ffa24743bb49219ede0cd47bb43f598ae33744d98f870e123e3c0f683f5009a082c34d8f890f6a248290acf6f0ebe4844663c77310f62dde496891c92433cdc2bf868f007e116c3bb8923100e229c23984e901a120de41b83f287eb315c79b8cdd04be26cc0f68f2707ea0d541ab8f6f066a3ddc2298b770d42082c007822505460af46638f6a87eb3c9c62b8f3719ba26cc7c387091f1e15fc3478833066a3ddc2298b77035a0fd444a880512421ddc3da92098eaa3e22419cf371f1e15fc347803f08b63dbc08c875f242221ec3fe88331142247409e813b08e61dcc05e889187360e6462a470984be315c79b8cdd03da1a9410582090022013419e83431e4e3dbc7bb81ad02320ea41ab845305d621ec3fe889107e209fc1398f8b1ed61be415e826484bf33740f687091f1e1a9412f9208a423046417551e38132094c8efc6f10dde3e345b9c74d1f15226e15291df1ed5097e12f8f830e123e3c3528cdd03da226c1d383a91ede0cf48f1489b83da33747b0825f1f0648447b591df08a60d6c0f38c571e6e485479381ad24322dcc16182c11f1a3cc4359805d043a2194402889b08631f74218521999ba1c247c786a503da485e008820a96e707b47c191df04ca1be47c5827f16e5477e15182b30562477a90accdd0e123e3c35291ef83da47ba908ccdd04be3e0c2298f610e123e3c35281e718ae3cdc0f682a50756331c79391ef809a082a663c1ad013209cc1f8883784962066906889084bf1c247c78f6103ce315c79b8cdd106e3e2c9088f7704be3dac13a9215005a013402a8f271f0e14340d680990d1613d466391ef018e3dbc40c811906b20eb43fe887b05d548563848f8f0d4a3374909c1ed0415097e3848f8f106e48447bb86a51ec233740f682bf04163e2c0f68011009a)) (q (ReplayFast.packedGroup 6 0x79434687251f12100c4198885111224b448a886110b607ec0ff888700023d841ad889b0429100e12f8f5707ea0e840f981e5045e3d8435f92831e62221c44a8f6b0dde026c155824f10de24a442c91ed1e6e0cdc2014895857a098400c8228910f097c7ab827104fa3dac79382bd01460982419cf830e4a3e24419825f1eae1a340bb83f51f0607cc0f281fb10aa24b4430886b110e3dac377889506aa0d6c7b086bf2506089c79882a31245225622b839c910f05dc1fa8f83074207cc724923104c2098c00c80110042009405486730dfe0c247988f8d06aa05a415b839d236a32ec2068bf29067097c7ab83a103e609c413e8f6b1e4e028c1309231057a21947b0892912264972392c17707ea0e840f9825f1eae08f4392827104fa3dac79380a304c248c415e88611ec224b41ad88850f6e0e8a392c25f1eae08f4346817707ea0e840f281fb10aa215c496892f10c221ac44387b7074a0e8c20884091976241c9188f6a87eb097c7ab832706523cdc1fb8f8e87430e841418f6b052a3c9c135825f1eae079414b8f8b00721a341fa8f89047a07f442c89291212464a1fac3a105063dac14a8f2704be3d5c01c82971f161a3413581e507ea19547b0822f03fa215449688370ea23e3232ac1f306be1afc162822687eb0e841418f6b03e63e0c92886551ec20aac1fa43a184d6097c7ab81e51eee0c843928f6b050e0a147c58f270d1a00e41008859125224241d088011f190fde0f9927e87eb4a0c79843a18e4a3dac12f8f5703ca09ac7bb8321050e3e2c34682851e4e00e41008855125a21849188859125222541fa81770dfe0e847c7883307863e0c22983f6a3fb1a8c3c443a184be3d5c0f28f7706421a3401c820110b224a444a8857125e221c0f991c90f660fcc1d283a1074e08bc1aa921690671d8c3928f6b04be3d5c0f2826b1eee0c841438f8b0d1a0a147938039040221544968861246207cc1348833067e48821fbc76304be3d5c190826b03e60fdc1f981ad074e3cdc134833f106520de378923a8e4b09ac7bb825f1eae0c843928f61045e201442b892f110e0fd40bb883705523e3412f8f57064211641d287b70ea23e2241bc25f1eae08bc1358f77064249443298f310596472462f472584be3d5c7bb832104d607cc0f28725047a3e2435f928324f23cc47c1809b055620da392c25f1eae0c841fa817704d6201442a8857125a24bc43588870e4a47f416282c9247d47f60f9825f1eae07949428227003601a433786c306123cc47c683a701361bc41578252a3cf1bc415789238136093a392c25f1eae0c841aa835f073a114c7c143f584d6248c7b583f51ec249ec16392870e4a248c7b5829523fa0264793472587ea3d8493d8069058e479c4918f6b04d61c94943cf7700d24a168f3825f1eae0c844028855125a21ac0f98229044a1b0c1af923ea5070b1c35f91f0a3cf07cc12f8f57047a479c114472592463dac14a8f2704be3d5c01c82971f161a341fa8f6124f60b1c13581f303ca07f442a892d0e4a3e0c1568f8d0d8647c2392c9231ed60a5c7c586ef04d6097c7ab81e5052a3c9c04c886b04a20e9c48783f51ec249ec163806903e60d7c11684490cde1aac36187d906123e3401087250a2a03f293dc3f51ec2248c7b58f3124f60aac1578f831f1a1b0c93c527b92463dac04d826b04be3d5c0f291fd1eee0c8493d880510aa24b443591df049d201612f8f5703ca201293dc25f1eae47f47bb832107ea3d844918f6b04d6079411e8f890d7e49e47c1883788a60eac41b51fd87ea3d844918f6b04d6097c7ab81e5052e0a5432a8f8b1e4e0b141af868d0dde00e4127886f1252216410081fd07120ddc67b43f592463dac135825f1eae08bc92891fd1e62026c153805d0ca60c2c193832906423cdc7c78f770ec60fd2329c05d054e079432982190ca219640fd926d24f5194e0f2886110c624b4497885510da07ec329927aa4a3097c7ab822f04d607947c182a506b619547bb832124a224b442a880583f620140fc868d1f1e12247c5465584d6097c7ab81e5052e0a547c586551e4d4a0607c80670b8547f68fe8f44a38716ac2d691c2912f245444b527f82420cfc666527b81360a9c127523b85521acc91d527983e60b141af8226a4ef18ac2c74923924648861428f2705063ddc79b81ad04d60a1c7c5825f1eae079434680391eee0c841008859125222548e483f69247097c7ab81e504d60a1c7c5868d050a3c9c01c82831eee0c84100927710b224a448481f324f20cfc7c7927b0242097c7ab81e50d1a00e4190820110b6245449181510afa488293ec1e5045e0acc10b523184be3d5c15e82bf1ec23e0c1179230a4f7097c7ab868d0022014c7c384f50e1e1bac376826905863e3293cc12104d60a0c7bb82871f160a14793927704be3d5c0f2868d00720c84100885b122a248c0f98307199a1d7490e8f8ea4ef097c7ab81e50d1a00e4190820110b224a444a83a707863e0c22983f2a4cf02a49335275925a21540ff525190c221ac928527384be3d5c13681e5230a092c7c6809b059e3cc2938c659043949be22d84f508e548ce007923301f149b69068854a4d7003c07c526991ce22a2490c25f1eae09bc13c8920a4cf0b04132526599ba2152931c25f1eae079415182cd246e093227dc4fb0a0e1872930c2331ec1) (ReplayFast.packedGroup 6 0x218c49787ff09a60e9c1d482671eee025400681191e6e0d1414544d38546097c7ab81e507f63d8432c80d91ede0b747c1835d0de23dac1608f3100ba0874431892f10fa1bb47c582870cba0bb41858315080a3dda1fdc2bd059248dc7b5436585ba3e0c06c8f6f06ca0d5c16e8f83054603647b7825f1eae07941fd8f8d05860b241678f6b1ec23cc41d7805d0136094c437892910ca08bc10a43fb8cb60b747c182a301b23dbc12f8f5703ca1acc7b082bd058e3dac79883af0136094c437892910fe0c3c176436586ca3e2c1fe83fb1f190ff616e8f83054603647b7825f1eae079416182c9059e3dac7b08f3108620d7402e886f17ea08721fdc3651f160b747c182a301b23dbc12f8f5703ca0ff4497886d08623dac16082bd1e623d8402e835d07f60872218c1e5075e09c448343fd85ba3e0c151843086cb0b747c182a301b23dbc12f8f5703ca1d547c483fd1ed60ebc1b28f6105920b1c7c68f310136094c436892f0863244492d436585ba3e0c06c8f6f0eaa3e2424483651eee0a5c1fe8f6b075e0a8c12f8f5703ca0d74119821710c2218c496892f10aa21b40ff91e304a60c6c79380951e6e100e02580ce87fb0b747c182a301b23dbc12f8f5703ca0b0415e82c31e623d847c6805d06ba08cc26983fb90ca1f7449489130e4d0d9616e8f8301b23dbc12f8f5703ca0c541b2826d1ed60b0415e8f311ec201741ae823309a649940ff436581b23dbc12f8f57062a0b747c183a9054607941008855125a2184435824d06ca3dac7b082c106ba494c79843c5843a001c12942dd85ba097c7ab82c5045e3d8216ec2dd058a3d8216ec2dd1eee0afc7b582a304be3d5c0f283c5074e0b2c1668f311f1a026c37886b32472094a16ec2bf1ed603647b7825f1eae0c5413682dc878b03647b7825f1eae0fd418782dd857e3dac12f8f57078a194c42a8f31125a0b7441b8f8c87eb09ac200428b85160ff21e2c25f1eae07940fc81fb005a010401e80390d1a1a447c38f371e4e3e2c7c7850515b90e862f487c084970d6c359927c81b3097c7ab80d904960c841fa83b51eed092e12f8f5704963c9c01c83c501b207941d083a7078624847b581f901322154496886b23be09421d0c1f308063ddc44283c523920e8462a43c7815a1872130c2bf0df2098a125c3c501b20e840f9825f1eae092c1fa82611ed60f1c44282711eee3e2c1fd8339112a0cdc7c7885d1e6e239c01e88a901aa13a4282922b1f0d0f1e0f983a101b2092c1308f6b07ea0f1412f8f57078e0b141658f610ca63cc21e3c3a105c509860518cbe84970f1406c83a104be3d5c0f283a707860ed47b58f77064209b4402885510b224b4494886b1212498c1308f8b0d1a1bbc128809501363cc412584e90e1d0f1606c825f1eae08bc11e8f610caa3e22130ce491c8e03641e383c509f60e8406a424ba466034a06cc2610496248479383a104be3d5c7238e4901b23ddc1de83c1077e3dac1388f8b09f6035206cc26104962484793825f1eae391c724827b04da3e2c7b583cd079e13ec130824b12423c9c1d081f304be3d5c0f283bd01463ddc069832104f600b40278f8b1f0e1be43498265057a48c47b08861045e49d206ac0d5002203621b2c2a3057a49cc7b5424b9f060e840f9825f1eae391c72483650862092c19b8f7708a6332c62a838306b60e1411e8afb1ec233547c485ed0d7e089c11582c900de01b47c685c30f3a1f7466c424b84be3d5c1d08f8306ca1c247c7869108620c2c13083a703ca3cdc1a9803d077a08047b58855125a21ac1258c5518a20e04209837f18b22f8457081650e4b17b40ca424b83e6097c7ab81e5045e08f47b08f890d7e4a0c1138f310546026c1254709886207cc12f8f5706720cfc7bb8453199631541c1835b070a08f457d8f6119aa3e242f681950d7e059c115443183e6097c7ab8431198a330c1be8c4e86cb09847c183a105e60d9422b8cc486cb09841798f83074207cc12f8f571c920c9c19483211e6e3e3c7bb91e907823dac22b8c55045e08f47b08f8906ca4a0c3f58f3119b20aac3ee8cbd05923e32218c32706523cdc4078f8e88070e8420042618e123e0c1d081f304be3d5c0f28261045e08f43928f611f123dac9418f310556026c2018f7708a622141d58af9049632ec1c1886d059224bc7c688990861100e12f8f57047a3e24201924a84c33e0c1d081f304c23dac41984011eed20ce44283ab18a509867c183a103e6097c7ab8833113648c4130826301461be4793827d1f15226e0f98f831066495c7bb83f510c224b442a889508ae31aa44ac25f1eae079419c83371f1e3cdc348803d03fd20ce1fa83a103e6097c7ab81e5189e22549188861125a215440281f910663dda44acc4d04c2098c44d80190cda08a47b04725874207cc12f8f57045e08f47b08f890d7e2252384c7091eee3e0c22983a103e6221466883ab1ed6097c7ab8c550e4a08bc1318f610cda2252442c25f24b23d5a392c45304be3d5c62a8cd1045e0eac7b082bd1ed51c267c1825f1eae1c947c58709047a4822384c45702ee0fd43848889122a216c1fa88850bda31ac19c83370f82221e2e08194910b0fd412f8f5703ca1d547c486870f6e07fc69c8833807a0cdc79b470988ae0e943d787b70f663e247c7869506721c22392c3f51f060e840f9825f1eae))) (q (q (ReplayFast.packedGroup 6 0x14f631d853c8fe318f43f847e98c7a1fa23f6c63d0fd93d5e12f8f569edf03647b7430783e60c1a184c1f306110c160f98304860307cc180430383e60c0a8c1c1f323054b660b4919683ab18fc0ea41cf8c7e073a8c5c63f2315074631f81d083a718fc0e947eb8c7a1faa3f7c63d0fdd48ee21a923a99a31e8c668525583e24952941c1ef250547ae0f891eaa3ff0a048ff45638bc6158a8c7c63f231d4a762a7929ca5af1f3c3e6873510b24b5662887bea5a705c421f81d78c7e075a968c4950b854b3e0de85fb0a414b3626d850ea5971b9c3de52c980860222963c4430c014b1635d86e8a58718ac8f152c18c76124c2e152bf8d9612c295ec7c10f8a1de442c52bb8472432a446c88d10954ae63ce8c52a56f12dc2e148818c7217a444052b58f3a1f1245fc8f1117d3e3631c8f8c90db12348d384ad10da22ea959c16903294ac63ce87c10f8a1dec42c52af8ed61f02956c16523b14aae0ec8192a5530764454470f8c720764387522182964882953c63702ba06fa952c627026232ea7b0c547251d33b60f68f60916724ac45945838ade04c465d91ad0b05227e03d8f72908f227c4234ce799da339a92ec44524b94a8e1a2819290ff24a443f52a18f421f1294fc7cb08420f4a948c07925214a76366807908ce12c2244c63f0886122294dc8c3115d4a662b78582a52f02e40da52958c72076c325529380f20452948d263022622cc495882aa51f1234257528d9186209a919c629246521863138860a51717b43e0528983da0d2a943c13710c14a163ce87c0a4a304dc0d9420b8696082c1a64809801a239c4044437886e49428c4c637085a4622269c63d09a5082e028820aa4ff18dc214918895bb124c56e527d906e20a2417c89f105d3d9e03580fc9ebb3e4c7ae82331ecd230e49a88c2a4f7010c067491183e22442901c63903b2480a93bc7bd19a2216292ec63d24b949d62a586230c62135c9388827105a24d448d88c311de14842ca8642a4e715bc2e581370ede189c2c2458b8aea162a938c0b90a8a044232ec5750cb9498e36685d500f212342a484ae99db1fdc676525d8e7a1fb292cc5af0b821f0292bc79f0db61ef2929c5c30f7a1b9c24f525185e620ca925c7a106e1468e89184f31fa121e644f8878926f157c8d14877926e246c43b5243826206ca2c7c5750b1d48fe0a68145005548ee31f8171034a075a91cc19d07ca04bc0d952378b7e16f41b65233817206c2918c4db0c390dae09b86270ede21821b4c3690b820daa910c1690bc2064a90bc6070c120f52454c63f115124ce31c92028c0318243008932a41717ac0c9488d92622232904c56f08ce1602901c5e70c951d0e3a191e8a3db123446cc93511b216928f4c7a30f4e19f28f1c6390ad2178c32351df926e232648d88c887a70b9c1e951d98c7e10f48c5458f8296163a8e4c5790c393e3e3d087c09f1b18b42b386469f1716840bf4f6b80ee05fa7b0c69b04113cde2e785530c853cc62ba927690a7227c4294e49a1520ca4833483b925620ea66cc79f0f3619f256ec73b0a69212656e884899ab1f3c3e6867c99a315e43e68768999715d49054cc58c7a1f4421e87f0998715d4317858e997f15d42c7458b88ea162a65ec5750b1532ee0ce83e3036520e641b883898b3066c0ae8805037d31560ae889498a718f4222873d0fdd024e0b784970b850246048800f0125216637088588e8f1d0c3a3867c98a31dec3c0867c989f04c4430c56f10c1313631e85e50c9e1e7432586070ea61fa25f9c2f307a12f86173914696e70bcc1ea4afb8e5e2be639a867c95c317b40c94add926a23a2499c17103a1249e2f6885092471e84490c5e90dce1f12488c6f904c9241e49a893291a704140d848d18f4205c4458c2f306d922a621a81712315226e110837289a710dc26948998926134244ac637081a067c0df4885817201dc78e48818ad2193a43ec4b110e32344436c931116121ae49588d290cf2344498883890cb2344498884a90c31614469892b108206ca42cc79d0c7a1b6c33e87cf0e5e1fa2428c169032520fe4788850906f24c441f483382d21ea41b6480f83364634402c1b30fff212449a883c8e1f05948c547098c724762341c79d0cbf1e0c2ef87c08347068c0e841fd808207f232ec62f08ea163232ac08110c224b440844fb8d8e1b142e144d38fa212263d487ea87fb1a0c3d886d087f707bc3638926878b19dc336806304510d962df84ca86bb21ec42a42dd8d4616243c7428b85ba3e0c15180d91ede097c7ab81e505163e3c18e86910ebe0d941d78f6b05820af41618f311ec23e3402e835d0d6608744308863125a24bc42a887d05de001411781fe86cb03647b7828b1f1e1d7c12f8f57063a0b747c182a303ca0d947b583c51ec20b1c1fd8f310136094c437892910fe490a1e2c3651ed603647b7828b1f1e1d7c12f8f57063a0b747c182a303ca0d741768881122a219c43883fd1e620b3c7c686f10d660f121fec09b00ba49c4129436581b23dbc1458f8f0ebe097c7ab831d05ba3e0c15181e505820af41618f311ec23e341ae805d0d660bb4901821c8517097c7ab828b06ca1a3434392091f150a2e32c828b1f1a0ff45b9428b81b23dbc16e8f8307f63d841ae86590cbe1bac151825f1eae079437886ed1ed63e2c0f882c1050e1224798805d043a) (ReplayFast.packedGroup 6 0x2e448f53cb8bd21b9c26452d78f3a1fac96b87eea79311dc38a8508a78f21643df48d385fe0bcc3c6486782ba066c2e681310c4e219c2c288cf11ae474442388d303794f1644e883ca787013406753c1815200aa9dfc0f70a79236e46d86d4a77b4c8429253bb8c0a191a9dcc0a304c94ede39f93b58ab614e29d9c06325914ec63aa87bea75f2bec3f453ad8092488a9d5c0e703794ea639e919e801b238400653a780f2044a9d2c4650a154e8e24680e50a494e863ce8920a73f187c321539d8e7614d29cdd1d111d2240a9ccc5c103ad4e5e3f587ef250a1f143e787cd0d721a5c33e539599aa1fa29c9c42303814e463e883d4a677038c99d8522a71f09741eb538d81c6043a9c5c0e303791d16455885e8e831d143a0867ca713119c09b8928a70f179c7c6537d8fd21fac38e840726fa14929c2c19b23114e0e0cd81bea703127c2e1537f81c64bf2978c625234e4bc42c0537d9196214c0e0537b907a4744461933da67a06f29bcc6a309014dde2b484d0a6eb059c0465373813e033a9b8c7d10fe14dbe0b48196a6db124c29a536b833606ca9b4c4d711394d9e2d685c103214d960278482a6c717040c953618c32143a9afc6a3090d4d7607181c0a6b7123428f5359890e1a7c287535783ae4d5607780f3005546762ad919ca6a7212432153518f3a1fa29a7c2ff0ed14d362d585bf0329136626c800ca6971a9c91153498aa2190a9a3c5c1032d23be46488eea68b05940cb5341a68216129a1d29926831b6499fc8eb0c854cf62d08520a5c3107c0cf92e0a67717ec0de51b58bb646d299cc5e30ad2193a99bc5bd0a794c6605c9318a66b110c0e8533388ca13e243ec4670c4a21f494c52ff8abe4bfa7c5c48d01c63e2c62c486790ce16127c5c8b3095d12c625884af0afe3e2a998c6170a214cbe2ee877f08f632f2996c7a908861fc2995c8bb10854ca621e9324a64f022c00d814ea64b1f443f553238fd61fa4203871d0386148c990c8c9109d4c7e02480430a194c76284931b809e121a98cc629106e22dc0d893178bf613e298ac7a505ee1da2989c25b07ad4c468c380d2a61f169445a84aea61b19f4985c4e10e6214d2984c1a503ad4c1e022808aa60b00840a753038cde1e1a980c4b110e321c42c04c59909a231c62c45318dfa14c427352ff892614da97ec48d0a41236e46d88fca5f7012424152f98d3a1f0a0b9c4dd0c3905b60b9816ca5ef179432352f582ba066c0de52f391d247440de52f191762352977c16b00554bb60e781a508914bae0fd92e990be238436852e78d4612123c7c4db0a691e2e3c786670f154b962f2864ea59f135c290529d8bf61482948c8710959236646c88ce91bb202446e52878d321212433c86702fd49be31585db0c8d147e26b851ea4b7188c96f524d85e60da290dccbd197e053424252158b7a1f12908c0530909477634c8480a3971e843e151c7892613228dac62b0c9546c602280490b1946ae0b98f3780ca170a0b6c16d0055316631992ce989f17b49584add8a924a4249ac627250d24c631b8c58925f189c627492d8d1e486a14dc313053524ae31f91b4925315bc8d8491f8c6246aa48dc5c925392466356925a922b09dc8ee490f8abe2b72481c6311e6d07f634981fc812718fc04948f983e2485247bc681100109860f8826091eb07c492648f18d1649ba473c397239507ae0f5921091cb08e48e341c18c6e070210ac1e704290bbe0f582ee85db07ac17642f183d60bc2175c1eb05d508660f38218843b079c10e421783ce085a127c1e9049d09460f48250849b07a4126425383d2094a237c45b08dd11c622d847088db116c236447388b611ca0fdc1e503f508060f282008a4318cc29045858ade16122c0c56f0b01071631b81c4837b18dc0de41c38c6e070a3efc6350fbd149e31985268a4b18cc292451f8c66147a291c6330a4507fe0f281fe83f307940fc484591e22112401c9291005236e49788da917b24bc48f48a3925e228a42bc92f10ad22ee48d88bc905b246c416480d92562032456c931115922de49888ba913b24d445b411b926a046a445c9351115136644e84d891c7227448c48e1913a240a455c89d1155124647384909047239c411481591ce2052444c915111120d648a88348cc324b433047fb925a1fea46fc92d121d208649688208cc323d433048dd91f2198246dc8f70cc117fe47285fe916f23842ff48ad91c617fa2d2c8dd0b4920c646f85a4901b236c2d244d9916e1362248c8ad0921046e418811a801b2034006480390060032971c6af0437079c10d52e182c206fe31b81bea5bf174c321c6310c85162e2ee862f0b154b760b281d09a4b18dc69252db8bda4a820d1c63f034548ae01f922aa3cf07a48f3526783e2499a8f8c1ef23e133360f98ccca3cb0cf48f2519f8c7a467a8cdc1f12335083e0f6820e841b07b4106448188be1202243c45f090d1da62bc8768824f15ec093420983da0822115c1ef045508b60f7822c8c9b18e4326464b8c72192a324c6390c91191e31c8646845307bc114422783de089a112c1ef0449164e2ba85928b1b15d42c645918aea1642273c46309cd120e22f8482890b117c24245378c7614da327c6390c9d127e230849e84d307c4134426383e2098a133c1f104cd09960f882648a7318ec29c45358c7614d229dc63b0a75)) (q (ReplayFast.packedGroup 6 0x18f431f8419082e102c60d4e5980b6086a67ec63d0c721fd420ec7f91c510856a35826b061616dc2dc85bb0b520854631885510be3374486841d050e0a147378e650d1a0afc67e8e59290220047384cfd857e0a1431e863f19fa393c02e8e511ce251fc73692e306aa113a728c05d056a521267ec2bf17c718ec31f80fe883b0b84185946b18c6217c486821504d609347338ee705323c3c3469192849b18f431f9475089d0856307860d080e08541eb83d504aa0bcc31e824d083a2f8c21784171ad52f8e20e863d0c7e304c20c8c0c883b18f431f842b08521044615424d8c7a18fc126841d180210545fe441d885a104c689424d8c7a18fc67e8bf9083633da10ad46b061609341428c6310aa337420e8be305460af41608e591c9e017410a4be38c7a2f8c7288e691a0a105c6c84e699ca22f8c20d842f19fd39465f1863d0c7e306c5fd8c5d883230525f1c63d0c7e2f8c62e8425081e2ff262ec63d17c618fc600840b18552f8e213840d0d7b108c689441d8c7a18fc20e8be30d7a300420f8d0497c70a1415e835b1cb10936a35826b061618ec31f824d05c2318c42a885f241a24347288be3230a479c07f8e8097c709ac5f188f71de12f8e5f182b3056e3b449418e7c97c718f431f8c5d18d2109c5f14e5184d651148c28e5d05323bd2631c1e504d607f40fc81fb006600f434386910d1a522474782991cd238c47288c631ce52f9e63f8be71dbb106c6434e8f9c9a3a3c78d8f1318c71624a27424da8d60c2c76e824d18c63b8c78bc4551929318e1358f1701b6194c1558c630592521c14c8e58a90f521c3778eda9e2f18ec31f8f170e9a3a1416780fea9133c5414c8e6ca88b3c2414c8e609e2f09ac377868d03f6217c486826b0e150936135863b0c7e39c477c8f171e160a6434383ab1e3207ec3778855241a093415182ab01fe3a1a76ed46b04d60c2c3a88e711df23c2c14c83ab1e321bbc34681fb10aa4834126944505563b749418e86a90f521c7428e811cf21a341d5944524da07eaa43c09b0ca6093c76d886f0d1a47d40fd4c6398c6293aa42c6b3043151d6a3a844ca8d751aca41c6390c7e077c74954818c7618f437f86c30e9151fe31d863d0dfe1ae43a4547d8152466aa35d46b28f718e431f81dea8eb183c3069474a8f31f143e086db18a143463c190d0a73f171c9cf54778e661c12a3ac2f307b1318e31d863f17c6038c6315473843251c636988e110d151be31d863914ba29642a18a56a8db16dc2dc863d0b7618fc2d48e711cca0b34226546b85223952a34c6c323e1519e01c81f8820718ec31f80a900d2040aa32c5ed0f89518e19183272201023e2f485ed011d47861a585890691030601d846f23c20302a30c0332301517e03780690a6d499e37c828724cd5176346945928b747dc386545980724602a2bc48d0a8e1482a2ac7630609505e0219416a8a71cdc24c8534a8a318bc26d855b0e2a11f4284544f897e1a640248486a1a317b40a58cc321a216429c6c54527194be634a92f8a89b047c053802aa44b1a04912544b80d2503a868c7a102d23d8e3e18195090b012434c84bf0909035e144804d01ad3d667b190d1046a3d627b1c22f04763d8aa24c0150046033a935c0a324d60342a23c6ff277150b6a1690f904de3faaa16c27304da3f1a7eed1351fba09e486e50e186a604841844fd9a1c250b47ec82711f8550b613b942ca1c33fbc87e826f22713f867f0827304f243827f0cfe104da3f2aa22c2a50499510e007801b02a144fea219445227e09cc7fc544584ea09fc7ed5443a2ba44c413b8fe6a883061c044543f803a007c8f4543d8d42484a9a0c5c7268150ee41788f2a8730b4c11341578b8e055aa1bc3e5126950d605c8114a867156432354318d4a0822a17cfa904da3e92a16c27d21b150ae0268ce0a79f4f3c4255429a30e100aa13d1a903694cfe41b933ea09709c48255425a30e50040675423a84643cc195904ea8470ca41939056a843172c1b541b98d4208220dbc629017a06da0d7c1af0be206e2a0fc5230bde190aa0ecff30f623fb2a0dc7ed0fde1e9c66a40f581ea03c40155419809e505e04f80d0a82b2404369541380a201542c654118cd6005433d814f0f1232faa07c22d0f4e1b0c3f845f5909e2324426863701c6123440685f50a41503665e8cbf00a6053aa05c6070c120f5aa04c73d0fde1fb42d687a70c0e163465f86a319a9501e00780d0a80b138c01554038a7614e42df861903ad19762ee865ca803012c027858ca7ff47a43f753fd813e03f23a1c7eb0e861fb29fdc8e110bd003600686d2a7f3185c28453f7834a074a0d0c5af0b7e133a0b5c1a102d607423a2c74508dd4fd640a8900a7e7135c2914fa38172119c7d153f184aa0f429f7c6170fd94bbe0b792eea7db22cc3d884aaa7af18b49eb530f8c66123498753eb916a16929f4c19b254d4ef607393bd03894f9e8fa881aa7cb0144107c6a5041d1af620e8421085a2fea20ec429083a10ac60d44c180a6488a259c4c10966170a35dc6bd0d76170a9f1c61f0b094f862e385cd0b922d02228c63f0c7a11429efc46725314f763b78a76a7b71584326428d851a24429ecc25507ad4f5e2b3864ca7ab124c2af84d0a7a74eb426453d18e7a1fba9e7c83703694f36422888e82af21249cf415382ae004c0a9491f8aa2) (q (ReplayFast.packedGroup 6 0x39545348a65020e3aa4081875919cf3aac2dc863d0c7216a43e287b719cd29a672a8f1314d2115c7514a698b7216a453483b71d3633f41378e9306861f02534c5b90c7a16ec31f844d08960afc1628e9b04de3a4c19a836e94cb040c31e863914d21fdc5324e8b8a322a42081c2e1020539e6306860b28ed39ce35f822a9cdb038c73a4e658c7a18fca358e651dda39a67398c2a9ccb51ac31e863f1c9b30346b58e4b884e355248ac68b122938f635f8e3980c608aa1aec6ef049d040e08185b90c7a16ec31f835d07f2113471e8e39051e392c7608e8b06e138f631f863d06ba0fe4226826b061616dc2dc85bb0b5234447348283051e0a5414b8ee71d82399478780990dde00e4127886f23ea1a341004e398c7e39a471c842f084a305271cc63d0c7e30ac2118d909c6322cc9474b738b7216ec1b8836f0786093240ccd0d1a261fcc687435d90320934140835d1032093473c85bb0b720f0c1b7948103e218fc31e844d04b2095c1d38355020609ac185834906963aec76482871d8e2dcc71886710d7e088c71c8ec3008a23dc0158905022e21ec1754e3184523bc403186971c712dce3bd8cfc86bb39e42dd85b9103209341e1836f03e218fc31e844d04b2095c1d38355020609ac18581f5047a08ec1a4834b050e0a141ae8e391c9a38f471886bf0d2e1a3401c8ef104021d74a22435d80c6011411486710d7e00ac78a8e6d1dfe045c346803905d60d7410048199cf2040c2dc85bb16e620641b88e8f1d823a2e11e823b1e1a519c7224e79820618f431f844f1032392c74584551da2523473c8be31ced39e6117823d047651fc5f18e789d173afc117823d047651fc76a4e4b9d8208bc11e823b1c952066135860f0c1a0a04148829307ae3a3c7828ee708b216e42d485b70b76399404c8f0f0dde3c141858e8b1dfa0eb41f9881904a13a2e2dc85a90b6e16ec7328f0506763a2ca44c1ad177d33f631e8639291233f471587f71c49522631e86391bc2376c3f98dde9d1f18f431f8e6929123a3c76854998d86089aa4bc63d0c72348468e87f31a3d52562dc85bb06e1524e0348224a913524c734ce692911524e31e863f1da23054a45c42f1b213b4631e863f1a263b445b9948aa92334240718a6aa91f1bb4386548d8c7e523420c8425085e10ac60a8b731819523631e863f291a30ac734841116e6304aa46c63b0c7a105c0738dd0a91733dc5fe841517f133de20d842d19ed522631e863f2912341420d8bfaa91318f431f840d081e30028c8c5192321392ea3f8ed696e7183c3068b729c7338e4120823b1d8538e6725823d1c71521e022808ca907018c114547f844e089435f80631c9551d60318224a8cf018c9ecc6bf0451499665a87f319652f9e082805900f9298e8ca87de8ca703940708bea83f306b45b7410383f2298c307860d0206101c9ec8be6820707e4081826b061651ec7518e9305960afc1628e751d36194c74b4801a4ca39421e1c63d0c7e0f0c22641f9992a298c0fc824d28f63a842298ea283f351ec1438c95020607e4135830b0c7618f47498eaf28ce1a3442f88e110023acc37f947f0e923aac3558cfd0da12006185946710be2434757868d100151be2e78db4a8d718fca35946d883610542078c0aa8d718f431f946b1ab61034609546b8c7a18fc20484131835511642a887b05d9040e0818a63230b51ec789c4591d413bc6114801f0cf9040e7788a630c76183c30685b90c7a16ec31f8be9192e3234789833d07b20f5412a8c5f089e039c391836f020652047434f138c7232442d4863d192e16e47894ef19de23252789c7f30f82324a778ca631de218e431f8f1307c6077c7504f1b8fee32ca789c63d0c722dac3fb8b709de318f431c8c830fee321a5f3c63d0c7e2f9c31e863f1de22fa4788c427192d3bc631e863f081a103c5f84eed885a108460a4ed18c7a18fc67f8bfd084e344a631c63d0c7e0b2c2264a6398c6520c1a18a631cfb18e46594a63992a16a42dc87f90f8232d252eca5314ba1fdc5314c639da20a0c631830b04d607e4a33885d102a47ec01c863b0c7218fc14b8e7d0132077c73a8059020a020406184a109d215aca378ea89cfb09ac31d86391dea39f404b8059020a030c04084e909e612842b58eec9da30a0c631830b04d607e4a338855241a337431d863f052e3c447898ed101fe0a8c1678ef11df13c4e135863b0c7e026407f82a3059e093c37786f11e313c4631d863f058e03fa081c2d102053bc602d94849ce7107c6c84c63861607e41fc8c631ce60a0ca3d8e9a9ce709aca338855241a18f431f86ef0132093c12882a3089a39cc7348e8f884610946154e73854639145f18e830ca60abc76b8f1100c63976361822898c70a5ca3d8eae88630b141b74215875e0d5c17641f9861651ac10a83f903f20a54718826b0c7618fc1418c63052e397442a8e6f241a1bbc2188e5f1c9e3a3c02f824f012a03ea72fc2ab0136093a218c26b0b6e16e431e85bb0c7e16a472f41f9842a0fe4a35826b061616dc2dc863d0b7618fc2d4803303f221549068e73050639742188e5f9cca51b422691e70596393a218ce73042a0a5c73782831cba51ac135843105563a3c7274431861600cc0fc8855241a01cc31c85bb0c7e16a42188e5f066e06540ee8e549d1f18ec31f82a301fd39ce14a82149cd3) (ReplayFast.packedGroup 6 0x12349b5445d88ba50528a2c42328d5144e2d68512a28745148a1544181c204428c2c55f230950e634f84c0a867018c046542d83da0d22a13c0e10381501612283b2a7cb46c40c84d5b882610346ad4c13a8da304c60d53dfa4464f2e007801101f14e5e2f1855d11314dae26b80e3037a4d8e9908520a6bb10cc926476f9a761dbc6eb51458f6a45129a1c4610aee170a9a0c2c9058a1fc299ac2bf057a0dc2093c2f902c6049a94bc5a70b6a064a932c5ad26c501c60b38070a4ab07cc0f7836ea45b16cc2bc830706dd125e24b807098271034609522389a2132c34c9222a38f017c021808ca35315bc31288aca31725e44ba802a90e321c425551858e7e4db2895c35306921d8c184498d931a263c015510d933e268401550d588724fda7eec43923153e4e207840917513d760b8843f03a93c6631293de982710242078c129e1f09f4a2e4f0d8c524a5a43ec5c910f93bb620a8eec99ef10bc67b4f0b808a5102782c61f26813be619594628923188c9b5411b8ae6046a22ec45d09213ace31e8eb28e731a8c39c4ef58d8650e2778c62d2865035e05180d69dcf011c6704ee38bca4a1276dc1712669243e31e890e83fb07940fe4261850e0982478c03b11e13b5e2e3861f268524be2ed892e9dab0d1c9f24cd185f63342768d1c124de15a45bb4ec98a7614e424d94049d8f1e9c3d18cd515f61fb233fc5750cfd14c630e80ab0a613b061a983490ec61e1a75fc1a5039d3ad64fb87f9142d3ace2bb84610bda1e742e14eaf8bb618ac65e4e859d0a3d7411c823f21a93aae316864a9d471e74a324ea188be19e433485e10b1a32f40a587889d2f1f5c30e4e8fa8460c3c8294e87802e19a49094e859f2644ac118910c9d0706848d94e77a85a3f7273ac1f51fb209ec7f043c987921872722c7a91c8939c6213935c9cdb118c230939c9ccf117c23093ca9ccb187ca13939e9caf067435c4e558bbe1632727c5ed0aee11843d08e4582d2170a71bc16515c133f692d91a92471055e0ab81be96e70fac5b94ce782e20dc25b9c1370c4e203a4f5c9e708ce27aa47ac0a311e92a062af91c6925f18ac2c647398b12121a37dc43b26491ae62e6892e8c1f1ae437d867c8b7717943ce93968b53003c00c80d28757013c34f922c84c71ce4399867c849b14646b041038206093413182bf14ca335ca3d8e9b1d4209cc1d542638206299466b8263049a18fc2dd860f05820af47418ed70b522fa40718a528c1f040c5328cd704c6093431d85bb191a0af42d48ed68b773c14307860d1dce0f5c92a82731ccd0eae74d827504da0eaa2d4c237045e08d47868ec1288a3912131ca650c7a18ec2d48dd10c7e30ac131824d153251ec54045a984c609346738407049a2994307860d0c7e16ec67e8e65181a0f541eb825b16e618fc31c81e10b512dce532863f0206335c5b9814706762fa40678eb51cad33f620394948b77101c1268a650b7216ec1b8842d080e18ec307860d1cca35841eb82c3058229e407187dd1d0d339e16482bd0fba3be2540ce6d05823a6a2d4c35b1d2d0eae7498e55293a3aba131c60f0c1a101c12183d70b7216ec73283710206299466b824d0c1e1834203824307ae0b2416382630b520eac78587dd0c7618f431f8c2b1ba220660718a988b5318ec31f83c3982a36240718a8084c73a04136827504e639dc742949d1c9d0936307860d04c6093420383d71d1d09361e18263049a18ec31f80ff1d050f0e6738263020616a41e18819055e33f21e1c5a919ce098c081874d1c6e0f0c67ec24d1dcd0f0e1538cfd04ea3b541e18ebe99fb1d3476d83c31d8d206677c8f0b04e609b413a8e711d92527478c45a984c633f4532860d0c1616e42d488190f821f1436d86970ef61d5438289bd937a26fc33e48198c7a18e440c4cfd8b7216a43a887c5292d339e532810319ad16de35f869b2426003c11443c38c7618f436182290e92003c67342638786040ca3d8263288e2f8c5328ea31d6639d415b8ed084c751ec0818a6519ae0f0c307860d04c60f5417d8cfd0df20994012874d0eaa16dca464e7d8e4637322dbc6f903e216dc2dc91ff0d421b2433e4cfd8206299466b85b90b52395c19e8cfc84c7040c5328cd71d1e098c7338f050df209fc78743c3a8f60f0a737c63b0c7e398607080e51879395e7788e611cae09ec7374a69a4ca32e21e1ca6907860d2473e810314ca523466b4e7d809646ea532ca6523090a36051828c9c6f38dc77182711e1138de136827b1de9299631c863f03be29947558343068a3a4c5b98e7d047608bc71b93b31d2d50f6382867c91cb079c4724ed985e6113a761c06301113ad63aa943d1d6a3b0c1178ed89d6b08dc11e8eb4a4ab526c78792551dce09b4760949d809a50f2a4dc27504f63b9c76080a304ce0134673c6652425318e34d91ee96e718e42dd863f0b52077c0c94a698c7a18fc15f91ff16e52996a3d8a6914ca115ca3d8e751d46040c2dc863d0b7618fc1658c63089e0bcc1b7928319cd2dce5b9844ea91b395474982791d41520616580fea8ff1afc11342f18ebe0bc2a3bcce90fee33ba73ec63d1cfa1fdc65c4a65a8f62992a35c19f254d511634d8f15808e484a778cef104fa09e47844f1391be23ea77fc85d102a01f277ec081102a2172778cebf04fe3b1a755c5b90b5233f63e08cfc94cb))))) (q (q (q (ReplayFast.packedGroup 6 0x41aaacac4fb2701564e0978930ab2318cc3109368ab1f135c2a280e50a4656369469270ab1715d42bc878cab1307640b292ed2b0d53362a994cc8a37166428d88aca3bf1ea43f845fd89a61ea413487010fd1168e2fb81c48387070c0e085a10b4617ec2fe852723be1f7aac3c16503b20752ac2c7d10fd1560e017868109ea5606253846ea86f0674a1b460f8d2e183a9cec131126136960cf840d03811b960b487a124a91b7e37286df19a936266c48427081a37426c4cd890836369299dcdd70fee388a6adc8c323a24cea2cac84f273a23242ca85249827356c60953e38b8e4f8aaa2c5c72a894d3e3d2934e9e33172478c5253a4ae494a258c5d7096150962ba9424a823009ca0845f58a9217d2980c5c926014e262e4938890db15044365337a66e1fbaabfc33d2afb1d8c3c64c8180ea320290ac5ab2429345607180e11a2955ee209841719f155e61ea83d905aa113a46ec0e311ba148aabbc7d126a155d637087c2aae7513c02484870d461f0aab8c43306e2087c046556f8e321594287556d9b761fdc6fb556b871655a61bc8d68aacf377c9b8c7f71c5510ee21d937099371cf49a84a5b94b601dc64d5565876a0dc2ab1c69d0f19558652f8077193d557e2bd8579060953dea7b8770aabb177c661555b8dce1332aacc6e10f7d4a7646191d101c6070c0e085a125395306a608b0f06f62c72aaac6e32aa906862f581a10329555e2d78372aaab1b7433e5553882e340a057c7190a1e143426e80af198e0a82aa8d4ad0541553e39d93b4aa9b1c64287554b8a9636ca931c6cd00f2498c2578dcf091644a2aa4d1ab011950b60f9942caa8f136c29c55458c3e1602aa1c54b1ac14ed626d93b4a83f15d431d84db0ab6514ca0f52318c7648c223fc47f0b19550606d94ceaa7f136c8c2553d8c76136c2ad9453233a1c5438891c8a76f136c9db5393a72629f2a9dc0e7156554e6369846f2a6f228c47e533b81c64cec2d08524a20b067c882455789b6155c9b654cd80ee044aa28c073256517c63f487eb0e3a101c9ce81c10be217ec32188ef0a454d263109348a83f5144a6651c98cfa46dc8e4533d89ae038c99e539d909e474446488e9283d4e4e1bd8a76a253136c2ad939ca20b03849c9490f89b6243a7c4cf89220a08c4894553588824d041b853478932170a8cad19503894c4e2d69346a47b48f4989802aaa670f9c66b553182524a6244dc433113516160988584aa5f0054013814eaa5b32fc2c985dd241d3b1e76387ea90f321e4479552baa562bac1c88b0eaa570e4c1cd8c6aaa5309c4843552780661a340ff41fb8d1a07ea39cc0530e7133d62098cf4aa4b16ac29b552391c621a276ec40d1db94b9e2c692e7197d54860288ce0aa3f0e34a8ec39707322b92093c141024d546e209841b175154660b084130385545e1c0838d171554560f981ef06e5356e20d8d5aa7e30bcc9f85513a3a22252a88c1f303e20f42256c48d0a8212b2a87c43b233d54363f48cd115f5542e12d82deaa131a7c34e8cbcaa0f012c0a848dd9196214c0de446b88d62372a82c7eb0fd21cf4223533389ae4cca6dac54d1b69223644683b2aa07017c015550182ba058459154ff8172119c49454fd806607faa7dcbd9178e119c5e641a7956e2a8c2338aac824f069c09354f9872e0e0463d5359a6b2142aa7bc661123953d631480bd036953ce41987c905ca0ec268bcd1701c629c29edd3db0381207e40f80c299eb105c67a54f18f0a11f42c94e71833e39c2a77c0b703694fc621993f0a9db01a407c53f187f24fc2a55c46729564d6aa75d40101a153a68e1873b0ac2181430385350b7a1fa29adc54126b54cae26b932b09f1539e2f38648a9cb19f438894e389ba097438254e1882e104c67d54b78e7a52daa6fc3eb175d139e30e86fd09cd47f62c691fd197d52fe23294bea6f7038c26b937b0369537642388caa9b70e041c683991619535e1cb838d18e1392e2168e4aa95752aca6b54d9905e235aa63c4d7298d535e2e586250b0153563d592d0a643038c26b9320a9a71a7c2404b0781c62c1aa68c56124dd533e39f8538a643070c99094c6a34f15148d354cda36e1872a65d16109ea3faaa64c46500e6530aa63c5450a414dfe2a784d726fd53162d987e8a75310ec9d44f318bb63cc2a61c5e309261574265524788c2491aa60c393070e348aa5fc129125d52f62ed9401250d4f4e2ae84930bc64f4c9cb54bb8d3e1a5426454b980e64e5aa5bc7a908821fc2a5ac7a908824f429edd1d30221470e39d856127b6470c32354b18c6e52c2a59c7a90fd152c626b80e30a8a4dac0de8599115a212aa57c4d72351360620d84131b0152b61a9869d1d813b661ec8ed907ad127624e86c8a957232446a451f89ae230c44e85990a3d52a6335867b0f11529e33486790f11529627d822a9d2f19c433c87ad268519d633c867508c63a5aa51c05f01f1289e5788079144d4d2e02a934aa943014410650e1a1c20d2a3ebc6650cce1f5aa4fc121060d526e112822700da13ea943c5db1e624b9c49740af815e09a225cc4b9250d525e2d685af06d952560718520a91b017c044546b8d4a0a448f74363850a51aa1b0c36306c2170aa3dc7a90fdd51b639180e527e551ae05180d2a8c71514991545d8d4a0832a23c69d0f0d320e03a8c828cff18ec249867ea82b) (ReplayFast.packedGroup 6 0x13a406a565f82f60c9c11d812900e6063c572565dac8e41aab2dc26b2861596645588170105592eb258fad1f5209d47db5657a0c641c413a9066a187424c13890c2aca73a641388eacac8f42d41389088a097412c81e5529a11a09c485e508fa11e09eca94508fa11e09b485251f38d5e47ca478d03d210a15fc01d829b11e12b3e278810b15352896512906304f2421a512c27304de419a50ec17b144a02ec05e8a1c944b289405b8ace9797591c05b80bb1795593eb2796531559595685e84a72169594e05e8a42aca3578c95a564f816e02ec5e6564da11a09cc851564bac96423c13990a4ac9709fc13b9086ac931ecc3db90beac8f2aac05e8a40ac8b54dc36b56438ce61c6ab20c26b01a9083e1a1820eac7f4d54495563d89262a0433f930b08f63362b1dc14b1e6150161f09404ac730b1ca7656378bc615749dd936cac4b589478c4edb9db6186c244563583c6077c0b29308ac67189c098840d07c624c2b18c0770a92043ab17d2ef0b8558b624685490a4958ae3099350a4ef1e7493b5629a8764e9ab13c4390e1d4a660989298ac4b233c461935aac471e7499256178c4e16129f7c14d2c2d4cde9f79336ac4302e431585db1e1a210441d817f02524404a5e8f20a71b02e49958827271955763c1955cac3f10e4984561d80320342b0dc627026206c2b0cc54925f9585e25c87beac2b1c8c3ef56138c5202e48d356118f3a4ca2b07c0e502254f1631a86270ade067495287cb278948fe91f8cbeac1b47449c1533d8a8a4cf243ec7bf25161b2c43e560b81c2582621781c0ac0f01cc39251d3a84e474ca20537b833602e42a2937aac0b4cac41e5603a20a15449a95427882e509ab00c6990f7957fe0b18ae0abfb17a4268464982ca1922a50c6a5294157ee0f981ef06d156063429580801706943e8843d07ad001e005800706b20bbcafcc65b043557de89b9121054e40ba867d5f7219e08e47c455f783ea08fc7c451f3a3e60862990c41b02ba4c82ac6c4d72b1a1482afac62f08ea1422af9d44d0eb5476e18991daa6271e842f692db0f821a5cabe487da4ca4c4c094807310f90f1e8f586f9078e099aaf8c10502fd2fe620393d1264a2fe2209c413081a355a8a9c30f22a557be00e802301f957b60f981f107b52b7656e8c8499eb018ca434c0b815603f25fcccf52bda302c2058bf8abdb10242088bfaabd722ac40b807e9c8b18f472255e982ce3cda67ac40d19e94f7655e93dd156d1dbe3b78ddea9fb1a44a7e545182525142af3c73b26a1234621a88d0aa931e8432f48318ade4a944238830a5b34b640b48ae1008a1e842f38639237e22043019548abcb1ffc92855e38ea25132af0c0130611577e83d82351e8145d63db9174abbb08ec11a90caabb7447c11790f8abb30c4c19490e6a2eb1ecc8ba55d78a9e119c98055d58e624db2a89c5972a2620f2928c62724a1574e29980feaba317b43ce81650c7e076449986030c0e18242e1935116ee073aae7c1d9100d57361f58623101d52060e69480a3b70e8c8ed95c4ab970a3c77354598d1a09f4a2c530f82ca076475f45d98bb21edc98755c98f420db2ae3c92725b201140aa543d8426446a9dec48d27793d9e0aa81948b4718dc46388cb101a214c2d1464983b2179ca1e95868a5b07642f381710c721ea42218edb258e561c0d186150c92170c2968f6691631e8445855bd80de08a2a99c5e52569513642c87cd26a150f6a2681d0a33b156c8ce930b28a64bb638a867ca29746c497351018c5646c494346958d2a1efa82bc171201b078c0e84fe187c654ca59fc79d0fdd2a762bb85790c22184ca1e4a5b94b6410419590a894b70c8c192904c944f289c52d807b00ea2a72513ca27167d121e34c84869f5713bc252846e900f179c32747738afe491440387729107402c83482ab20c5155628c85548f8f220c3e3877084a31bbc1284201a3ee0802400c0e504264032198ceb514190cbe25f95bc865b347c68e87f91a210c7e40081fe863b4bb4227431b9f3e04ec7d543199b6e15246e54317803200440464315862e0c6c18e832f062a415a18bc319062e440418f90e6862f0c5c19890f28633413c828831920a50c7618d9055063a417218dc333065a0c6c8a54aa78a322a9a7ecc019002202227dfcfd91fc209fc13a8fbea62316e42d987050c0a137498855c58ebe0bba439c09b23ce03b44118872ab871a1c0ff55c1845e07fa8efc17123be56fe30d81d6ab7b1a6437455bb8bd6491c0158085099556e6310855125bd4dd602f93fca657230c8e8819b2679202e3148f311d5e04a4232932b035d1dd60c99375031d04ee08c857f0ebe04ec40587748273046409c55b7867e460aadac01b004203f208fc11f03553c3e27a8f0eab6702a4134533f8ba2188c99f8490ab6350ec08849c39d66270aa26c1970326017c022944cab5f15ec2ba8154ab5b0b1c8f853e58bc205249f255ab8ec60c0aa50c347294156a602c802f020a0202ad3c46f1146218aad2d23f1e61568e939813711ae568642381aeab3f017c0459399802203f2298c5312731503e03c854f04bd05bea07944b02de075a2c7c5e10b1d1c0638082669d533aa4879832122953aa6186830f22013a9e7538ea90c39567629a8539093603e2acdc78d1caa1e2205fc037035a02faaccc0970185565e83a90390afe)) (q (ReplayFast.packedGroup 6 0x1abc11b88da801b046c2c486d5040e0cd41a0830b28d6003425e8f4c801b046c2c486d5040e0d04185946b09da0a8c00687730cc1003608d86d528d61624103830b06820cd400684bd2099003608d86d528d61624103830b068209ac38386cb048e17cc02c8005013613b41648035066a1a2c22d81e90eee426c862811904821ab400647778236162436a8207066a0d0418584bc8dab00142c4811b09da0a8c34582770dde09ac36a965b19c2572c7dd80511e3a3e7c74d88a119ba237c4728fa7058a0b247d789191f711dce11c87768dab0c2c1a083431f3e11b47dd44bd8f6a1dcc799903f0ebe12f2330d03b08da420a2f9d019201211b63da87728237001413b811704d63e9406a811704d61624365800504ee3e9408d90611d263a44345846509d213b415182c5059241a483985f308de11b40168035007e15f479c903900c64ecc04681830bd6033ca52802102aa0cdc91b8565099117ce377847188e22282276c26b05c511c646f8918848f027c03482c701fa51a43ad855b01a9046e00282770dde07a408b86af08e213b479c823905d21ddc8eb82470552046a276c117000a09dc7d280430d5e09ac11b82e923ae4dcc80544718d5e045c00282771f4a1624345826b005a00fc81c80d5019e4dcc2748021201608dc8eb886310d2228c470846d0daa15f43da815508bb0d1483a42e98d1651c2095c04326e5046e345845b00b623c447d88fd1202337433087fb1146205472c85711f56560423880830102057c174879509da17340958111104e20b4461811b0a4617cc22e85a491e31a2c36947778d5e129c345947111c9162638381172cae592c026800504ea09ac6708c6328d6428c2c4904121520c2c13587b50eee1dce01f868b1d361dcc934865b12021b3a45ec237195d162613a946b215209ac02692130cc6318c8518ce106160cec84a85890eef128425390911e8116263af87b504ea1a2c25e8f410b121b5c36782370d5a41ec82590a68b131d7c3da868b11fa22f43b844bd8f6a1a2c1208771245e1b5a002c8f121121a2c25e84a1022e418c383826b1f52424c002858919c2082402880470d3640f479e8e83211a0cac120817b15c90016383811720c612f425088f121121a2c7d4909304d6592c843804d18c60c949098ce1211a198c3da8777207a0cec842875f0ee224744928cdd10f649a49009077201e11bc00280352b8a3cf41aa8e38a01f1c1c13596612c951dde631908d007e1dda7d4c26b2cb61a942c49213009a592a74dc03f248916262c48341007e40f2478c11720c6229e13589b28b130d041a1903d2126162492244bd897a3cf408b90630e0e09ac4d990890d1600d4453908d0d3633b463192132c963ea4028834309ea40f484985892455229e25e8f3d022e418c13589b32112129c1208ca08b130d0c849857f0b111dde4d990890d160134a358ce121260c2c2bf9245114e1ff43da87768b130cd414d9084897b045c831826b288a423434080470e0e3b9c78a86a50d4e424c84490912c963ea419a834111e107de11986af00ba51ca08bc27104fa3ea408b8f3d00863a6c3839653211e09ac2c4830b201e0014020803d03ee591c81e8345066e035406790c3210a0064010875f236654a43da83170942162c25e86d702a223ec0bb818319ba21ec8ed920106aa529483b51b3897e0c5a807c589061609c413e8fa9022e3cf40218e9b0d1a1c1cb29908f04d6403c81e834501aa033c26f8019004600948d9908d062e3f6425f84c7098a12dca9381830b861aec28492690c0e2174ae090771c7a08a498a82c9262255528d9c707211e1624138900f207a0d14861827d1f52045c79e804304d6033c185868d047a1ed40ff885f11c21b5c2508316a01f16241858271022e3cf413e8fa90d1a1c1c1358129240e217c470900f2a5208f4b2e84a123661b4ab2fc019019d59760219091862e033a807c68d04e209f47d481171e7a1624185920710ba49a40219527011a471c031900f20ee08bc18f87512121549e13881171e7a1a340fa8707094212fc262965d211613bc23740d3808609ac0488fd9094212fc069965d09d211ba903c04303fe570411e9077211a38f403193b302d202342638192a3671aac35786ad20ee4244825c063059208a22c4c707211e065e1358404822f09c413e8fa90d1a1c1c0fa826b00e600cc08b965d04761624b2f903d0096065c8458fab24d2217406a80cf03fe008426f832902aa14242c39092832f012c06a80cf09d213fc0108155029e15f42f08473032e32f4934816910ba51540ff830f210916260fa823b0e0e045cb2e803304e209f47d4868d0616549c42e92691f56422c2c495810eb242322c4c26b2cc1045e383823b2cc6045c0bd904a85e30464178411784d61c1c847827104fa3ea411d9663009e00cc039868d236607fc42a885b0ffa045c84983450b11045e43d8177022e0cdc84292070afa054490cc021019d481e3af9206822f05dc0a9814f0afa045c09090850ebe4864ae2566384e209f47d4804f006601cc346870704d6599c81e9665236607fc42e88152cc601f28d9c30b0b120ca48614589809e162439c815502a6058c8d9566784e209f47d4868d2cce0c2cb2f5667809e00cc13581ff10ba2054b31807d2ccb013c06a937309fa403c084908aacc701649b9900eacc3) (q (ReplayFast.packedGroup 6 0x333c4998afd112233aa667c6072966333c66b838119a533a666b820f29d2338c0ed8a67088a073421e85491982100407284592059334e3ec890119d526de3c989b72a31332e22a93da97c3189c9214b158c5202e40cd93cf1a4926de0b085f4936b11641784901920233ba496c4c92bfa1a8c9d649258b7a1e6c9864901841e17944db89b52ca123f690f959490e317242338541091a21c247dc13100ee3c64478d4d92869237e3ce93510e9e1f1246dc19b0d71231e00a952f250d22f69378f311d5e014c2b384b8915704dc78241bf833612443ff81be914701e43658334833306641ed48a18ab61432441c7632b6d21fe303870490d341fc11e9060841f083ca3b8cd6907f1e7c36d87c486870d0ca1842bb842610ac39180e5057520e641c817e8c3f0114993420f99d220fc30f89b7136a335c107879d1242336c434876b14ce240c2a988e911d623cc8e888c30db220bcaa2846719be21bc2c49585289a2bf466987c500ee31542d58bf72252314c671960f198121be38e873b0e7a338c9d18cc090d326d44db95e30f7d20fe66b8ce5136a26dc107879d0bbe4af2412c62303364d4c93f4817a7da231a3e3c7a306051e5601a95808eef02e49ed475d8f06053a36ac01f005205d49a1466180ee1234072854902264a3429245f38f3a17a436f87c48bb357747af4593837a23a42cb86428b131e74a2694648a07170c5bb81d689ff119c43644ed8c7a5264b15949a85b30b64a4c44c780a6120a25bc6e727a911ce317941e88db20fc970445d8abe4db21ddc079066b1894aeb432b8ace49ba18dccef0fea33aa178c62727390ba6314937a853710245f042538ac2338a123c1db236908762a480770bb108562ea85f4841f33a43fc8cea840f03940f4c48d2b19059e3bc8afa82c7470c39d860726a104ee31086428237066c9de41178e46563a076c12f2b99029602c84a701024fd436b4095ab3a03fa002c26b0e0e045c0529657000a1012006c7b50952090436b4005822e001413b80a51f4a0034835804f0e0e595c7498e910dde09ac9b980d5019e140c04a918708020c2c1d383c107764194834888306ae094c437887f042a07ac3af845d2071034e1648e5c814b0034002827704d602944538fb1009a083c85b8c6321661ed406990b101da411408d8335212e04643af832b0d1204ec3e382ee82770d5c1ac90ab20fa0b14171411b84d6013410790b701da41141958c6321661ed4ae58f43031e05ec3df8b1881db013410783410439034e13b8fb1023609ac13b8fb118c642cc026820f216e1ed434490450656081c90983350cc6425c3af811901a63d0c3bb907d0d5e08dc07640d38482034a076c3590da20bbc8fc88fc81a71ed425486d711f621ec17883a708010296006800504ea09ac4d9909e813713f406a407f8d5a1b4c47d8cdd0552239201fc6b30a3203b439488e31049003601f800d022e026c837807f207205ec06990612506402c0528059006a1a2c2528fab021257aa069d03902f600d4345805b046a1d6483684a52cb23eaa052c75920d901fe0068117013641bc002803f04d609dc7d2804b26e6402c90c80d5019e02943ac8059006a1a2c232870720da142425281091f5618bc4558151102e05dc03f409b807e00342c4800504ee026c7da80d302370d0410340d384d6013410790bf006a01cc2329049031e05ec195857f01a6426419a96490535034e345813a813700fc01a85890d16001413b826b0d3648a404d8f9f19da05ec1858343066a0c6c7dd409b84d6318a01fc00d0b12001413b826b007e026c78e8c631e8d026e1359445008e3ed410795cb217e0d0419a90490236426201fc26b022e001413b8fa51e72010c9b98117001a41bc13580050dde1a2c2c482771f4a5974262906d09de1284021846508b607a4805809b01a60184044818302d2058c81c8e3d007e4184237805d054e228490687fb04a604641d3906506020ce4184830b20ea565c3ae892c81a7003408b906f04d60014377868b0b1209dc7d2965d098e3a4425b8e930b861aec80584c520da010c38387510dce24dc8398519055e059c81c92650eee00fc83080d30d66228446f872882cf1c1c06a80cf00420294afa8155068a41d43d98e16801b1624232800504ee045c135800d0942129c2518167048e3e9479c804b2121091e1a08ed500a2572c78e8f45043b035406784ff004205540a785e11979059e00684a7094216240028277022e087481c8f331f3e011cae5946b012202343ba8335209a499403181670bda40fc3da903b06de08dc1ac8c78843b003425384a1000a09dc08b821d1f4a09acb2e8f38843b0034253858908ca001413b826b043a596c123857f048e1b2cae58f1d0f6a0cac17487bf1a910ba62c9862f01a90a6e58c8ccb1629091eae58f4c843b003425384a10b12001413b826b068608747a68fbb008e424210ec589066a0c2c01f800d094e1284345800504ee087478e809102ee0c6a10ec7b50afe013408d8f3f011a02443ba806302ce2b842f088bd20f1046e2bf803f0d1609ac14d966108e500362c480050dde07a4135811b09da0a8c36a804d040e51ac909830b06820cd4331800d025617cc3bb86610d5e0174123909b06b208dc174821c848f1a2c22d846d207e1d7c3da82468eef018c9d9822b011a12f60b4920a848f) (ReplayFast.packedGroup 6 0x164c4c4431b863603f475f4ea98276278a37dc79d0df53a862f68f8a943727dc3fb8a1a9d1f05740cd93aa8b27188c0cd854b01c616546ad85929ca74ea407e49d58c46490a4e1cf9f2c9e083a09dce53138627dc09d8a010ff2262474789d51d1e0e64750862707c6005c0148025003e15a473a89ab2b9e25244fe937b22193a864ea8ea125862592750cea1140927561c089d49d1f3a3c3fc8a0d08d7117c00b8461003e178c2b4846a941f1fd45074e8f8aee11842f58e451a49399e2f58e449ca704ec50b49c393ee04ec50089c313f6262450b8e531cce3a8473a493b92760dfc4a14e75873225aa733c19d07c6252478688431176281423396129ca726ac4fe4d258fea286a4e1c13b066111ae04484ca88d324bc76a8eae81bf110c8ef40dd81ba037c234846a9357117c00b8463004a18b47c685630ace176c9ac85090e32033a4d4c443091205c4adf499992d601dc4fd49979ed627524cace8f0626508a4c9c5471049263610789679cea3efa4a7c6e7011924fe75483252bb124a69a993828ceb005c0148025003e443209dc13b13ed06ae0ec896682af0574a58413b827625ac0d581570c72393c4ec41ab940219d40d58157125240f44fe492986aa067c1d38d25127e1f24494879d2a0924fe62a84d7033e18cc425884f235227ec464898926fe0f8c3148ab708be24bc094880f127d055e0ab8a0c8ceb055c09d8a010cea28344c4865f03b224a44a4819d07c6005c012894f13fa259e3168932929f18cc27484d70c523c3405c80d1107a394c44e494181723ec2494c7cb143519d64b3903d18aa1d744a6893b12c225744b283e3033a3c3423388431176584a0d5ca0102ae266409d894f0052005c00f80250c72393c4c687af074e117c2bb903d18aa26544c98941035625c431480b907c606740da88431176584c2338997125e46d4315814b030219d41ba89c282af24a44d08929135210340cf87f71356055c7338a1a82af055c0ac8eb31435399e759815908c215dc2f68e450f3a10341d3845f2a0a28143038e55131204a41f181be935304ec4b549298fee286c09d896b0cbf0594759413b827624a4506813b0cbe26240ac87f713524a9441b88eb273e26ae50085470a7e399c4fd49a98c7e286c3ce93430bbe281232fc9a9027624a450687f714360e2c502879d0cbe271a4d4c13b1252173481d8f6b0bd2262495281310c4e210441b8583072a20ec475817f135626a4252939e925305dc3ae85e51ed640f462a904512520dfc4e6492986fe27444a18929139d411600b8029004a007c1bf918a98ab15a4733413b82ee268409d875d131258cc502413b98aa4744474840d02ba280450685d3027627f44c483e32c66188c0df8a052b2604a4aae89c68277150c09d503d8bca3e3281dc37f13b140663b58ee28ebb117c00b8029125e1d74757500f8f062bf27eec5e10b193a863158ea09f7702dc7d64afd8bc22bf2747d42306223a3a7dcc6390bca4d0a7d4d08f2cad3dae3d08f6a9f171d443e24f6b8c7e05c49a14f618c2618342e14f4d8b9e3d827a3c6ed0d1a1c2c8fb94609e8b56c4321472d87ce53ba395d43b2999196639586590e593d0e6248e0905d2386279fc0e3104e49c267ec62319f9107620e95671c4d107620e8de09e671edc8024e838e2e490272ec8e310e900fe376803e868301441a08ce09c731a94abf4cebac9a3ed2674c4d7113a20f47864ce5813e501c9fe43ad9e7a3cfc1d68f4099c70554007939899bf017c18b80fc895b123423384d7095a4a6c2904c61917613e2582c48d27d612b2494c19d0bae119c05c813112512b8e5828ae300ee3182582c07500f22c12105d2890415336e26884cd08f2491a664d1ab23620222660c0f7276d2fdeb0b92990d1e53da5bcc4652c252bf60a585908973014c25c4a678f5254d4a41490182965572437c54527190c6e0b28fdc841f083c3d7886f0636335a46ec0770baa05743db8f8a90fb189c2eb92912531094e97d8ffa841f23746758bf71982083c972853f236a17947c6892d19be2de466d8a6719ca094c57e887d01722402660c20f17ee076457e4bf797ee083c2f28f8d125a337c5bc8cdb14ce339447dc54f11f52fde10785e51f1a24b4937856119ae337c5bc8cdb14ce338c31480b90bae01dc43684651d5e1e0c1c58cc892031dac23385c925e123766758bf7041e179446e8f8d19bd17de2fa880d0bee4e2a46ec90114cd22f63c187db917a1efa2ccc629033618d426b854526d64e2c46e859910961f6c456490189d2083c496890098b7066cb029232925b17948f185690dce248431587bf0b7a24b2480ccdb1202083c2a78c5b16f2066c05c8cd70836474c6608ce30ac24bdc30294cf01b64f6a129c20f04a64b92669c56125c9316e2a7937f119620bc07193a718b5333e2eb8f6a91231234990486f94ce083c448873d198253a467180e5199e478c66d854910de232c4178b7924e2044c66f80771f1a179c57e4ccf841e224439e8cc129d2338c072871d0c5a337c2a293f3119620bc9388b789123083c66791e319b6224432385e70b5a1fbc674864c9123083c66b8ccf23c653a4671853f0ace299c66f889119a6336c2468e3907322bf272cc44328f538e610794e919c607645bc8bf701c656326a4c0b9035e210c677c82d286922463ec8901041e)))) (q (q (ReplayFast.packedGroup 6 0x57040168033007a38ec7448f251d3100062d985b504220dc41758ee506b608bc2ba824b10f6215400092e304363bbc32895c1008200cc774944f1c75000611785750002016cae095c31c761a4c176ceef289e3ba2175c30b061e557c76f424b9dca0d6c117824b042e0a8c175424b8d5e3bbc772824b0ea23bda175c2ed1dc23b941ad85b30b6a08441b8822f0af215ec10b821b00120bac76f830918aa0c12175cee506b616cc2da821106e2184c175842508161fac6b542ed9dca0d6c2d985b504220dc411786150c2615e42bd83dd06420f5c1848edf07520bac17680092bf13e7e02185770af6027ca8143f388b20fca792c5750af63bfe0c381508e07217c4708702938316cc2da81f303de50b492a8edf1d9e0d644e04ec59dfe3b1413a8eb69dff09ec1368ef29df315d42bd95069d7f08c4019832702f63bfcae045558212155201fc107007d155627785548e531acc72895230e513aae1358ed5068a259a754d20f294232f274dc32922a531be34e958a804b0e54637401f803e009407c441d8f5e107472987f31bb50d86a408361039a15840ef4e978b92482273ac1291e312fe67298dde86c307340ed836117f207341659481080e036c73a81df0bce3bc46148de1152e34445df8dc5033602e4b0593db109e153c4168dbb29720432424c84922090d861b08e75839a5204a7481de9cdb16f43f3853494c7181429a4361839a076c0e682cb089e2fe4a40863b25b605a40ef926f0bce3bc4323860314c60654736849327a60d8426486a30d4e0d3c4ca8ce09cdb0b2c02f93cb0119298e0e681df0bce191c304860729023bc493786410596113c5fc92db030e4e5c5314acf894a2b3a725c54f2881298e165844d089e285c9e5815505e631541ec836314c531561fc82e294c74f2c24183d924ce298c62a8e4b1a4a13cc22c916498ab31543fa8df308ce3882297c63b0b6214bc30e4e53883a1fdc3fa8e249c9711647f44d2588b2458268bc54f1f0d33866a887f51aa52fe6a4082cb039a4a0c3ac875103b6077ca74926f2c6e179c226844f0c8e181429a959d0b7a05a450b93cb06de0bcc0aa8bf8919b233477c905106524172631cdbb08ce375a62acc5508ce387ca748e2298ab37c4a748df697f30c5c9a64be78fea2f7a531ce070fea382a50bc01b004203e2507cd4b08ce34f2466cef906420c9482948a5a332111a1e5c4f50e890f261e583c88d17042c040403f80ba00fa2aac68b094a22944668554807f0ad404b803e8f4b1e949274a01824205424fec1a5272127ee68b80e12a7527ae24093792c0121ce0c3961d260d167615788728a37167428d474580821d124f3c02f17cd21c6312887093cb173494c49e38bb64402345c68b1f5526862bd89a093b71734b0b49d989c257524e8c68f1d35273e1488c62853b0a74a4e49cd9cda022a4dcc08b24a526c63e8950c8a3f18cc28f49a58a8a4daa4d0c5b52459226e3d5889a9333547ca9549798c5652f24b6c41b1c9511463ff8f0c845b1144116806d243d25963cf86bf28c924a6311892892c358a4481495d84420dc24acc3ed29dd25163e9934e928705ec04147458d261d140fe488580c6034a16dc2db28d1030e06193e728b1030e01c84f3020e030a23fc62f08fd1dde1048ce10cca0044133470f8d1a518216bc2d728f904d6830830f20f1046e31380b5026a06c2045c11b0f5e3ad4045446b81ce105c0e0408b8236022c73a89f681172834500811b0116262475485e7033615dc23089f71a4a25249d48e451f1a038ca7089fd039715143bb413b8bce076a045cea9011604ec506408b8236268438789430b5e072c4ae8eab08d6005c00f808b004a03444ac89e712fa251444289e492bb046c69289a1128625562e09328839717040e589f7264a34924a1c9a1004a007c4a1843d1ca64c224a1c9f71a4a046a387c9a10c7e046c3d781651d521c3c4a185e725523a5a4a1c70f0276046c50789ee8e1f2684754813b087a1c3c5064347997a0d1c2c6493b88be005c014814f294e164233ad63527ed0c6e2e0900c821f01cc087413b82361ebc75a411b863619d44fb8ebf0c72285c09d811b1c9e24ec4aa8395134916162e6862710961b6480c8584927724ec50b8ebf023618e472784d312da0e544d8493b942e3afc08d8a010c72393c62a903d129225ac4fe889113f5046e50b8ebf063604ec500893b139640f462a89cf139a15044a189db0f3a2fe4ac293a91f721c744dc8159023625e24a1d03d139e31544e689430836038c9bf88cb10a625e44a6c19b038124ee75f8a17140226248c6884f1192252462a903d13fa4dfc4fd4593885a1e6453193848637164c50689eb142e280418d85e51ed6076449d875d13a225344b2903d18aa189c4b0895d0172119c2e4899910d927462f28f6b208a17947b5893b002e00a43ae815108be00941bf89d1207a315409880d1139e3e8c4e6431b93d6285c09d89e30bca3dac18d89d906fe25aa4f5ca171f3e117c00b8025003e40f462a80d1128a279c4f2897d01723ec40ec89590eba022c03b89eb1e493ec64a289e70172117c8da89eb1f613e7e2c989ee9d7f28342c9ca170276252475f8f9f0e3a28042c986749f3f278cabb8a1a9f1723cc417810e9d7f285c50d96111d510c6e0b28025003e0c6a2cac0e70e4610bc2ca81c28b27) (ReplayFast.packedGroup 6 0x16cc3f48e3b0476325a01cc0390012001c77080011d9e1164041813f0d7e520c71d823b18be1c8c646413f8b66169c77787c50f6e39f468740838e3a18442d888630a7902063ac87c480731f747724009800e3b840008ecf058a3b9422986150c260f5c2da82c703ae39ec2d88611059214f477b85b326820f0c00487dd185500266c484271031001e0008ecf0c2a184c2d985b50012001c14a8039066e012c76f937301024d041628ee506da0f6c0eb83571826393201cce99000e000476786150b6a180c2d3803901020b140eb81db03be0654031804323c60232040c00700fb0a541714039852a03540f786110af215dc2d8860300d20b1c9fe9373009e4672003c009000e000476785b30b6a169c72d803900fa38ec11d80811dde570c42d885d111220540418e89032a05ec4f38e7b058e3a641b08ee5027e0ce477d87c30f6a0e941d18411161104fe77286130b6616d476f836d06ae512c5928b0108322c72041ceef1c7616cc2d38345066e3bec3e187b5010639ec1638e991dbe185430985b30b6a0d84772836d07b60d5c6ab8cf90816359a041c5750af656a44f384a702ee3ba40298150810301f471d823b1cb600e4004800700023b3c2ba85b30b6a1afc9418e7b00b2025c04089e702ee05ec7448337288639cc11482c506d902060f288111026215c0ff94fd0cae3bec3fd8339068a3b7c08c8e8880fb00240008ecf03de185430986110aee15d42bd85b30b6a018c03e823d1dde1afc941944f1c7a08a40588ee914ce0b140158ee503ae0db4022833905e63a2477d857f0eaa3ba472d86110aea180c779851109ea36647008427186501f60008ecf110a396c0f786110aea180c74c87fd1d12020477786bf289e1d5454e8ee90a223bcc34b84f500fa328a040c0011d9e221477b8039000e1a1c041407d8afe3bea01ec4a7193d002603e8e3b00123a2401e800700023b3c4428ef701023bbc343823d0107570c35687028103221403181ef0c2a184c2ba85b50d7e513c71e92830eaa299c1148ee9153a0b1434b8ee503ae3bec2bf8d37180a106c6a6407d80123a2400385b50b4e01cc11d817b032a2b92004c0070aea15ec03e8e5b007205540a9804500a605dc71d8ee904761a4c0ff885d102a279c73d80091dd21a4c0038e5b007208ec0ff885d24d200047678ef32b064a0c7774009852e1012003c30b064e0ca41878e891df63b7c0038eef047a01f472d857b249204f477480091c7501f602595ae801331bc77980071dde129c13e83ca800f1a5cac5400184220004003830b06420c3c17589a11dc20ed476f4007800208bc2ba824b10ba205400386930d1a1a443438ee91de63bec77783ab289e396c71d803900b6250c040807d094205ec39c8e88800f0004431822f0496020c77480411cf60c7c77b8001000e0d6476f857906aa15ec18483b51dc20e9c42d8897059a0b8c13583f2800f001c72d824b10aa3374000822f00123b8414a82e305460b3410b86b31ded00261ee80071cb6092c0418ee90082216c444885519ba08bc22c839d02ee3be474489c102f638ec7cf8e7b00ba0c7c9718ef70ea23bba003c24b01063ba4020885d10b6222441a885510f63374000822f03ca1a2c003813f1df600241aa84590f660e7a004ce990d16079411780010496217442a8cdd10f6216c41a80831dd2010400383dd03ea04fc2bd857900123b7c1828353008a15d477f413f83ea08bc000824b10aa337443d885d01063ba4020868b03ca216c41a800704f2002476f88970af215ec09e813f1d120d540d68309074e11641f8413f83ea08bc000824b10aa337443d885d01063ba4020868b03ca216c41a8889000e09e40048edf016615d409e8e89035a04fc22c83dd03ea0e7c3d7955119ad04fe1ee85790c062dd4150869d2b3504f62ba857b008a0cfc0aa400987ba084430a86130aea15ec2d985b505ca0d641b783d900123a240228151030e3a62004c3dd0af604a40d6912b1715001e7708e9900e6116c9348e2d0af215b42bd87fd1d12001c1da8ebf06123bec1aa922b0afe238405c84f1027e04f40bc817d0012086c97186b70d6a169445a84af13a1001e10885b30b6a0dbc76f8359000e04640f5880905de0e9c02e865b1cf6085c0e682a3088d3afe2bc857b076a0ce418348e18aea15fc55b47fd8aea15ec0228efe8d17092c0418ee90082217440a91fb10b61ff4000822f0aea38ec02d89431d7e01f40408e8902ee3a643458153068a0cdc77d8edf0ebe4872345ce3b128601042ba8ee104f20d8455b8e7b08ce5662328c6110aea180c345408390ba20540418e5b1dd6217c470822f0aea19447928e3b289e12ec777935f0d5e0ff477d4f258072000411785750af6016c4a18ebf00fa3a240bb8150928704144a14eeb800208bc02480531c763a240bd89e7128739ec431c3611d3119460418e5b007208bc77586510092014c71d8e8900b6042c75f46519dd6396c42f88e110ba205430885750c06194477786af0da61284345d359090519462ba944f090e38ec250805b0d15020e42f88e110ba20541178575009e1944777944f090e38ec250803300b6020c4a181771df23a22328c575009e1abc36986d109421ed49af8efa8497194412540018002194634686871de61d5477740018002218c42b85b30b6a08441b882eb0497)) (q (ReplayFast.packedGroup 6 0xe7601487e10fca117c10087cd0fa2181c1ff8d8f16760f9490189331852053c1cf839d05bb0d046eb81370975053e6c783031ad20b9c20f9146805308043e88d8f08da00a41008dda823b186c309867f0a0500a60bb87e108be08043e686070c7a150c2ed926f00520e8c2b686632a12053c16e8ef108fa047216ec12f0fc20b743149239108220ec6e7855d0a563d840ac8393157a333c6f942dda9d237ea0a7c6070a86176c0bb80290f9a0e8c2b695090cc613b43f0871d08be08043e4863d0a2a15dc16e85a51b8a04762ed86170c26181c2b185112802053c00d811d270116960ce86290a3e20f491c45778cc6184c303940d197a006c08e847b270115b6303941112761f843e6878919aa5034360811d1ec100a62a181770c0e3b8c3bf802904021f344f98afa8a871f4422f87e502ee054c1f2812f040227cc4fb85bb097513b629f845f07ca11b4097817704021f443038ddb25ee49bc0a984bb8f160ffc3b7905c88db080422f87d10e7611b404584bb0f9a185c303853f128e2acc57d85470a862a8c9e48aac89771cec3e686170c0e022c25d853f0aa6152c2a88deb13fe37ec9e48afa89771f44236ccfd1b1d117e1008d3a88b71cac208441d80260232208c623120508061008a7704021f446978b97033a0f8c30b86070822107422084451a4e30248c6884b23a220dc4748f0d1a82117c6a7845b1aa20e1c9c38b1a88bf3c346a08623120625640da8d3d041e02ccab7445b84022e5c3e88d2f07c60674208841d088a30242208d27231a212c41b8f0d207a350220ec201172e1f4469783e307fe181c20e8c09081a42740ef81db0bce191c2b394e91a820ba46a3441d8822080495c8d51083a1fe46a7441d8402104495c8d510c0e480ca8e441184022e5c3e88d2f07c60ffc679840b083a353c22d909d03c631c43fc8d51082217b4276943d1a4d116e1008b97083a353c3118cf30fa234bc4e289c708b6302488287f923a2354447485f3120634f222dc7e5040210746a789c5138e110c69387f91aa20dfc2c48b1a883b080467987d11a5e102c5cb83e307fe181ca7491e31a8e34f40728549091a56346a08f8d27ae159c2f3915903b6110c0ec8d2706fe2c6a208c61b0c2618f42f686e51c9e05a41ae8e45073e075c59f85f316ed08b627d822c87e71f3442c43f18d4a33521e5caf927fd0f0e162822883cb079489043a5880e51ea1d1c5db23f90e7e3d481692a2a18f472785bb03bd0e760b4949f06d90d763e687d1124e0d0ea4f8832868317848fe40298052005c22f814f1ca90cfe0b281d903a10c7e303864a85df179494a42ed83be249a175c4411065092e1748d788437105c2058c1884031f341c4838b040226bc4d68af70f3a17b43e2928b0c1e162210bc2a7055e4492108c5cf1be508061c494d7196907fe160896683f30ad415490252b6644b20f5c375174d079e236888e83cb08fc865417d87be537a0bdc55909b64c7496641798bda3e3a0aac405080204fe21988b082734f341d8411988724d5a063c68d04021c32041c1cd03bd00f663b8cad085a2faa01cd26d06b900de30994c48003000475b803d051e3b841488e5b006e38ec30a861301063bec192803918e2031c19d8edf07b232141d48ee512862982063c03900023adc01e828f1dc20a4472d81f91d1100e60008eb7006e38ec0f68038810700dc71d80011d6e00f41488e5b005e0a3c770826b0b6a169ca508e89032a0c8c0d6817b158e2b0c19e823504823b7c7678eef02724a0c41a8e7b103a0414041403d806e38ec0008eb70c2a184c2da85a7007a3b54744834328d650c47708e5b067a06b41ec819502f62b1456483e1159500f601b8efb018e000475b80511df638ec2d885b30b4e26cc9098ee90d363bbc3e184cf0f6a090401e40c7806e3a242da85a7032a00dc71d817b00023adc0f6857513663ba42bf8af1007308d41208ecf1dde1a6c35f8038806f000475b81ed0c2215d42d986030b4e00dc7cf8e5b018e3a2408c8f15288a26cc35086a51dde1f0c77485111de63bec3da857f09ea37f208cc03700be000475b80470112031c94b83611dca0a3c77084531d1207b47cf94891cb5031e01b805f1e163a6201bc0011d6e185430985b30b4e00dca508efb018e3b9ca22834106763bbc3e18ee107b21ed46d5820f07c2377a063c0011d6e00dca508efb008e07b430a86110aee15d42bd860305220a3c14980b11dc200ac1928063027e3b3c7798e5b00023adc30885b30b6a180c774851109ea350419d836f1dbe0d646b940379cf6000475b804703da185430885770aea15ec2d985b51d1205541358291051e0a4c72d80b11dc23bcc04b8037035a00ac02b80631d9e079c0bc945d067a0dbc76f835902322d8c4bb8803046e206c77780c7289e13d477441798aea3bec5b78bd9046e15fc17641559d1239ec0008eb70c2a18442ba85b10b6616d42d38f15288a26cc33186a51dde3ba477d87c30afe1ed465782371d9e2214a41853d058a38340eb8ab701c6310209fd34b112612ec28740bf8d0e08cc35786d28107025c05f40398eaa1d4454e40098eb2191a003c41d17f100060008ecf00123bdc4428e3b0476001c77084591929002601c871d0012000476786130b66169c3f4808329061afc77787c5047a1edc65b4083800e3b8422c871d0c26) (q (ReplayFast.packedGroup 6 0xffc192472b833a1cb2076c9a101da37fc0ce8623074e19045a7933b296a1cf46be88e513822cfc95c9351080e077462186070f92185c970846d0e56212c29f8243106e06d4059850f0a161c64200820f136628924d0c9a101da239468c87a1267626bc4908a051bda2adc1a18c4302e2110c92a92d693830f8c6eb49af969e0e9c32081530052352c24483e5025e07744d6c3ff208126866be8b4f06fe375a4bbc02926a103b60768da692b34e6cb0549558e224bb24a1c5ed107e2552470d31306d903b607688e511c24cec2f695770e761cd439792850116280c62848e191c2250a4aac2292906003c7b3494787d6352a4a1cd4b12860dd46be49439ac60ddc647493b8a7a022a076cda701da238647084d31c4503b632080ed03ba4cec6d3961111c922d666c892081db03b499d88b51b4d047605b81ae81db03b45a78da7023a239671087f91bad0476502933b2aee588c203872f0e6a310c5018bd9023a11b462885470a5637b2076cb4f1bae310c6be8bd901da352a470c7d92675237605b83ef036922fe96b86b4916b25548ec45318fa214c2458c54911b914c60d2863f087a4ca4298919e915705a499a48978bca4ac2446c1d9258e480a348c69115d921961a388649113222444690fb04fe3f22446c27b04fa3fb2444d003221609e48b84347a41e0d1a434c011045a4a1a432d4131d525174a9648638cd652a428b485d8bce07640b281908b6318b4918452f80d616c430e852f1815216e4f0898507c627ca42bc2dd1a75212695d8f5485bb2e5c1f18d2e82670b740998aca906b1efc0034815902a0092419cc951e3632e240ec81d07160dd4573481d98ea0de4575481986fa0e2440c481b8fee354a40cc395161920564cc881387160e2457a48098dce001a012c9991632009469c48058c120f62401c5ab0b5a1b22052c03501491ff623084630a6a022a3fdc2f924691f965cf8b9d174221c45d147e38c4a3a5a3f0c73f0116098a3e7c015004e0544a16478b93b621949f447898c6652ba178c42705e100e604c803928b11ba62f6876b1f1d1aee35d86e88ed3008400980ce8ecb2484048474786263ae239cc1692b911cae0cf888d25c11536233854d1dad1c0e33193028dbf21a411b822f20dd1b067a08241214511b60ae85d312510c96192846d0d820fdc369446d88da0c9638190950dbe0c8419290652942426a381c30f06260c3418890a920ce528482046dfa12a0c8c81f46d38da6419c19390408da70c8419190388d833924192832120e911b61068a5b199a004c236420d80a2527c333820c8d6f182490146b58f3a00a43f546978cc619b49ff469195de119c578468b8c2e1f9429e467f85f61da2228c4512709196e0b094148caf1f4476346558a6a14dc38e80db232a1f7a328c3032b561d94945460fab6a338a2dac0b72525165e7c5939e8aef06540c7856d82ca077a2aed5b902ba4bca2a1c39507122b62209c0b9108a22fc98b8f0c87bf104c1f583df1759104e5ca83e31a5910262098c0f0812305a061c27d018514ce5b18397174914c62d985308a5717a43ce92ca8a4b05c421f93568a2f3abc9088f308a07076471b44ed87d604dc92884bba35a3c6223ec43d13f911b619e945c88bf02a407e441f883e2bac8e68af4883f107c63a83871925107e1bf91cd18f10f4e024865087971d443a984d0874b1a1c11f9180849f1bc4154824e8747177c2e1403180b6239425480310ca90e7e3e687cf0e8e4ffa1cec8cd293e24fa1b5c7cd0f9e0f2a1aec83d0b2e58321a1c84908210d060ce880522090bbe37289d283cb07947af42dd826e04bc59a422d80224c12100c4fb06e507e62ef81f8803f1184045801f0e7614f20fcc1e70efe1ef2099c133177106fe0728b86805300a41008bbe8053117c10087d11b1e0f941ff82ef037e059401487cd0f9e184c31e8e59060635a4173914906821f8c2228d1103f2445c11685ed05b90d0622f8201005206fc72c8d69167e0b761bd8dde837f0bbc014845f04021f343e8860706820b74a4f81be868327dc4f98588837f06fc100845f00520bbc6148ddb0c0e24cc54b85e70fa2363c1f2819b0f9a184c31e8ddf05ba0dec0c08d690f5251ec1b784411a22441442588371e1a37142b18ef111f90b766c783e505b906fe10081bf1851079e34c8697197906fe0cd86230c620bbc014845f04021f343e886170f92181c6c789f313ee0f940f384070b12377c2e8836b1bae0d040948491267e06fc41e853f0b36474444e894d0a2e036c29c8dce83cf08043e4845f0fa2363c0f38d69005251ea177c02908be08043e8834306ba0bbc3118d8f18520f941bc9593074a35a2177c35d08be0d0c1008ddb0c0e0e4c1778dde86bb0d0c014845f1cb255aa1a1c2011675079e20f81e707a5053e3a88ea2823b1cec7074029873a00a43f087e50e3a117c10087cd0fa2186c30986070c7a363c6ed8b3b07ca0674311814f185205940eb80db152e0d0c6ef85d106d6375c2f08341023a170c0948dcf091606cc2a594dd0a490d0e4fb89f30fc21f343e786130c0e18f42f685c30d822ddc299867d0dbe4cbc6e787bd1bae152c3b588aa829f117c10087d11b1e0f940148b3b073a376c1ff87e50f9a06ec0a78343073e0d721a1c7d10f9a1f946c783e5029e06743038ddf0ba20dac6eb83430681) (ReplayFast.packedGroup 6 0x509c9ee835c94eb007c68f49d396e6007c6c149a3803e22346a841cb83960fac4d189d315ce179c00f94e91f1a134c53a8b7314f529d61ba8c0e8397268c4e98ae70bce223400f8c0714ea066ca7493a91f1a134c6a28d152af6072c69f4b0d891a150446192ce93a72234014801f0c4e2c344e994b716c6354409b83eb188e0cb426983411b552d8e44680290912274a589cd5106ea360a446c9a313a62c4c44685e7086e007c57f8b0d296a3e34a748c471a2a066c58b8da5109620dc7868e06962f36841748d9a96272c344d189d3086e007c3138aff1b5652d40ce832d081638942e389c90c8623a48e8888b220a311c22194f309112c4639d8936961b007c55e4b078b9253fa57fc3e31b552bb63198ce895cf07649564a7b9aee29ec1748d7095af154405c8e6493a7007c4e549c98a96154c2a889c91c2d272e6c1837d196927266f9890f1c0d26b603985969347007c5a989ad003e134c4e589ad1346134ca74801f088605c42448e590c0e186c38e91e303ae036c4e492a5107a230c70b8abd2c5a37ca4e4ca871b26274c6d049ad803e26b24d1c01f16a6272400f89a309a6272e62396331b55272600f898f135b2d4c4d1c01f13270dfc6c1498f83c63b6a4c5c05f08bd258e3d4844319cd1f3e3e78cc492bf1a2c3f4495b887a467a4a8c7ef0fda1704adf4867a6521f3e21e85c12611150e21e81a507b5007e00f87cf0a852066021831701a11f3e3ce94650ea24d4430385f18eb24bda2a1c01f0a86053a2c2cea126a1053e014814f26a1150e3ce94650be21f3c627885b0b0a150c3ce85ed28ca24840dd87cf189e275c00a8627101e04a43bac1df0ee91f3e3ac89cc8be31e7460594648b0b18f43728e4f189d150e2758bef0a86267c627454386fa263a275c5ed107e1e7449094650cbe313c00e801509d6127c39d93510fde023430b9345039a1d6429c44eb82ca1e74a3285ed1ec21d449a84163a5463a7a00fc01f02c600a49a885e507e71d4495a41638bca1e741f981bb252a181c3f5840702c616149f443f387e6058e0b1808b207a17944968ee3256a4ac43b586cb12c6257c438895a87e713ac5b183f289d713ac0b1808b0bca3b8c958876b10b61ae40ce89a306fa2722275c79d26520fce0b1808b0bca4ac41ca898a803f15f42f881e3003e054c01486b526a2101c39d873d07e606ec4da80ff163604dc8048ad7160d0fce0f18c6f1db6150a00fc5f10f3a15f440c81bb07e652d4269801f124232bc3b5886716a22cb4585834316890fce40c81bb0f3a1f3ca8287cd0be20fcc58089930f022544275801f088e0daa4c9c57d12d6327a3e7c7cf196d0fce0dd879d0afa58cc1bf88670ed632dc62087bf2a0a272c1f9481983c62064637495192a60df44a849498d564baa40ccc3315da15f476d8ca28be325245f2881909a615f40a986b5080e06ec0ee89b515ca00a49a8873d0e761e7449093e10be204dc4d645f1962e2bfc5898b1101ce151c2f848198d6a101c4da802926a21cf439d879d12424f844c98b7310322b9a4c9cb1715fe2c34589899316212f964a486b518de110c2a1cadf0716150c5f24af396360dd4591494992922c942698af307c62c0458fc39519092bce2be8b25037652d400f8caf0ed6236c51644eb8f3a24849f0876b11b606ec3e795050c2e1f24303819b0c6e189c2b793d1080e2bcca808929270614fc42588370db222b40da858109d602cc232850b16912bce5798b1e997b0b8420047cf8ed606ec2be95770df61cbc39a801f18a21f3c1ee88db12d132de0dd857d0df6334400f8c9f98824f1a4a4c57d15da30cc64f89491947007c657876b17d6328a657cc411959007e231801e995b1efc36d86e110b2335498a4ca395be1ae40ce8c18929330cc5768447133e252496b4c9f964a31de3ce81710886545472c88bf0e76022a592cb25145931be6368b2306fa2bda636c37f072a31ea579c37d15e531060f98015004e07b40a8834e986755dc39d808b0f3a4ca439a872f18161efc4cf8c5098171d44abb4aeda96a4ae45768ade86bb066c928835d1269301653b8b7314f90a5e14b820e896717b43ce863d02ca5744ae792030c06170c259921497f333549a84beb87c6306206fc1650c7a037c1b84ba586fa0dd463640df974a4cb406f8613175b13ec8f84ba58886059436182db0452075c03786151c892e8e1f18d0297430fac42b4b9d8c12073a5c5c19b0c4e06cca89886096eb0f8c6d44b638bca16ee3ce817108863daca8a85ba964b0dfc53e4b1987c62a22584cda31b2a58946ce4b0187c62cb257cc3eb18112bc61f58d4e95df135c073937d0b424c8a3c4c46b0f12212a576c37f18212b961f58b1a95b3111419fd2030c120cfa564c5672a992b165628e20958f239470e4ac5969e0e646eb49d380ee15244e94a9da42e478a533d27d1e192816072962c94070f8c6d349ff82ca587a382c19d07c606d233ac43d0ce90fb61f6820e89c3138438249fd8a8a153c6f349e1801e587228fc5450a3d0f5630b861907a91e363df879b0f19274eb1688cb105e044a4e8c19f0f96109c32a49c181c612342a4937c86d70dac76349af835e268693e81148e5b17b43e1819528ce0dc2076c9a101da1cb499d49439286006c11449a19afa375c1be8cb08e5b239431e86e51c9e4b6c3a88588864b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22ac170820f08020354a22896685eb0db41b882f51c720ce4031948300560b8499a80430eaa26321ddca891b2a0eec6ce44818c4e29846428ca7194202e474b91ad0e090f6600f807d0f160ef40b182ed04ae066c81e892d0c4e112c2f888a307c623c424087bf0ed60df41ec4481883615f4370848106fa29f46b6854f08ce1d648bd48f1a07a23c46b948a39ab22a246ca8d9d231a01e42a78cef109d17c603e878b077a058c1768257033640f45308c7b190a329c1f1845087b329f46b68f0d235a3a5a176c1630f160ef403e83d90be21fdc5ba8da905da05e22f8c07d10e20ef20b1c78b14ca17b403e816304ae228c3d08169027e0bcc96d85f106dd228e0cd903d125a2a2c1f688a314fa35b46b9854f0172474c1708cfa9147066c81e892d114623c405c837d1942153c8e982e118cd23c681e88f09517066c81e892d151629f46b68d73196e31ea545c8a3162a23c61be8ca691470df45304257a07a24b45258c37185e208c0bc92db17de1dac45141638f16049c53285ed00fa007c1ec87a10dca05a409f82f31c9e0dbc4d186130c2a05e40b183dd07da3b6412c825718a2088c015814704060d220b1ca65027e05a42f687a105e60dbc4d1817903be058a1eccc6d077b1e2c00f807d07b217b449a83bd207a24b44788ae502d205e496d876b0d962a2c5c58129032a01cc6fb8e0b066a2b02545cc871b2e367c1dd8a8a95cb40f449a8d851c162c5456048f1a07a24b41ec8c1b18722934618819d1e1a210c5f8882d13b50ef600f807d0f160f6449a83bd11e205e46d782ed8ed62e2c09482ec926b0f8c6d748f191e230ca1dec01f00fa312a1dbc3b7077a0db2374cd2906fa31ca1ecc5ed0afa2b943d0816907b21ba431c92db02f2072c98986e108660dbcac589a28dd30f645728c4b033638a46a985c707d61ba449a43d995ca05a43d085ed14ca04fc179836f07b24b6c2f8c9a30c0617c21eccae502d21e84179836f14ca393c09f86e50bda268c309861518fa0f741f683d904b251e263ec13f03be315474f4a7f833631f46ba8a7f1ade32de6818f0c98df3364a3c496ba6f2556424048718fee31123c5c07d003e33743fb801f00fa33743138c6f0f4232dc2f2903d125a4a5441f87c50f821814365876b19fa066c20d878b12d62d144b48b491d2e13b443888cf16362d2c8e88c510ac225343988d0181b614e267ecadf072a2fba66ecc4b16aa26d609889b499470dfc6194c9f8716349a58fcb731afd29d605c84ba941723f407b918e91431f8423193bf011504e613e8fac80fb01f4450813892c3183c66f885c914305940ec92030c12073c99c85ed0a064d14447c05f290d04e603e801f19ba04e417287f70b8e354c6d7943706ea1dac0bc8d84908b1fdc56042e59a9e0e24659413991421fdc09c88a100fa33740b285ed0c4e15f45ba8ca3157636a45068a0b1a3a06743e5872b041e2c7c3d0883f02f24b6ca3c89210ed61b2c3898df11966172403c8861066a04a470287252ae6520c1b782e50762223c422870501661d64286472b833a1cac9e694048273228466e807d0fee05942be8b751b5206743e5840f1576327c6bf87a1087e29d41b68e0505ca04e478648a180fa33742f6863f003e189c2be8cfd0f421b947278e291b5e2b040ce83e315ae382c53a8d2102f24b6ca3c89210ed61b2c65c87111bee154c03c89611cca4c0407280b308ca228470d4a758c7e393c37287a102ca17b453a843f028e0db41b8872505ee0884043957300863402681d27d13b5340631f8cc111fa255430186110a2133f600f8ae499f30b841074cdd80fa15f466e88d1086a072a674cba51afd339e1ba8d5299bb007c6368ae4993f0df46594c6d8fee2c7e659837d1afd2bce072927495cb3614478c37d1971235e70587f71c0901f664f903d11e2235c496807d207a17943d087c10f8a1dac3658a2d16922d141dd8af693b7153c03c943491af179463687a1255e276c46b8847254a2c7a478cc9f207a179431f801f0afa337457987a102e2234421a923b11e215a48f186e70c061ef4a6a92c12b5a0dcc46986650d3a1d6c167874891e32b944788b4895e7337464f807d80fa2bca478ca2d168a2bdc58d80b90a9e01e409b89ae897712ec0d7407da07a24b481e8627169201f43b58a2d168a2bdc2a78e9700f223c203ed03d169202443138a2d168a2bdc05c85c908ce153c03c886d286a2d2c41485612632503c06c828b1e4e04a403e835099c745a487c8233223d337663688d107160e546384cd1a07a24b2667c8d701665682662c6e70bd22a0264fc01f193e1fdc65bcb51072a32ca651c419081e340264fcb55072a32e2620c37f16a130ce6078d849817302c607c7f71afd302e1bf8c078fee2d425f2cb5506fe3612297d23b0a5e170a5b1c6e906b929ee4d1836e934326843954a7582ca1e843728e4f141d26d64da84550c4e115c4984a0f887e0db41b882f5043e58fa4e9c17f0216586a258c6cb096113e6313857d0172283c27c417b8c5a05ea2acc5590f1d04fe0b4813e9347170c27d95bc91c338c4415488d81ee27fa411cbef06fa30423f5c43f20ad03a641180e882031e6431a938502c204021efc37f16a9072e3d0816911c1007e4d1801f111a072c1ef80290afa2d8c623819b13a649443d494b7107a1fac53a91d1080e) (ReplayFast.packedGroup 6 0x40f497b91e30ac20bbc3d0817124764704035886901f90bbe27582ef06fe12020ffcd411a8e045c67941558c56179481e92f723c6158429787a102e248ec0fc91c101e6219424f82e10cda083c0aa80d50e3607fa297d03d117a18ac8f188c708721f6c3bc877f0fc213ac17083ed041e035420280b709db3fc43ee8fe689d728b453e837914ed12065858b49022e2d2a177cd7319f6045c6bc429bab6a463a0f3c1e70f7d07a60d18ab703d20764b138d19207a334c6ff81171c1d07a65a786b11afa23441c58d4a834758440d181d9261e036c8da81d9156e40f466988811bfe38444fe81e91bdd068eb088b55034649bc29f85910c56584481e91e305de37dc6a983eb025e0a6a177d26f0f063cc49f78eae853701dc6a4838b1a85068eb088e22829f053c3fb801f029e0bbc24081a305ca0a6caa48c0e85372dd43ec835509da112427583ff1b52353c328829a89d713ac27641a385de007c0a784810bbe15d431f81a302ca14bc2c28c0f0f4210fc1b6837102f224845058ccc8b0b1f6439b452f974a13ac0d1cb750bbe078c2768997181e1e840b8843f1eba05ac0d186012a2a03cc9aa91b10a5e0ffc84e8f41081e2a146418b2a8a5f177c3c1923e89db0d542768b5085eb069431f852e85df053c00f87f70902177c2ba863f05ea05942c282ef1afe1e8421a923b175a0dc2177c58505de35fc2d8c88d0116177c3d08165086a0db417e83710aea18fc2e1923b034a223429285b111fa021c9a64585974a13ae0b285f485eb1f640f188a9188230ca0a7c14f05ea13ac2c286f30e6e1d7e40d838919711cde8688c328de716140b2814f05ea339c2fac7830be916160a782f50b0a30cc5aa95490d73354c1c78cb88b0b053c17a8b55070632e2275c14f1c520bd617a81650f3a13ac014858485eb263c341802926a21cec04582f489d7177c3c1814b09d6403a347c4850f8513ae4808f62829f007c711801f0d1e1ac4275814e8d630dfc5a7468f98ee35f2297c7a10a5d17d6480814b201e1c9424287be8be3157cb1e45b1828605249aa4591ac222b020b9c79f19b246dc0b945838f06486c0f391ca89db1f6465144818fb211ee99d8e1e85eb177c942877f05e910c623d859085eb00a49a885df250a1de457d89c512d20de44eb416382e21e84507415b87d6354a03ec0ed1c3d007e0b1880d0bce3e3403e801f05ea15f42fa8abd188e347c703819b01c2045c05c94271c2e474c42785610a9e20b46f9810d234a124c03993de803f0bd40b1807d003e17d40ad85e72b9e3e34240415b80fa204c0ad401f85ea058c03e84310bea007cae78481957a381c68f8561022e385a00fc5f508620bd40b1807d003e2af47038b531a3e045c1bf8e171b0610d491d80db09020f741f58ce105e6485c8f188fb1be5120609880b90c4e06bc25d8841108637cc435882d13ca53240864431834a058c3169203135601f400f8abd16a613b41ee83eb07da10c4670843505e62fcc1ea848089db04c42b18df314263e342d585a70ace18b431383b31c2e1e3ca9e85b109b61cdc23287d312aa2794667850e876701dc098848d0a9221f44d78465016602dc28683b18e32083a17ac07d076613b42c182f50c6a0bb40b183b10bce3e34313856f15fe311c55e8dab1c0e1f2c1748f0d1c2e20f42b091d1113a070426a95408b0701f427683b305da058c1d885e71f1a007c6d68c49157e382c1f1840d05d23c3470c883d0ac2474432381c10c0a55021d9c1630762573c2b0807d09da2bfc2f38f8d003e189c2b78e2b157a36ac7038e17033a1f2c57643b189da058c03e83b305da076c9eb933907620e2c5158b43168e02e49c443b3876215f4185815307d604dc2fa84ed00fa36ac5a983ff081e264c21f9058876317d4276815a86bb11941ae415b80fa36ac5a98a11142a0dfc9e2840f0f9606741f192a5107a222c1d986f30d720ec43af884110d6241c31385cd0b061a3c31a877117ee24743cb887b0fbe5714358815b106113b60b188710bce3e34b1385f107d601f46238abd1c0e066c27682e91be61e2c70b48718be201f440945f1901a01f46a885f105c20fb22f8c5f500fa058cb138c470836066c2f38f8d1c0e2af458a8f0d05d2360c41e8e1705e610cc8e885610e7e48dc2f881c0901b01f45a9839519691e2e39f96368beb01f400f8e2a895b17242a084ac8be3036c29d44f98c5a2b22240c285159110c603e83d993262d4a1dece7510b90eee319936886bb135428442f5881e106c60b42ed8336067460b4163803e394c03ec01f00fa1e2c1de816305da40f417a819b08360eec1f5835d24a21dac41e817923a2253406d83eb0336494441e88c323a22dcc6028d73267a13b46bc91a51ad90eee17a857d0776349c3d0816903964c4c12b843108990eee20d903d0f3246340b08d4114ee24b442588b7109a066c31a856f1a7a17242a785f5101a13e46a3848b0bf213542b0865485eb0bd46044257a626095a17ac3eb026e40f461b8a4b017212ec4968c2e85db0ef403e878b02c621c43fb841b15e20bb45b18d4e85db2c7c6a742578bda20fc0b487a106da0dbc219894282c71e2c03e801f0afa058c176903d125a095c1ec816902f24b6c3b586cb09020eec1f18b8b02521c9481e892d062e05e42f68a651c9e1b943d092db02d220fc17a844d0eaa)) (q (ReplayFast.packedGroup 6 0x381c7158027188e037c31585db29d24b0c3238e170a7e0ba4270c02714922a84558819b091a039c23584d726c512ce0138d1f029a009c70380df004e045c240c62b0bb6191c2b08e1688132c5c60b42e785c24dca108ce7101c61524246884b109e20dc4648cbb0bde14820f4c2cb276d059e3918a0481bf009c7128027003e239401380df139505360138abc81bf009c0f4814d2ace52d406f414d829a009c6d5816703d20b9c0a58027029a059c204956715fe311c6c18abd02c22c544e48e071252197410842e7804e05340ef956715fe0ffc014956705ce54143e3909482cf009c0a68aff03be07a42f0857524420ffc24087a91c8a00a4a5b832d188e1fa455e95d302cd0b9e6a882e71b051206013937088ff47441dd859b11290536013814d09a6001a1fbc73104b213821cfc63b0f564d1a192c4d31c55050e26f865d08ea15940a195ba829b009c0a68b12860f009c62342e589160b92169c4d705a50b9638e8526829b0b940f48027060e052c0a68623188e001c9d48d1f086e360c8c6884f23a220b44748abd1392240ca208df3017219747034307804e007c56342e5804e0b943ec800685cb009c71582e5034a07a4013801f0fa210f4994895b10ce57b42d6873b01b6022c70b88e5157a195c0a5878524ea330c70342e583d2009c00f8e1d1412281c71385e1029610f455c93a912b6195c68d871d0e761e147098cc32b1e380a0f4c1e9004e394a10dc6690cf222820f4c325060e0b94269821b03d10c9601382e5296a0cb2183c98f05cb009c1ec42d9804e2bfa0f4c14d004e311c5a98abd139211b20a6c0271c4905160a6814526a905d623084631275037e3d484430bc2037a0adc39f0e85053e3ce82ef0f061de41724027803e053c01381e902ea49bc0ad81f98eb24b6a0add26f0ac214fc31591e303a240f40ad882303f2066c16c83eb1a82349c6a3865b1a790b660cd82d908a2092a16ccd7306ea35020fcc1d114fa0dd453b415b8fb61dfc3bc926f0ac2022c0e882d907d62e840ad89c503f10b662f282d924de18ac8f181d1207a0c1c53f83750dd10b6693785610a7e18ac8f181d1207a179457c82d914960c1c61c8c31187e081c60043078052237a172c79d00524eba16cd26f0ac214fc31591e303a240f40ff8c39149a30c461f8bf1017201e44ed89af105204a445b8b79125d05d60f4903d1bfe2adc05c82e5125a310c0cd82d91bda0c1c2a78174860f251c09f8a0285b3066c81e8dff1e1a210c41682d919610b966218ab7207a37fc6be8cb1231a213c496882d05b3276c6f641ff8052326a0fccafb2aed07a612381e88333226c03ed1b7033219f2013c14f003e009c03e81ff03f21fdc3af41f983be25dc26994b50e760ffc5d080ff03f2404c53b8e6119e507fe03e82e483f3134c192416781c2404a03ec07d02ce55240cd8ab701da02e42a891d3267652d468c4167aa92310a03ed5491c3d009e0a7801f004e059c674862303f20fac4a389c7138a29dc693918d23a223a44818d3d10361e744bb807d0a5507e6674816703be0c1c3ce802912ee1ad4a82873d0e76101c07f81ff13f62534809884b076a20dc80883110921059e0ef8c450fee312c5258c1112ee1ad416c8bef0e7a1cec5ff8c3d01fe200203ec2ef02cd009e0a781df003e009c1fb8ab703f2310c70f87f700f907e662184b31c3d009e605802708fe01f43418be480fb066c55b8e231406387c03e86fb017215440bad1d31a31009e605847f090213ac31180271b0a2b044078b150252557470540278f06177c2ba8a650f3a1b54177925703f20074013817513721cec9a88b3f0c0e101c65f81291262203c4a944eb8d0638a2240cab7090212ce0768b151af912066bd837f169911fe6218c4b0f06177c532879d0daa0bbc92b899f03f10fde2f6878302962404807818f24ca1a3a183c81b06ea30ca177c5df0efe55d2169c54125f907463c181d083ff349c1be8c7083f333544d895048293052423f41e7880e564a0e8d2590be9058e169874882ab1d643df414f829e007c0b1815503a212cc0ec92d919a61124ac4808b2bde19220e8c16503b246fc30481cf059607420b1c01f029e0554275862b03f2058c0f3903d25ee552429f856105de0c1c0ff838b09010c1e35c8b5485df2b045448a2d14e22ab453b8ab30f961c8c2d241e78c56179481e92f723c6158459283f703ce0bba0b1c75d0c5615d42f2863f207a478c0d1830702c640f40fc83f70a5e2c045968b231692067478688bd107a2c6c445929e8a5f058c2f281a30c56478c81e852f07c62e846ce8d951b461e0c31480b900ee175c757846510d914be0b1862b25ee14fc2f281a323c640f4297819d117a0ffc64f837902be34f46a080770bae58820f3c78303ce486a297cd591b3a368c05c837910161e0c69743f78c56478c81e89351b5e2d546c28e0b1bee06740af80770bae22f41ff962082c7179431591e303f21d7431f8ac116322a245168aa3081e2c943d0843f02c629841fb83ff113d0fde2ba8cc883f318ac8f1903d0eba17943ce868303f200a494288c70ef24eba183c7a102e210fc0b181f911fa145c1b9877907ee0c1c00992e682c71e840b8843f2a2a1e0c0b1814d1e6113ae00f81e9969e0e5465841a38ac203dc9dd94ce82ab07a4315920303d218ac0d188bd02aa) (q (ReplayFast.packedGroup 6 0x1034aa9452d803e0e5c57b450f89a653e400f43b38326009c4da819b0376047c6908b55284e03842f3884f1f1a20b470580b924e2474c0868e1b0a7e153c0398df709264f7c8d2420789be4d620c9c027003e081c0c983b3296a0e0460843b395b2007ca5a859b0b49064e0c98bff0b3630442698beb183206741d985e71f1a163c5338c368767007c1cc8ade8327168c1d985e70a5a05940ec92030c1218b40e780db03260f8c5d18d9d0b1a53a499c88271b462c346ca4193803e172c1c087b303263564094819d10c10ece2d1801f07660f8c5d18b0129d2368c072837f1ab2122430385908767168c00f862729d2166c2ed81710f52110ca3d84891db6545438e87350c0e1f2430b861b0f9a478c0eb8b771ec219141d9839901162c2c5a58599168a102c4aa85490e56143c8ac85ef852a083a1d9cb2d1b46365409883b31611176e00f85a587322c8a2d1d32912b6134c2d6871d0b3633eca748f8d1af2563c6b9459b8702007a2cccb0b1696563c5a4458da9d23e346d1858d1b3916468f18add1b29163ea748f8d187a30dc2c6c0e524e1098e4aa8508840f312c22c801f004e189c2e5826316aa179c0ec95cf1f1a4ce42b08e0b1bee386c05c8a7508ce04a4103886c8b0b04a4103c07310b9009e08f8ab7023e009c56285e7040e066c7c68e231bfe53a405c8e0f05d2038c2a28cca8ae713546804207823e009c56293871bfe310c71181d915b2573ca7493391a3214fc1038e0e8ae32e749014207840e37b2235c38d003d0c1e23580e7060e213a2aad333125d150e30f89e2845b176c315940101a208b44bc453180ee01e4574452f8a8a316a295c19b1349149e31096028a3f1ff476444eb8faa538a16ec7a1115505f60be82dc89cf1a04a47403984e200e201ac0350aa9030e04b80c288c31514995421b88c2086a270c7d10a85083619d820c874b00cc1d244b38fa619fa240c62713c905262f0814888ff157c4ec44098ff2007a013c7af004d0fb639a872f0e76022c33e43ebaa2248f203fc23900fd0f663cf892487771ff4af941f78d0e07da192c2af23210b6603990ce823f46d400f87f5023e0b640ec8c4b03362b042ed926f1f1a0c9429f85611c16115470d80b901c64f6a192c11f05b207646258ac10bb649bc7c685611c160ba470d42d9803e1fd408f8b5504c70e6400f42158cba0d142c54201a36e098ca7241a98a320ad4394407d80fa1eac100416b8352137c8e4411f8c56176c7c694e92586022c08f834702d607642c7814b0f0a1df4497914b25ce1194959801500262bec16c8309064a08541ee8348842b085461e8c371832584c31480b9033a230442381b4864b007c176c38114f90b66443958482d7007c2ed8f8d29d24b0c108811f048e05ac937853f0a420e0467d8d731af2081c6b6416b82d6091a108c01f073228b208fd26f0a7e4b0ca7485db1f1a007c014821103b2047c16c93a917424e4c1c0824a85b3007c16c82ed29c227ec10a894d07d6213c69e8d471a820c1e46482d2842b007c1258793162a46340b08dfb042a3792176cc3d185e30dc1038bfe849730441258d7285b3292c53e8aad15662a8ca7089fb0f26058424685d50b460b4a08fd2c329d2176c7c6862b0c7215d42698e4529661cd424f800f00324a1c08f84e68423007c123852129b5066600a836a82d718ac96185db1f1a49bca74808b028a19ac011801503e2145ca7592870eae0b84755820e81bb35648c68c18803f007c01380dd1c41037e3d1950481bb037401380df24de15848da819903b2159c57f8211188d0536222815a828b111439e9409028a254206ec14d02d6037c8da926f01ba009c2b385611c0e360c0cc81d9060e058471585991c2d066601380dd07b105ae0cc802701be4ea4937853f0bb605ac68f8ae7188e066c8e980b91f1a381a0ccc0df004e4ea40cc8ae714de037c937853f0c56009c9c38aab23864b0c270419981be05ae315832b01e714c412340ef80ee152408a40dd803e009c71084b301be0c9406e80f3004e05ac21f82d9011652d450980ef10263382079c0df004e0c9406e816b087e52d40138e07004e2af406f85db0c56478c8da8629017238ac2408dab16a637cc0ce87cb081e1c142eb8077107a21b41dd84651cc6390c2c6940110e503be91d80f301de069421f81710c5615d431c82f32b4a1df43c2819882d710fc16c808b02e218ac0ec95870e1205ac91093e50ad2218c9aa42d981ee1cfc2b0940281bb0c9401394b501ba0c1c16c83eb07da4fc467042d981be176c31586470ac2084601384ea81bb037c2ed862b0c8e15848f18325296a46d40ed802705da0b6420480dd08fe3d0c2938de31bf2147c1084527804e0ba47868de9108620b44ed8caa88ff037c2ed862b0c8e15848f18325296a009c5558abf156218a43e5847f107a06cc28fc12922964aca06ecc35133626745248c49185a30ec3148f0d0c6a1f2c26b883d1086147c44e88c311761c8438f85710ae60b4c06e96128813102454344eb957a381c1748e16864b007c0138e21064a12ce19580de864b009c68f84b3004e13ac1928afe89d713ac25980df004e14842938e088a4305c4290452782e2037c31585db004e191c8f1853f0ac2149c29080271c32081c6fa452782e22afc290c7a90886122472c861b1da2075a275c4b3004e) (ReplayFast.packedGroup 6 0x24a4083902f0466406a494cfc304663fb2329c86322e102960f090131e82428c84f8653014924968b490f9047e3dda48ed06720f608cc851491583ca0d8483382190f5e1aba153c0011cfe0a9c76949018d0e1ebc185894918a11abe8518f4120f61abc42e48f99e5e0a9c7b442b18562407c152902085630ac4155911291ef3d547bd88f184e23da246fc8d721ce0c4482848d7861e0c9c82a48c7a052446c15391309183436486582a7203522ae11b881a91471f6c8b548a1a26e0ab48ad489f913e43ec1208f54913f08ec11e8f789137317c63487f718c922564cc8815071e2ce2445d173226e0abc817460d8c1a184c9d994752906018c046816909865352443c1e50abe085a3c4d13121ea09c48ae408f808e520c031808f107d0f2632283c90f12448a43dc87b042d220610b82b3856621ee1b082e4901f13bc8b5880f1fdd21ce2788fee90e345947f4827722650f2632283c9047245c427a8fec90d3444c8918fd1122a44721f8c79d26a21efc90a86c907e117fe2ff883284b323e4112822704b25614331943e8d1702a440b41e58d160792433d0311f3209f480d4865a1ea457434bc27d1fcd110622082c50d2e08aa3e3c7c72245218e87d8271226d1a2e345823304723d5203fd17722e243f489c8f7b22461a1c03f4861a03609c4810485d8d0e08fc97483a4908b3da48f38f2e8bff17fc516807b2ada2a7a2ffc07900ea55b42ff48439ed23df41578f2e9063344468e87f71a4120a61548f5e8d1743ec7bc823122410e8e2ba83a28c8b458c7ba823922390b96172907a856719141599125054a44ea322d13122be0aa488d43fb904607bc01b863d07f652cc3d4816d0d1616ac4d143fb87f6089c3d38644904700dc31e947b0fde16b4a4d455fa38e157c9ba481ba24208f48654817a9263964b1c42b385660ab4889470b8dda1c2c47b868d21f5204e9d487010fd9203e278916485430a844c6480da2d643e413e8fea90173f44083901e89df532c27984ef1fd1167694186bf290640c47bd80590a3204242ce4801a23e3d7c084901e842f085c8929113055e407a15ad16d226a0abc154902d2506447a10bc2b5042e0aa481942b5a2760ad481047e9a1ee09c489947dba26a09c487c47d3a2da0ad481647c7a19609c488947ab97ce2f723cbca97157a1fd4560478baada37c20c6cb8317121fdc5bf4185831a06142e1478989ea3f423b8d3d702763e323afcbbf17ba1fe45ed475d83c216423a2c5e9107d1d0e54b884515751cde31f962e8e57286c5064729a5de075a349c693152d0b5e07f932905ad1bfe7378e80879f0f3c3b3830882c71bfc36181628e43011c76146fb82da0dba2acc8d71b89086637d8c9481931acc10c40c58ab216ac7784003818a000c0644441888251ea168c0a905a115c60ec85708c772efc294cbdb0fee2f7a1e4cf211ef613d47ba42d58c760b5429483c92b651c7e3e285ab0d911c1604680910bda57a20d4c5e50f8903ee37681a880cf019c07d46fb88de32d2349cabd0ff22aea237c7f9196502fe349804108de54dc05f46f38d1a516c38746e9894e1d12168c2d129d91b5616186ff0da9016e34980410462016c25295a729091b5614293b88aaf017c160845f0aae02343ac931e8d731afc15e94828d63485c285468f85320352341c233017e4feca2c467f8d420a4c78a40c1812e041c25184f10d0a030233cca33147e1c8c522466994622b0c03b8b688cb7359468682131921195e6c08ddd085a3592328c4450e7a2542324c57f144d191639d895e882b19147c98bb1082a2e62322cbab178210845cd45a58b4a102e322840b08322ec2322cb7d081e2e222b8c1650ae11886541807b14a1187e536807b149d1806300949101c2039c5484601948e30840728bfc8bff28a403c8b408beb17d451f80e7146517d607080e31701176e52280bb179d16965bf8bab084a2f022d1c4270836363a2cdc01f0c5237121aec56f09020d742ff45998bce05949554591800a429209cd0a50272419a2c7c6672c8516360bc8a788a5b0ba46e4450f9a66119c69840bd803e02dc05e8a8e88d743fc7f8826f2275102654b8a751b750f8e1748dce87730ba46e643b387720efc1b64397872e294c03d8a8c872f01dc03a8c8884ab095422f42ed8f562572172d0a70552421a00fc409003d009e89b915b054a448200fc01f004e0e5c6594119834a046210cc2192a461c9a125c7b71fd9084606a862f2849081e0088206834f52ac40b935a8327189c3148dfe823f4bec263885c804f007c3fa802681bb15a4264402781ba009c00f8ac1296a0bb2013c0dd042229c408f858f003e064c560819b0bce009ca748f8d13f62acc55681c109ae1e24183884f0f922a8c46491e30c060bb4a5982e51ccd047e0c9811f004e007c2e5862701ba179c5608a4b29d23e340b281d91566480cae78aad2672182429f84d71546069c0e780db25fa12b446280730db254c442e4211803e03740c98ac108d629dc21b82ec8327084406ec027032626d41d9850f275206eca7494b504960f8c58080dd1b46179c42780e31f1a20b49388d9c849753a40dd801f07022c8c9c3824a8a1f007c1cb8cb88767064c01383b30a1e26d4a7489fb0336163c0e0884f105a212c41b852d0bce3e342c883e30b1a2e8a2c8c19b003e3c341cb8ca68b1f)))) (q (q (ReplayFast.packedGroup 6 0x86e2ef85e9112503463039226815f181c998407f82662c3a013c07f004e02bc0688281041e0b8c15f82c10586254459f81df0d263eec3af40d181a2075e5b78199803e3252068c21b015e009c03f81d701a21d44161873b03ca24bc67140d1804e02bc06881d70ebe007c349807f0a1a27340f8875b0d320dac15f832d0332155c25f87c72a9e22aa0ccc199054e23c472c865b04260ac42a9890f1ab9075e4e681f12bc6206a068c0af004e01fc10d80d10d261d7c00f8dc50172075c4078fd1090a24a2068c9cd03e21e74af183bb19c60b0c39d893105ad02be013807f0c76007c0578281041e2a5c17180b7057e0b0c7f8925f1fcd02be419821b10660b9403f8027106618ec00f8a9706ae0ebc06882e110621434003872b03e21d6c37086e70f160f242ab944f263e02441e986ff0c5e07443828173015d0f2647885531bb50ebe304936086af18ec2ac80b91fa213bc49442e58ea2206a10dc7591035075e47891a303ae08c487e84f31f85075e7bd84f31e41034610782e3057e0b0409c81e3014f077c017c16503ad009e03f82a103da086c17080271066319c10c802f0ea61cec4e68b6f003e294c6488c8d15e6152c64590a10a1a078c6278cc6805f009c10d82e118ce21ec4a1402784360b8403f82a1005e009c023805f011a029c28893a10d261d7c00f82b30ea21d4c39d80ff01a2258c15891210f6e37642a58e16814f00bc03f82a1004e011ca46805f011a17ac10d82e103da20c439580070c761b9c3a2801f0f8a4b6c54b85c10b7a0a943a984c90d4e331c1ec87bf01fa528419e80d1014e2b848dc83610562444c88b911b06ae0ebc6aa42b18426550c32d4027805e086c170807f054207b417283c90ea21d4c39787350e76273426782b1198e4b540138692899f2e1c00f8d0d14d63424153854b04be08e48b443c985ca00bc10d807f05420acc17081ed137e0cb4af183f085cb00bc10d82e100fe20c431d801f152e0a943a88753004f009c15342b18a1a0f22153cfd11ebe042c88f42a5856620c2013c2a706c20a9411c8026854f428c11c8f40805f086c170807f054200bc2678511042e0a9c15887510ea61f9cafb863d05ca1a4a31ec63d008e4e8438245118c7a011c0f689bf065a578c3ce93a10f8a169c38244cf80fe086c17088310c76085c00f87510ea62a5cafb82e581a208dc405402f85c209ac15081ed005e26fc418832d170e578c00f8d0d14d60fc43a9873b0fa634242a5916904722002017c2170ea21d4cafb82e522463f4488988011ebe447c340802f01321bbc279881e85cb08e447c421b80fe083c17181e9043620cc39e84451285086e171807f0542083c0f489b3054621a417282cf01ee1abc15081ed041e07a410d89b3054621a4438876524ba314c0a686070c2e16b42de869b0a22133c2b5875a8ecb001c31d801f152e02dc7f78f210ee601e446386e70f150b9610782a105ca1abea228237118d0b96171820f03d2194415182a1136621c431d801f152e02dc7f78f211f321dcc08488c70eb23faa0f4c1df2c9506660ef8946819f0b8c15f894280ff01fc14280a3019e010c9e186d505c60afc2ec894280ff01fc148804d28d64dcc4e7808281a3447c11b91688107083c17188350ca2077c2c8407f80fe1d4404181990f3a0344a32876481a3034403f80830ea21d4c397873b0e6a06643ce81e928ca078a0f4c1e518ce1e743d789cd05c609ac17295ef0d5e1ef42f681e920cd1abe62889150d690b963d786af118107a60f186ae8333206c10c408380fe1d4404140d180fe1d4439e8083903620ca03fc19900fe03443ac81e9167e206c633821701060b920f4c831110e20ca068c19900fe1ff43ad86db0dc21b9c0f489772bc64d4401180150c0e185c0688509090e07440f182e50cf619dc4de41e98eb61b9c418863b10661e2c10b801f238e2a5c03c8828833301fc440832c80ff0b84a2482a3041e01fc3ac81990ffa1b9ca26820f11461da431d88330f16007c54b80790aa6152447b89ed1b96010c095851e80ff03543ad856509fa1fa4b2e807e83330b8410780d50eb21ff4451800703d222ac371896726e60b2c0cc49678ca21e3e0ef8fa883d307a43c785bd27a125763618ef512ba08a24afc2c9058a2cfa4aec01909a6466a4a9cf691ef609dc79044ef8bb21d6424284ef2bb52526021943291e323c47bb4947a0f63d0411890668553447c89a82a922d91cde39b92808607438418145d98bb257741178f54928720cc59f8218926b136ca2f42a59ed20a947b948ab8d2622ac2a985491c2922ae49a8db30a9636da414cf6910523df21f8c1ed07e1206e40d88ab045e43ea49acdf30ff237c2478d0f90462447a422d0ff04e244ea348c4f50d22295c03b8c988fa73ddc79081071e5d1f1e3e9911e8c3f2b8c30f8a1e83fb2414484920d23ea194c3e390d9226e08fc0fe47c78f8e0e9487f91e720351f1e8b991e7205d194e4228f7c80ff194c3e388f100fe129c7bd48f18ee623c47aa47e98fd24592463d171226e09dc7f648739276458c2548f7489df13bc8b284ef10e50ac615888c68793191426683c91bca24ec49a91689277128c2528f78926b097c11c911e925b22143a8889e85af156416b892d155924c649891a3125208cc27990fc926345c42798fec925f1a4c4c5892d9016) (ReplayFast.packedGroup 6 0xadc7b9831d03c617b444f8a688077009c00182bd03de4a0c35c875927b251fc0ba800f0032006c2fe851f031a3ddc7be8f2f0fa6146433c801f152100ce0018027057a0b8a001c0032272009c01982a1007645c402c82e100de221416d94990ea63dec8b584bf09521a4c1d287a104361f12037c05905c2000c0138033054244e401d91711e0e3c243ad806f1ef6080ca4982e525b6020a037c0630e42011c069808c80b3000c0138033054244e401d91711366016444287531ef645ac254809a80b30b8c001913922ee1bc4107802700660a8401d91711fde026415182c5058e07a40ad913f206206ec7bd891900b20414074891680773fbc94187510eb240c48bb916b020e00ec13582e10b3900ee3ac820f1366203c28680bd1479000e001802700660a8404782c90d8608a4037949905b622143a88753097e13bc349860d0f5e1e7496d87c504361cec4d481e30d820292001c0eb004e00cc150808f110a3da4377888505b63cbc71f8e411e4209ac16486c3045201b403794990ea21d4c7bc87d31eee1a0427784f305561c347b9890b06ce47ec2e1959900061edc01d801f152a086c7ba40eb804e00cc150808f0592221410789b30b6e231c0758871094e026e3a9880f0a1a13346f2408f811e01cc192809b004e00cc15081ef05c21d6c10191f1292619c415a82ad05ca1d1496d81e30bfe263c4bb80ff254255247d6855b0d82086c348909e856b11c419642ada2e6144445042038eb60a840138175055a0b9415a93510f3a25dc30b861b040602c41fd87c52742086c057856a856b0ad4156447190624d442f9858885cb090410c42ad9fda40bc445810509dd023e192809b004e00cc15082e10eb60ab40318721008e0234047948328ea17ac0b484b50d8a3d8430f42ad864a0b84135809b004e00cc7bc8f2108e2524c15692db05c90ab6156832c88e33df4329884310ea13bc4868b870172139a1d2c4cd097e203c2868a9a864b026c1078033004e0a84463815b01d60b8c0f482c70ca20ad6120883282b707bc0318e871e2a198c35294830f7e1104003409b804e1afc941817501360b8415a948302b50ad6013928302ea00cc0f78759031b12fc395415b804e4a0c0ba809b0066210c17087590fa613ba04dc03305421a6c013928303de083c2db89b3288a0b140ad80eb0eb2203c28684bf15522abc3fb8a8e8107078c8524033831a020c89c829121fa09ac01382e101361d4436188850ea60b6c8b882291ef645ac8188057074a00cc11f84a902123bf204dc2e1052243f41358f071e12009c8bb809b22e21d6c356809f1ef64ecc4a480d3a90651d40b484c309f5027e11f885d0f5e086204dc7590b3a45aa041c3c9004e034c0c682b5004e026c2ab809f0105026e8b880d509d2083c3ad9177013615943f482e322721bc415182c512921e242388f7a856b009c0f792830eb21d440ba90310dfe45ac7bd81090e5507ee1928f76831b009c0c682c90d8647c40c68753004e0b2444286c3056a089c11482e300de2784135829109d224d40fd860d1352077c851901320ce42840848601047e007c518460d8c76001c00f92db2bfa157e1cb8b3a83f722143618f691eaa3cbc377868d0e1a2414484920d23ea397c7b99279113e3db418781fa855b3da41568f7c864b3cbc7b48f790ca63df472e8324831b0ad43ad8027031a0b1c04f855f102e155c242c89f10650ab61568484831b0ad43ad80270d5e0a44170818d276651d4021860d25b6187ea598006831b09ac0ba875b004e07bc382818d03fa278427484fd0aca1624379917321fe459c11f86e88b13187c2c4832c83fb009c41181ef044a08a4a598e5906be19b401481df113e0d2c8519067120208620c6c26b0e0a1aac4f084e909fa15940c686f322e644ec8b386810dde07f438646f38dda1d94157902f0de6406a3b2d0d9226e1bce11f86f2831b13bc44d818d00f2007c68346ab84d61c1411486ab0e4e1d948b990ff10ba08fc3d78a688ecb09ac3b2902f203608fc7a3476584d60abc86c91370f6e2172393c89f11351c167b48f790ca63df442186ef10ea1ab447187270fb220c2357c2b50eb6009c10780d501360b8c274856505460b144a4808310c621143f4878911ee1bb4238c4710f29020ea3580828793003cb2f42b5804e1afc357820f056a0b84a4142b58d5e083c38282b50ea2009c94181ef02ea0f2410c42b5939e009c9418751056a08ec80d42b5804e4a0c0ba81ef0eb20b843958109056a20c4af1832c8e571a4ca2687428e0b1d444e78f550d1a3da437786af041e009c941865310ea243438684e913c20b849ec46af939e009c3a886ff0d5e23da37fd2830ea205d435f81ef1292520c37386e3058a056c00346af939e009c94188610eb21f6c08488450a3209ac3ac92830d5e007c06a9547147d1abe135928301aa4ed4548428981460a249e146a78172568a32dc7250b82519231ec4a72c8a1e522abc291278514461b090a2890b12147b940eb9e4209dc7b44097820a025c0f181df02ee06ec4f380eb10422042277ca6b003e28ca267cfad020a404a25fc4bf1fd6041481644bf821604247cc448586c23d02030c0611e6d0f4e023945c8793513441943af8f721eec95b870486af2a5c03c8dba85cb078c7a042d79e2a5114158c6a50f7d0a9e7e882351e41)) (q (ReplayFast.packedGroup 6 0x39408988271056230c459962d251e1c74365875a85b739644d482db12c50d7600f839915a9080e1a08b3b0406377a175c15f05d50d0600f87aa864b375c6dd8dcf095a371218ec20316750bae2e68131107206ba0bfc5cd026205fa172c5cd17c204c441c42e3816e2682168cc23003e2d7a164ca47003e28ba15bcc1d003e2d7215aca8d003e28ea159c3771ad10ab6b278fb6855734d41bc8d608553038c606429fa9822c820fec17711ce0e0c6b341b387ba15bc313813103fa06cc14f883d1082227443584d5274a1202152ce4701b20a2c53d4293884e10945fe428597d23c4463f425984b239a46b5426f9bc2168c614425992da096210acdbb042a3712130c19d07ba04a419b81b3068220f468891d125c20bac6b442599dda30320fec1fd2485089600f951684470cdc1b640e983b203a2065c4df019613e2101c39b192907f6420884710d60d720fac62509fd05d627d95ac82b7239c20f40e98bce4d12067c01f15a902ae6fa854f1c11023e54a8db90a9e370a034cbb7147215145da405780ae01d403c8b4280af2a8403d8a2a8067558457a402794aa24dc52c4003800600cc013806925060b1c02b8885290651d43638757019e023c72c8006811f0b1c07f9639015614d202bc033004e4a0c02b808f113e0862047c033004e56b400182c729261d5c3a68057250612149a88e590c2e514c07f40578066009c163800305260b8a013c0330006023c0138063110a19fca41947527b21b1c1718757050e033c10c80570659033e96d809101d2022202bc1fd047a222a013c08f00061d5c01380cf0d25009e02b8026819f00cc00180cf011e1d543ab87af02ea009c0ad828d053a0a6444f8c67108607d42d4822903f7198c10141758eaa1d5c5308a7105c609ac143829303f6222c11f81fc82b740bc7bc810922d1023e01982c903de056c0ba80630882000c3ab8007011e086c04880890bd2012490a84c882b700cc1648175058a07bc001815b0532088c003844128361c542d442238006056c14e8757011e00cc16282c9128624944af82230a0a1334439878a8447000c347815b80660b2415e82c5011e000c3ab82e1004e083c349895f14ba088c4d984cd152e1e2c43991cf02b6097a111c02700de39dc069806d08d608fc25487dd20362a9428c89371569086e03192db0bda20fc1154217810622d2101c66d0e3507f687f901b055e43620fac4e90a0a18f48b3902b055e44ca069c0d31e4107a600f8528831b16ac2de92f8830b15142a88dca82c7195c612415b894e4582075c091291a03a62f480490991034e7b4826f1ea900ce01980cf8e9a000a052c091259217a401dc065099100ce05280030076032435080328193499c0ba86f903e247a4a0d958504c100ce001803b050e00cc06740a580061d5c01d9267014a19fc14e80270e8502960198832813f020c003408f8eaa000a01dc08f0076000c04f87550eae1ff41f8409f8076000c33f829303ea1d544d98757099a1e2c419864512763d5c253916881373e847f4857f1fe5025e29a8e6d09324e52047c03b011e000c3ab82930d421ff40f682e30596506c003408f800600ec14e87570cfe009c34940838d3a1a52037d0fb1fda09bc89b406da1ea44c41378fe680b328947d6403b8076007c0198b6e80af0a64171403b80061d5c3aa805700760aa46718c5e807700ec02b800305c61c5c38c80591922294c02ec5511915016600187570ffa1d54152891d05660d844dd836a80af00ec1658033128500ee10b803b0066319a01dc21700061d543ab8057203e40cc80d902d205e1acc34382330076007c5308b6b0fee1fe42a586591e261b4201dcc910076294a02bc0030eae1d5410b803300ae298402c912522e643fc02e868708de47ca02cc21700b2447c87c913522d20174378868723e61fd406440598a32016465493b7126e32942a78c9c80b314643fb87f90aa6196448988ff17ea1b5c728912080af085c6488a530076447c87c913522d2017434391f30fe645b437880c8807715442a58c8b276a3232019c0030eaa206a016c4cf1e81009e25f87d2800700b4013800323fe0af401d86d5125a1b0c442895d02c60b6c3a98fef04523dec28a903128be015c03680330c32025c0e7403b805a45dc013800323fe43f47838f09057a0b8c1358285007645c43ad86ad013e3dec02c806329060f1436386c5006639640b8809b13460044261826901220614454403383be4292016c027000647fc15e802d125a2574419402d8066000c142802723fe0af401d802d00e601bc345848480df01cc0378003050a00ec135802723fe0af40ba80830bfa00640fe408380e6000c142803b004e47fc242406f80060a1401d802723fe0af412c8484805b000c01982850076009c15e8059005a0b448f8868b0cda56cc454808f03c500b60198003050a00ec135802723fe0af401694831e423d547be806f10be2434385402d8066000c142803b00b209ac01391ff057a19b43638223010600b40468089013600dc733402d802200b4024804504d248ec0ef9067214e3eb484f86ed09ea1b4c063409b8112023e96d8006810705d40198003050a00ec135802723fe0af40fe848480df000c01982850076009c8ff889f28b10166013800323fe0af4a499475044a09647208f7d1c7e3cbc036949b0e4e) (q (ReplayFast.packedGroup 6 0x11bc5d34255977a28e45cd8bb3176e0bbc23841f9a3c6181c004856929d2070419281f9197a06ec07f8009175e2f4c52189fb170e067c2a2842315de229481a41f9801215a4a7481c1064a044c1fc93a901aa06ec07f8bd31486083c4fd854501763e6a0e0c1c1001231340e08b61267207e4116c00929d22b642b88cdf01d107e60fc8bdc838308b40e080090bca25f44bd92b08383002411685e50382076412a80090bca53a404592b112960dfc4ba42558bca16ec004425385b60022116cb6117ba07640fcc35d177d07064b8896f2561055e46a85fb18c101d603a866900f22b32049c01f1a6a0ba4601400982ae007c0048de080fb15a4ae7400980fa055c00481c107fe044c1ee8081012608b4129841303f249ba129c25704a508b62be82570825024e1ee81130102007c0ed824719a6024c168812f8a5a2ada049c3dd02260204668809280fb00241ff807d2b9e15c490196270ad21584315896080fb002403e815702260f7425f80810126044c040801f07ba0954937822d0a8614fc2b082eb152e007c59d80b90c6a007c2eb80771c5e04bc3cc815f055647b40d7412f80ee02e400f8d23025e26ba175c01f165e34c41bc8d5c84ab007c6b18d3706f22cd2049c07f078501f60e08157080a0ffc2f281130f4210d49548f6b02e25454049808104aa0bac315807c85d7007c69b8b35071e323a12ac43502e21e84a8a85e51ed64aa491d801f0c7215f403f815313d6095425d85c30ac2068c1cf8b770c8e268c303837305fe3a0c1fb875b0dc219f212ac0911c663a341cb8467165d024e21a81710f4248ec0d285e50c72478c2b486e70c06181c31587bd01264b04a6a825507b60bfc46995630cca0b843a4875a8013055c00482eb07c6044c1ee80810827104c0cd801f152e11446b44413803e30a21f1c1c107c6104a129c01f05a22adc6ff82531ac5102664a83831ad10bae004811302ae166c00f81c1117a12fc1758a23166202e45978b311446153c59a85c908ce0244575807910da2ccc2b08f2726ca3e1a175c8bd003e375c08983dd003e0e5c098808105d629d4529838314f10bae00f82b51aba02e417543c3803e1022040c01f1b8900260e085e50f421f0419c8345001205a4959873906de018c4b283c2801307040048080866b007c46d8c288103076c97287a10bca0202004c1c10f4217943e083390f4205c41b6843f0bca1f1431c8a7b0c0600220fac5c903e90446071929d104e0442152c5c900f207d2088c0bb0221055e5ef8a4302ae0c940e085e502262efc56a849916c2106c2628bd30ac233449378647178e2f64a7d86050a9e0cd41ff8baf054a2e9c225879902c245ec4e885bd13d50a960bc8169054a0d14b034335898a2f4c6688bc70a9e17942b086470c06044c93794fb0836133c5cb81eb26260cd40e544cf87f2035410780bb1fea3fec1da84c726f24d2c1a744c58a8a038c1d2882719a22f1c25ad3a716dd1266ae7856908250f8eae780e907c6140a19ac5e50c721e840b4849885df153c2a28bc282af290c0bb83250382179408982ef07fe100445e815717722f042b785cd0c6a33445d9854f00ee119c1528b9b082a1e640af8b05176e334c2b082f503b6068c22442f59f064bec8bd42a58f421f143e086cb0ed60cd20abc17705ea12d41528baf17b2076c5b0819f0c4a334c0ab8bd285eb0e545b842a597b205dc2f2863919a22f1c2a7807705ea2f4c2b0837f174e1e840b8809105490bd65e38077095a039426742ef85ea2efa03ec2ef0a2e1de403e42f5898a2f7a03ec4350aea17940d2863902e201f41e082e105e913160bb8325038213140ed8b612672334c5e3889117a513160e084c507162e5a267c2e1170d131646884c386fe2e9a25fccd1038101d60bb80750cd112ee3d085c311fa01ac1b989b9093e198c46944b58f962eba24cc43314f5104e2b88599111e03a21f1c345098a1efa03fc57d003e04c403f41c183821e5a192c113179907060e083411bbd07061a081c11bc1080e0c3914a835f02e441e88b9035e52fcb0941c18682080c08983dd038249bc8da81d9177e3714614856107c5094e0cd845083831e4431a83410406044c1ee8499096a094c5df81931b8a363c6eb8dbb18c60c943e5819d0ade153c614826f05d2104c7868dcf127220f42b087df23a2227438e85730381094e24c83410406179c08983dd07f2335c06a8bbf017a37146eb8dbb18c6153c1928c2905d2066c22884bb1b9e35a4094856104a64aca192c1132b9e15c4074856101b601cc19244b5977e37146eb86a71a7512661a0820302260f745df8dc523c615a430295cf18520ba40cd8dcf1e1a46948c2883d01b634448e89608890b1e840b4836e88e312342ea863702c21e4c2fb8c5888df175407189b682274e1c0894441803e2cea213cbdd003e377a1fdcbd3003e373a1f8cc29003e2d821e2c7b311b509de2a480e3206e3e6c13b902284b3304c12c4113a07a044a1d2cd5b0fba4a72172c19b02ba0b921cdc48d00ee152443e4113840653a408941b3870e35a2089c113040618b49eb85671f1a076c93785ad2652377c56281db08022efc59d8d8f1b9e067431981b3070e1f241b3c4891ad1044e10194e9003e080c2b193d70ace3e340ed85ad0b8a4ca462984010e320d745e28a4115a62f445c280770a92) (ReplayFast.packedGroup 6 0x84c38c912705060a5414791151fa6433412480b481db03b40cbc7f7038a005c0048007035e0f743d089f713e62cec5df8255185208b46c783f905e610cc1079237292e065c41b88eb24b614fc4919479261636ec2a383fa845b0bc41164255835e234465e41af835e088e3f98426835f088c10783f916761e8400b81af045b55246eb41af9b1e2efc1ee8e57035e1dac41b83a111d655b492d8553152d088e1ee8223167634445df8c290336065c217822c844709ac468840081db0594076401d82d21e84111801c84a7002431d422d8ffe4a9a0ded28b0f7e1b841ec40c782ca1e0c0a5900f0e4a06f40249356816b02d406341c1891e1362089c40f052503b60bc87a1068a0ce4392836f12ca520a00ec1690e720ce4396401782261e74004801d01da17b400b928b12420d143ba40ed81da06de00f81c08367130c56a401d822606dc3ce81b3003906de00480ed03c6007c56a81b71db62e9a0dbc37f01d9044e08980ed81da00240db85ed0f3a4a2c4908345003a1dd400bc015002e313a00ec79d124217b40b2865f032a313c00e8015011908961708cd6843b171ca37421583e607c427089dc83670d14945412f83e24f0449540ed825e00241ee81c501da37644f689ef166e32b4aa482db0ed606cc6e941ff8f5232b492c925481db07143d4812f07ba03b410a84d31242552416d8bab164e31fc60a8d8b03fe361a10ac4d31b1903b60e287a9025e0f7410a8ddf13ee2efca5a821d05b62484aa4876b01d908563d48b39159652d416d892116062b6c5978343144503b610a8e5701da496a10ed549195d03b66da80ec842b23a447591d1106e06bc16891451a1507fe03d82e483cf15d42ef89a2838b102459d41bd83e607b41a741b7825e377a0d9cc2511b62eea0d7c19d13a9065e0cd849113aa53d40948dd72aba3712097c7af022600246ed87f90f5e2efc311812f041e0fe46c781971a2200240d983f1036e06bc6b481df152e0d0c13084bd1b7506de0cb87af1a2204bc10783f91b1e06cc1f88bbf0ba20f7459d83c5158a2a5c2938343042906ce0d782db1ad106be1c28c9482ef05dc6ed41978f5e33e4097842682ef007c5ed412f825e044e00f8112825f00241358401025e376c5df86230ba219d454b80db016e256c39d83fb0a963d12097cc2904d6100409784371ad2058454b8bbf0012376c0cd862307ba02dc0da883d106e474447581bd2716104406d83fb162236ea097cc2916762a5c0ae8bbf0012376c0cd862307ba02dc0da883d106e474447592f5271656e406d83fb2a9e3712089c0090ebd03ce0af8793043903560a580d481cf177421840d58c5e53c2049c6071381002606a8009036e05dca74801f07ba335c07380f3032e0894049812f24de044c155875312ed024e04994e9003e06bc15586b503fe101c300819b24a21ffc4a641afa9d2007c6138c21059225dc0ff871d2b1e2ff2089d2c329d2007c61082c9056e06bc46182d305c21802079c00915ce0ffa073c1b701aa007c00483dd044a18a4089824701ce2b1459a82d11a6e079c35a40e781aa044c12380f3044a06dc00494e9003e0f740d985e50d6a07fc20383ff09a64a143b5833515b6024c5998b1d1606066c0b080e72bca07120d9c01f184e2ce43b788da8227035400f8009036e00a4244829f001206dcb0883fe81e700240db81130f5e06cc56280f307fd06ce3d7822501aa06dc00483dd045a06cc0cd9421012508b6014801f09120a7a0dbc0d5003e06dc4f98254836f109c0cbc3dd001203540cb82e90449065e0d9819707e106ce06a801f16760fc412981b301a9065eae78569045905de0bb8196812753a400f809314e505de135840104ee0354112800907ba05dc0db8ae705d20baa155c01f07722a520dbc0d5003e255c12a8b3882ef035400f8009022605dc07981b7158a27a412a41b780124ea413b822529d2035400f83dd02620aac175819b11b606dc3b5883d1dc647446e68e8f1a1d0bae06a801f1322095461342abac22109a13bc26b04ee1002097c12f05a109de06a822500120f741748276825f007c097427784ee002406a801f05550ba6a74801f07f60ba454b42ab87e22b9c59d427784d6100406a800909a606ce00f81b281e718ac0794255801253a40458896844b035400f81131b89035606a800907fe134c1128a35146e0dd451c4225844a09dc089800901aa0ffc12a802929d24ea415582ef05fe17d40b08375177a2edc3ce82ea85ff002406a83ff04ee09541ba8b5a85df00a45ca8b5917261e740b085f505d7135ca3142ab97220dd45da4277801203541ff825789a62e9a12ad61117b9089606a83ff01aa00242698225177d069e23385c9091a069a0e0cad5072a2dba06ac0d504ee4ce400494e90382095c49982ab04a9095e06a827726720024a748257038109de626800883f314cc1be838116d903560e0800929d209dc06a81f9064a2ebc5e98b87178e2efc0cf83068557181c30185e7001253a431c87a902d252cc72288fd0e6a127c1b78065066e4d3213bc0d51979095e5ee8bd314862f1c4588ad484ab095c5df40d583f20024a74808b038206ec08987d107f24ea40ed80d501fe179c12a953326a24ac43a5874f03e224f44bf898104ee25ca12ac1c1001253a49d485f509a607e4192825504af2f745e98a43178e))))) (q (q (q (ReplayFast.packedGroup 6 0x10f433a84d327524ca44ad85ad0f461cec14d81190c1e0c14270845f00be065208cc087022a256c39d871d0c82045c33a80db09a64ea400f80850c46005c00588e5065a090c2e382191ad2373c109854b057221e43214117810a19043494115813a007c6c74085822a007c08b961113f2021208bc09d022a007c6c889df13ba0aac3208c4f05c904563ec8087803e27cc042c641000e007c6f08a1b0c82045417282ab0bda059431f801f152e02144ff888d01b6373c0438575022e0bac0a192750ab1045e08a801f152e021432082e51a761e2c20888e911d6230c41b8126810f007c32082e5055622346e7854b1a764cec09b939f023a23aa042c01f152e286c32082ab0bda0594043808508f6045c08c878a822f190408a82e5143606942398559082223cc41789db1065021600f81151a76286c15585ed02ca190409b81170f161b9c23f8085150215ec23292c11dae33642a884770ab1045e3208a1b0aa6153478285590ed6156c0de4087803e0aac08a864105ca046c6b48831152e286c2f681650c7e373c043847b0aea05141758143022e15620a2c641003e1e2c0b388ef0821049e155888d003e373c4ff80db0c4636eca2b85fb11ba089208cc6e70be1045600f8de1055617b441f8a1b002e02740b2801f1b1e049c0d281150872046405b814718de314410281ae822b007c04e8d8f11a235a415581270c8204b499d80170006286c17f8831010e373c042878b0aa61044479882f028a20cc1ab89db0ab204542ad87190359051620888f3105e154c320801f19ae16d441940878a960394391939f11d2230c48385230bf20b42042c5ed0dce4f540438085005603c427192fe8237059431f87a1086a0dc40f381ca813b02741d3864105ca005c42d8002813b19041d382e5033a027432082ab0c46007c0a581d10662109c0a285d1065a1a4c08d82b70cba371405c8551036207046e7411b813a0aac0e88641003e067434984270ba2154c20888ed11e622cc417811b1b8a276c10c411b83a2046a0cec2ab013a19041d382e5025b0744003409d8c820e9c172809d0ba21ebc320819d0c46007c6eb80070ade1a4c09682b7036a371405c8551269223a40e08dcf2b2206c43e4925d0659070658880db1e8906d63208007002e000c7f08623003e243c38c85651b9e152c0d681b105c20cb20d8c54b01ca3d120d6c0b3035a14342328ed6825b02743d786410d26007c6eb85d10aa6104447688b3025a371448d8218825b1ebc003811ba4c6086204ec2ff0c82005c0018fe10556059400f842713ee17b404e86e712460bc441f87bf05c235a46f08c51106232543e5847f1b9e0aec43b82d0813b007c6eb819d074e0aac0b2863f056e104447588ed106e1b64459809d0102087491987e302521dac0da409d8c82005c00182b7082223a4311819d0c6215bc00f82ab02ca0bc46f087cb113a23ac41b811b11da22cc36c89070aa63f842748719013a35a43cc84210fbe04b40e0812927c63b5c0d8876b08ca02cc3df850d192a1b2c2ad80791e9a373a0e0c641002e000c1d382ab02ca18fc39281b500e61dac2cb81ad1e0904b638e80db0a3a4ed46e7409d882223b445985530b8e0aac2f6801f13ea27c44fb87a102f24b6ca3c876b0d9632543758f0500f204b40d68597095e3d3404e81c085ff007c54b41438aca18bc23a858b02861de4131421d803e08740ce82ab02ca17b4040891f18c636ec09495450aa21c943b58073257e472a0b3cde11b76373c0b38d1085e33acc62741b58bda1c940d781b5008e023400d83090af21e6caf442ef875e1b7a175c79f25a10ba614986a104150aae15582eb05d21102175c64103c60aac45482e4823b20dc67c83ef02390ba600f95691a750b9600f81610006215c16dc3e51b1d0b463cc842b2c290aae32081e305a23b6c155844085a31904003801f16762a5c15586230c825524491847b0f1604c42a9807712063c14476876b116620ec25887be8593007c6eb42b7803e36ea155c01f08110a7e00f83e71b1d080e2f08202834f15040d341118a8a04420a1c46302850a5637285b08527005c8704277802e44aa105c017041507f61ca81fc84c30c8446b4255803e102a124c7d507ed08b600f951a8447005c8f041f9802e2fca0e2c01706a106d600b834c835f005c1a94197802e0d2a0b9c017069105ae00b840482c3005c1ff4103802e040a0a4c5b302e5008e011816a828705240a1413f802e52b207bc0171d8103b62ef8582806308e401840c7803e07e2045c0f701164d5205bc7d5271d005e004801702ed00763918660802f005c00e80b59bc2007c5ef401d8fee065c00b800907ba02d400e80c707f2083c0038bbf1852066c311813f1ad246244258837036a02dc54b40c7997a007605a83dd003a0fe41078bbf1a2230a4311819b152e02dc9e7960a803b02d40cb8631002e00245df8d111b1e30a4137844d0c461f2c0ce800703a200746eb8d690ade171c3cc81612312040441285931096122c28d853f115a0fec26a8654816b065c00b8009016a03b41fc81a5024e22344ff8439041e2efc54b83fb01b602dc2a5800713ee05944f99357028e031c39289ad1bad03b665e80b5844631546c780ed032e17b400b83dd06160fd41078bbf1a2235a4224819d084a2a5c0e8883f1bae089c56b8c951b8a) (ReplayFast.packedGroup 6 0x2640ba90f30d12265443a890d0e1a315c061423b850624fa061c4e909e643a425c82e480730bfc110893f05fa0a5c74d830f06522654186828305e21bbc04c8039204e030c7b8823b0e1e2154906817589fe0942061c05f008a0c3c194948d290e060c0c584a102ea446411786831e1e0efc8a686e70dba0cba01cc329061e0a5c74d8009007204141804039861e0ca401c838f07120ddc1c88a950b1a288a01cc03901860abc8a7875322a90c0684d84e31ee10bfe49f85ef05fb05ac49f422984520ca41878f0284533b341898eba84430bfc273413d9cee0afc7fa40b1a1423ecc13c906c80c7058400b85ed02d202c43d083c506de04f49b7892700c601141b695af086613e44d1413d8012077a058d4a107a60652031c3c105fa1d8c3d0816907660dbc1db85ed002e0b849b789272b8e018c0228587027a1dfc01584e50c1608a411085ef17c602c2114c0630ec60a5c17083010451139630e84fb09ca0d32281d455110657fa27fc3a702c113e6749830f1d390c0673c834c8333066418044ef8012001a273cfc106263f3a271c18703c5136655b8a8d08ce2a3a1dfc30f065245420c2c185152d08761e2800903be039a089c11304390c0626c8b66824b005c1df8125060113861999046806b41cc835900b1e7200d483644d989b205821b7d56506dd137e3aa92da89b3136400f80090c76007c12b44d986ea0f121a7c34f08950f1600b84d91a75053e0a783c489b3007c00b8b96899f2e3400f8d2a898b0154001429f84ce06942004055853e01521d1c3e5074512fe350841d0761128e0f4863b0016376a02ac4a3177d013630b8607009a015428544a387c22eba202c68509461ab4a9c43cd999a1012135c26b0799028613580a084c309ac13044bd84d6163a25dc26b28550ba613582e883f709ac0fd420f84d649ea065c0cb041d0b5e13582d6896309aca2443c984d60f22257c26b0b51127e13591ee893309ac409449184d65482201c26b08050846135821084930924107448f84d6244223ec4f9041d11de1358ee688e709aca14446984d611a2238c26b278504ae135812a88df09ac3b443c784d60f1a231c26b0eed117e13589c288a309ac78a444d84d633b2224c26b0e0110de1359444886309ac9b941b984d606e2215c26b1da9082e135820a884709ac8f5442184d64792147c28f041d0a46148820e85330a6410740cd819a083a140c281041d0a1e143820e85070a0c107420984d6082220ec26b2425105e389820e882709ac38d426784d6099a132c26b04c9104638b820e82d709ac0b5440f88c23cfa205c3e50f85015e5108ae900f22ca2019c05700650f3676a86a51e2a063a1b8c3690a260cec42842f185e2435c18990e481430f24201812b1e164b240508183039d089609283cd04ee0c020b6c7a102da0dc207ac22501e907fe11281fe837b08940de412f844a04ba10bc225042d025e11280968813089439b4407844a506a202c2250df51006112872887ff08945fc43f9844a31ba0a6c2250299098e112826280470894011414f844a053a100c22504010fde112963e829308940a443f5844a51e21f5c22512a90f9e11288be87cb089466c43e3844a14921eec22526ad0dae112836a87b708943d243d9844a0f621e2c22524ed0f0e11295e2877308941f5439f844a56ea1cbc2252aa90e56112953c82db08940b64381844a4b5a1bec2250e810de61128c4e86bb08949584353844a31421a8c22510b10d3e1128cd4869b089433e402b844a00aa1a5c8731eed0d267a88235218d0d1613f90d3046a3d6a19cc27b047608bc7b24337866e09ec11d8f2a866f3c7c11a8fbc866b08dc7de4331847a08dc86541b1901a06c413d827f1f8d0c9e1bb83911acd0c961f48bbe864720741bb8389071e2c72089c1130d7a30aa190c3e91929039e190832701cd0c8681f830f20710c464cc8815192507ae0f58b6706ee2e6a186c30d0e8e3b2a186c30f06523c0217fc30f06523f92178c329061e44ba175d0e304f23f8a0d8d10704f23ffa09cc1b102710b96875831322110b864f9801f1309059e0b388de85b31d5c15042d18c0e4fe215dc22503e24f0215ccb7b003e33c2155c27921bd0986149820b2bc2484a121c4a31f0908964fb801f1311087610e8bfb1a0a106c67f421d843a105ca45421d98ba306a10ad34b035d08163b6922483ab078c0ea41e7846e48120e8cdc1003e2f220e5cbe9003e2d5a0e0c2d91f1249847ab41b5836a3e5413f901c836b09ec13c8f9c836306c413d82791f6d06c67d2827f20e106b611a8fa6833b16fc2644059944a50bc02c416f8ef225120b3c26106460c3482741378c4e49cc09b91ae828b1e6c3e041438f1a1f12098c1af0242065a093c5e324450476071847082370c1449f41198f42079c1b841178a120a34285411581aa0652073c31120c9035600d841c813b04c4425884d106e20ec4e9408791da20ec475883711d247440cd813102ba4bd4af8961a810b005c3fd400b822a021c21e84d327524ca44ad87a30e760a6c005830508fa1384141816a8017021c08a895b0e76021408c8eb5013a007c10a843d06d6134c9d487d1034a05bc32081170cea0aac00b814b01aa1e14005847d1b8a2bf4073845f0aa202e434c94190ad6017c10c8ffd01b208e47ea4119855605943208115010e)) (q (ReplayFast.packedGroup 6 0x18ac2f3834704064a1c0b992b32bc100763038804802b0bf454b93d7002a0c142b18771207a033c0d5808507f602d415b83411676007468840858ace005418285630ee206ac0488075018a0a2a026c1bf07f500563b88567207a033c0d580150762021402680cd23760a4467c80b305ca07340e380db0c5a002431c926f0c8e158c2d38075021a209c46180bf0eb61bf4065923102f61f5c33583d105f203d2065d5b50e92054438181c501b203161fd8549056d02fe2b1856724de18b43a88487018a142426a83fb2c320ada042d31f291901362b180150ee2073402683b10ace14341958892809b11f426e83b10ace143431692cd0ee206ac17280cb00120a8467c81f12b6a03f4134800f07aa0bec026926f28864d7c0d7404d8ace178c1cb8cda802b1dc40e681c7039206ac316856700120cac00a8431291a0b94026856308624d64103861709ba01d405f80552a220f5c04283dd04c901d62af801f00e902fe06982c104c9013645384bf0a19005681e877103560b9408b81c7039a03c4008800f01fa0cac2b38009058e005409584710806013c02683d7027e0b42026c5630ace13a40048055009a23dc3aa80be809b1dc406781ab05e2157a00ac771038e07340788011001e03f4163903d03560b940e48117009a005419585670012056c0fe850d054211e444941fd8c5a159c1f5864705ee05d20adc41f018e056c0fe8b38809b03c4008800f01fa0cac81e8771035618b42b3800905ca098c176804c84c7198c0088471080603da026c7030cde198c13083d70c2e0344026850b00a604fa122c2970845045e3b881c7039a03c4008800f058203f2078c56724de1dc40788cc10ace136ca2980cf0c5a40f40048311002a0cbc2388403009e045c13183950af2015491887670ec2071418a82b9099e091489e913104aa1dba197c62d0ace4b343a680c48623136c31685670862158c9ac4305a37a16ac7c642b7856e2f1a17ec0cf05e103ce04880ff0c02157c79640cfa07a109c067839901e50b8e00f8a42819f03cc7c685e7019d03ce079903d1bbd03ce0798a97060a0bf481e8f8d0bce159c9378ac50c4e16b431691e329d204ec9948dbb1b9e363c03b854905c50c1654b82fd207a3e342f3856724de03cc562862d23c653a41d8813b1b76373c1cd8465070e0b441b342fd9f1a179c59d40f39f1a179c56a93d71f1a179c2d6856724de18b48f194e9207a002409d8a39158a2ecc5db8c53265201dc2b78549175603cc0e6959f1f063dbc1d48f7681e726a40798b9a85e340f41a042e5a07a0092157c01f172d0a1e66384bb03721432138c4cd0992019478540bf9eea3de47af834b017e3d5210ac43303f104de76280011e0e09c475e41339b8e153c6de407f812a53440358561026e334c2f2903d03b2054c10a85bd092627ac03f8133050e417c6318dc4850f2a5c140cdc50a9e36ea03fc153171e29cc69b8d331a62143c03f854f20bd085604a813719a607642b092f70c0a180c2f2806b0c7214dc0e485c30f420c8c5878d23070631aa09bc09500d61584ae78d3b084e0e4c59d40958ac20254316813a812b01ac04a94d11bad025609b809481530d4c3df40958152025403582830ac253a41f88ddf177e37846e28a971a22334405c80e1085e4b6c6dd844f0a9e40d49358ff4826f15f405485e7012a01ac14194e90b960fc45df8de11b8a2a5c688859b033602e409b960b1a76212c42788370db220b49198129050216043b582151c9636ea10ac5e7042a2a02140c4651502318a054c06b03b6158404a8283015204ec32786052a4902a60ed870901524f2ca519397090603e204ac2830ac21d4411d813b0152181404a40f99b7637146318a97192a0d5c68b40eb976a2ecc51c940f16cd01ae2b080eb027601ac17882830ac203ac05486050ea25672035c28705e20a0c2b080eb01520bf407c806b261656cc13293cb142e528ca7480090c7207c49cb82e50c06181430386090c56514c24182af19a617940ed840925b60a043cd83d92af21aa41a9830485cb1584172428785060bc4054856101d603e4035930b04ca0a1a09dc6470276193217ec2fd05e202a414185610c5a136c23e848f25990c361a984b28603007c5e642ff803e2dba17ec2830ac20bf431684db022e013c8dd42fd85e20a0c075926a85e30bc42d585bd29d20bf43a887c506810bf62b0823a85e3158429b860505cb4bdc15740eb8ac20abc97b860524de334c0ec903d0bca007c14194e917be290c5c38ad5179a106407591a10a6e2f1ca7d85bd00ee153c4f580911f0d03ae81e8bcd19a6076456a8a430ac249bc0e680eb178e53ec03b854f05e903ae2b086e7092603ac9cb42afa9d20d0214bc2f307a90a0e2b0873f058208ea01ccf590662090419c8f59046e3d3a012c03900490946644854f1915093e3be963a847714ec29c85ab277508860058b6683cf2ef40058dd882eb16b4aab40c39aca002c5cd40999526002c51c403986162254188400d85fa24fc00685ef0441003601c823b05e2030c876800d21e21ab449f829721de43cc3da80990d1226548c989051212483447f824f07fa1b3c86482411ea6128467a400d807243cc06190ed0f6a24fc14b823b05e243bc344875305ca464c48488ff001a079c7a988852191030e01c893f052e43bc11d82f10dde) (q (ReplayFast.packedGroup 6 0x56c16082bf0eae1d343aa80cb19f200c433186670d3a1a7c350871505e204840cb8293028e0f3ca87825b018e59041cf83b90f5a0bf40478071179639ac0c58060806300040f882bd0df200743a680c919f20a34209401d8e9a1d549d88083242a0f9419c86c906a60542000c7550142485404193b1000207bc3a680cb19f20a8c00e80150e220ce41f2815128ca1f141a981e30b5e1b2402c82c7058a257c19e83d103aa015412c909c803b1d5490a808327621d5c3a681fb08260ffc985806f114e0b5c0dc8249083a0cf4afe865b001e08ac01892f7003a01540858feb20b6287412f410b828621cc153823702160ad2018c1e319d6593c22f8fa71e3a3ecc03a803080df39dc0378149030a1562037ce7719a2050c176806f0121050e17f813e80df01bc176821b052104fe1288a52814300043ab8755019633e4193815b02a2031c011801524de201c2f381c9014239dc09f82fd287209c404740a1914e19fc12481a101f101060ef832b03ce0e140614023819633e4001800727520152000c21702b633e43aa81ef0286040c1a2829d0eae1d340659641079213a400a87110e2a141c28282f5027e012c20184312a8e010405084e3290e062c0c1800109925294239849505be008c1a740418082077c0a680068083133414b820300820ab40b6824114a5085e67c875503de050c1a2829d0196020cb2080150e22085c19b80910abe078c0b68f40828705441918327010617b4a328339028616e437b8210868b33e4b2080cb002a052219cc323064e0f94a3243378bda0fe20f7c755019633e433586770826005425881ed03de01bc1488149134d0cd6b208cf8864f0c9c1c4838d06ea31e2193c32719260dec63a433183ce077a197c35b18e90cae0ef822184423242145c0910abe0a2a18cc5530a961e2c25b8dce855b0c642a9954a80bb01746484005800a0ab211fc1df26cd032e0b58cf880731d649d4873d05420afc16082bd01964cdc59f81a30ca213142b48317007108ce424823f04663d7a01cc1c300722fb465580e314bd0c960ed8590863f028c15f87ed233e112207ac29301ea054218ac14f05410aa61548d6080af015c310853119010c461f98976861b0f0c95a43018bca0c0497b860707e64d42180c75925690b8e1718a9685cb05c40ea428d802a001a13ccd69070e2cea127c3011b89016e59a801f15a10006000829d04f100060b5828d049e016c000424f849e3a7a146c2e504f30a240028eac80b759042808575075613a430a86130c22180c14680a305860a8c15e820f1c6a3a9c7528e911d62016c74a427384e6436c13c826c84e701b4139826c86171bd4209426d80da3f6c1368fc4860b020c20942fda2ea07cc13c87b30f6e443a090c2f10262048449f815085f33aec00642eb88d60bac139826d1f9907160e2831502a10416336866302090bd60a58fdc85e306bc466815085db01bc44f823d05da09cc1208f1e85db09047a84041a0ce429c020909e8407080c85142e59d5a3a4413d8e9e85733f3413d8ff0855f440c7fc827922b904162ef8104855742b413f8fae846f3de411b8f5e852f422c850826d20d90a46198829104f209cc11b90c6852308f419a423584ce19943398260835b08d40d695de846b420411a8f48835b001413f8289035a3c7213ac30b0922596c52d4269a0da42e413d90a084c7176419c8263069208d413a90d284cb228c132827504f64372132d14104da441a131cf5104ea3d6a020c041047a1012127c26d1d21092635080510839080eb26908d1f6a09b414e906e83571fbc3f685ad063d01be03781ab04e6080a122cfcb045e3f5a103d00722ee09e488842059f2e3e541368f98840709b47e441fdac820a820f9c1f30f6640120f9c7b11e6507368ba81bf04fe09cc8a141c9897a511a0e1c7b7111106fe0df82750f6e400a0dfc7b71fbd06d68ba87550f6645e20bdc17b0bb106ae1558fde834706d4433418d8086012c0c7417b866e0ce41a24035806a41c20b6cf3d04da3ce20a8c2af1a75053e00a9640812f579c30b873b077614d40c6809682931164001412b895e4b2208ec67b0619045eafd816c821b177c0a7410585c2102a07ac30b073903c62a4811c81db005c12240d387de0c92067c417049103360f987630699032e39e8498812f025c20340c58b720522026c7d9009a33441a0404d8fb20d0400f804d178e49bc2b0853f0c560b8c5e980c507e2480c56a84c3002a007c026862b01da2dbc1c48b96818b007c1d280e3104e12d2026c01f178e005418087d90682007c5ec85e505c6153c00f801508ce03144c2804d07f6158466980cb25ee076c56a8605034601dc5c3841905ea073429b823b0b7a1cc41fa404d8a2a007c1718b6f00f212b40fa804d017633e2062c01f172e119c171854f003e0e2c56a8983130e03140658bd3019a0fc40ec857102ca036c2568073232d033626b85c908ce18942a7841b292a0e940718111119622bc45c88cf10a612ac27b87e3040a070a065c5e5002a00242b08cd325ee573c30283f10836032c2de89eb1a49032e29a85370e7e4f2c241836122f503163ec801f0012122c2d0859f091a0fec2b0806b25ee573c30283f10a6a274439f8baf28160074989844e817f235445d88cf1186119c31291a7020a0b4a059c6a10d361d6a042c14b049e) (ReplayFast.packedGroup 6 0x33e433586650cc6003c3ac80070f7e0d4c011c151005e000a007c0b30f1d00160918cf9041207b4011800506d60afc0074005824633e4228806f0eb2008c00080050196001c45385690ac211a403cc015068232541a0879702960adc03c86cd1e523de413f8f90824701bc3ac80230002048c00280cb19f20a8401c82bf05820af401881a30142001c3cb80150ac20d040a382a882972f2c6dc8dc31b9a0a946ea41479112070c1ad8bcb192608f47de41419d0a1f7405a40a18ae2128a037c189057e07c4002836b000e33e405088a703120afc0f8836b00020b0c3ad80230246001406595cf24de179c323814100dd02860c482bf03e20dac00082c30eb6008c0918005019633e4286814b2b9e49bc2f38647028201bc228934d018e0282037c06f242e471417841418246179c32386070c06201cae7863903120afc0f8836b00020b0c3ad82bd0582008c00280cb19f2061c0c086bb064e125c0a88147028210741dc806e8313008c00080cb19f20a840078208830b16b42de84cb2589010622580408047001419a8015004504260278cf9063e0a341b140278212129428c8231004d053627e804f06c5052e0028022824700140ad4115829e001a085c4551e463fdc11c8fd2814b04ac28280a4820b005419a40fb893e114479040e98ad2556a057c0af16cd03461f0855e8193026c51340c5959e13c47bf8f350afe37fa05bc25f22c2416c324916e815f007c0268b7080bb3244529854b0aa60174646953f1911019e0658002800b032c67c8001000a0544104802f00ce0afc15080a7829e000a033ccf9000a054401780cb00ce023e00a800280cf001467c82090002032c0fe800502a233e4104800101960af4b20801d803a00c2017c3e905660c82015cfd11fe203ec7f7401d81a607ac00f80bd1fa23f0c117832e800b00040658cf9003a001401583010bca334445e896b005e0764b20800f03e20afc15e83f90ce60974130805504b201bc19e911b22ba451c8ab8fe706b202f427a8b9e801f0004065800f054100be00e8001019633e401782bf001e07f2017c02b19a2024400e88bd0bca0c040658cf9005e07b424f841d001e0fe40088013057a0a0c12e8673046a0154184876b00e2023c20a86cb2236451c1ac87e4805f00740158cd1117a000467c96410122032c67c82a100620af4141845702f6157c6458c8914a6323c64680bb03e900ae00281e30002032c01782bf001e00ac150402f800a00040658cf9014e11440c3802b05c205cc150803106f20894160802f00ce0962053ccf9000a029c20e80510ada1c92053ccf90002032c01582a103e20af41bc817b1065019e17080cb016e0cda020c259227d003e67c841d00a20044228849f114e001400e80010196003c0ad80c700824d342f3846901d2065405087590ad21584033964f014e06fc21340a79fd2092c7cc83f123aa1362050c8a7099603e2007ccf9083a014422881ed000a000400785ed032a17040b281df066e51943998759005a4bda007ccf9083a003c228849f03da001400e80010196078c0ed83010bca33441fc883f0e6608ac01692f70eb2055419e808f00aa10e41e8408f80e2023c02683df1751023e5b3855f046d01c600f80bd0abe3c82016c60510fd001600e800119f201c424f8451083a01440c7815b000a33e422880cb093e07b415f82c1057a0dac016808385564272016c0cb19f200b40d681cb045a31d42168c96805b032c67c90d503a6015420a8609005a007c00591bf152501c600080cb19f200ac09c4031855e00c413f827b1f8901be02a825910c900c634b90f480570cd400ec001019633e400a801d00561e0c3bd8031093e01bc258846f03c61f84a838fa904ee0af4275820107ca1b6c38f406f8062005467c849f019601bc3c78cf909620de4251406f857e0b0405191bb080606340b98225014d00c600a80cb19f200c415081f1057e0dac251806183be04e2029c1e3027100c600a80cb19f2229c228842b0a1a02bc3ac8c9b0cb6078cb2582bd035a20ca015c01d002a00040658cf902b600c4015826b0083031c020402b802a032c00382a100561cf415f87ec8063056c081849f005600c407b85e1042100c60ad81030096031c1e491bb00dd00ae30387610f0e052c2f0865d1fba088c015830902460452015c7d1000d007600a800119f20b84105801d0ece098410087d1000e186c30382e102aa031436d810501a20b441d0931a803b33e410582e10002032c00e8053093e00c4178812105860af4051804b046a00ac27582fb07ca0d3436d849c80a700740aa82e1002a00040658cf90a1a229c17881210542014c16182c10a3e06c43ad8149152e1b9c156403199f2082c00a81030196127c17881370062012c239862f140100c609b81030bda0f247d4818703020184a52801f04c62dba00ec015020600040658cf902b60074018849f05e2031c1e4806f9f52061c030c1370312060419594a504c500c60ad820b002a0a844538451067614340c78759039a031c198401d802a001c15f82c305c233e43f887a30f4e080413040018062018400081f1057a1be400e832702a2056c15f87570eaa032c67c86670d3a1a7c350871505e204840cb8293028e0f3c12d80c72c820e7c1dc82fd011e01940e08c9280c300040f882bd0df2007419381510206)))) (q (q (ReplayFast.packedGroup 6 0x9c02b8169006a33e4065803100464b6c2f686e70eb20654132804b02925904173878f01324edc15640578062032c0018041801e1cf40294035806a008c05182c10586009c0188cf908060104002800f0cca23d43e7823f087501060118cf90586009c16e831f022900d60348022804f00c401180cb19f201840f08065296a015c7d482c3004e04ac048856510121d6a013c0230062018467c80cb03c2015c7d480a3057a0b0415f82c300ca000c151804100b21d6413480270212013c08b4027806a09ec8609081216a009c80b40598eb60534038805904f65952038d07120de41ac3b9906080af019402b82bd0eaa52d4018806103c21b7c41940698146083c67c40578eae1d5403294b50062008c67c8057014a001a02bc02300d214143ab875500ca032c018806103c2000c67c816d099a015a034ccf92c82008a02bccf90abe0fa41f08151042a015a032c0cb006201840f08003004633e4002800f0e7a543c18f8fa90eaa1d5c38a869f025605b426680d100ad01860188061001e49742228c530c360c6a030c031019633e403081a50989018601887ea80bb1114007405984f6405c84081f72179010679c8f4104f63d22018c1050045009632892d3001d008e02080250046017416182bf0062003c02c82dd0681016667c80cb0082008c02e8283004a0b0c15f803100b201840ed81390eae02c2030ccf901960104011805d0506009416182bf0062016400782bd003e18e40b892d32612182430a861b23c60f1c04880af036201543ac81e480b3007c00a805880bb008c00f8025008200540658cf9054201743a687571cee08ec02cc04d17aa29142a28bce804700940208015019633e403080bd00460a84102874d0eae0bac73b823b0a32373a011c02500820b0c15f8023006352d432881ab005e076a011c023057e0b0c67c8041002a018405e80cb00b213b4020802300c233e41f78151002a003c15f80cb05c6015414082f31539008e1618cf90082005403080bd00460afc16180311bc1008e065802280c300940208015019633e451c8bb50176018416182bf050601a40188bc10047008c0298fea8063032c67c806500621f7415c820680cb032c67c875720021f7409e4061802a0a843a687571cee08ec03440258082005467c8025017a018451c80bb1769018667c8041002a009405e805d009a176a02ed4b50602031a012c2c119f2032c15087571cee0b3c17582cb008209b43ee84570eae49bc00a80cb19f20164a5a950f060200bc25e81c9004a0c0c17440599532371c09985452c6e3742029c05919f10106029874d019633e4001804100b3543c02a404180a61d5c00784a30081014e0658cf900a60a8403082c10ca20282020c755019633e402081df0006016405882bf057a0da436f805d003e0fa41f0815105e62d92020c01524de00e40e482fd084d00e63d081a8805f003c39e80050cce032c67c801515b24ea4b20802f027602cc30387ed057e0a8434e80f4805f003c002801519f2590401186a5005d008e3ab80cb007233e200ed641177e325405e941d0245003e00780410046076435b801c8047001401186a50d361efc0ad403b808e024404485690bc600ea011c041000a199c06580710eae1a7404580910bc652ec99c80651e1606bc011408b800a01c434f87570eaa010400a8cf92c82032c266808b1cee0bb400a80af003e04fa045c00500e21a7c3ab8755099a01049378015019633e415f82bd011602bc0a1801f0515022e266964103ca593c08580f880e3010400a8cf92c82001406582a1057a01c43ac86e3036202440bd814280e3010400a8cf9001e590406582a105820afc002866b0cca01c40488fd90ad2178c133829f261201240ce4071808201c400a8cf92c82032c15082bf00620af416181411e2d01c60078041002a33e4b2080cb05420b040028665057e00c4045801104ce4c242df85af11120af4119809f0ad201c4057409fac8206c426881428117003c15f82c1231e0af41618041002a33e4b2080050cd61994065829f0116006402a8415025e01c42d785bf26ed022e0d284390116542c200406f85fe0882020c4a3001d00760b281cf05964b72007c00f003a001a01ec27502a10076002801d0d360ac2015d0a31f5a404c84f90a1017a030200ec01d001e032c67c8061000a003c04f401d803a001467c87152c81007600780cb19f20074178804b23761e3a011c1210236054200ec00f000e00140658cf90f02008a007ccf9002a590402080cb001e0004150400f8082007400a800f019633e416182c1057a0a0c00081b10062068c037803d020e3f447e1822f0055041e083827d09e62a9c87f403d840e448c87e8519045e00f2037c45300de09fc0838e8b040d01be229806f04f6081c1228519007901be7de8fcd06b60932020ccf9000a1a8400e8015001e032c05982c32c8204eca058040803b1d643ab8015001e001433586650cc6032c67c802f0d4a01bc15e814706a60544b2087570039051e2139641038500be2b085690eb2005467c8155064e056c0a8963b018e59040eb964f03e6048a007c005019633e415f82cd0002003c01787590ad215840378155002a0c9c0ad81512c76053c06381d7039a048e0a58a9480df005435281fc805f00140658cf90eb61a6c18a400f857e000416680050196) (ReplayFast.packedGroup 6 0x19e1bc805680cb07a402bc2e1061a0194180805680cb17b40a8806509a655a459d40658602004c00140638f7e1f143cf83528013002416c406180120baa018c0090061017600482fc80b300240e2405780120522007c009001d015600483ac80a7002473b40518012502a025c0090541011600483d68083179c0c8403984aa044a019c7cd01bd008e6df8a8f1b86307c6d888b11661005eae780908027215c0be8032801b00241784003800600260208023002e004c01c800d05c20f140048161076a10f40ee80e7021a054a021cb3b180e2d5201cc0170d6a004a00dcc331ad1004e004801304a6002c006801b0789004e004800d00260b8a00dc01f166e0e3c00d403385b62efa017c0150609004e0f4802b167500360068013005e05ac031402f801a005c01780130012077c2814013801a005c01780332b560ed40b585ed28aa220c004857701aa004cabe86a3198a00e2009c165001a18fc00b802f0066557ca2a8013001217b444195ab076a15dc1d7921502d60b843bf83a3019e00e667c829a806700bc00b93130066058201ac1e9185100be00081610bda20fc006816b005e089c8f8923b00c500be00680090bda010c2bb94a1006a1214129801f00720f1400481df033204d401788308073007c1e28009007201ba021c017001a0f4c2f6883f0002520c02180452b5e061c0c183c5033213e41774043890a00d41e280090086087201ac5ed002e0c42006c04b006a01041e2800903be0032025c17902c258441e28009008720cc0f4803986ee030a01ac7bf02c20ed4b118179024a010400486e700021d64021803503be0594984804b05c20c5c02f81bd01f900d617183c500124b7401a803903d21e2c2a981628097010c0bc8161076a588c3ac80410bda002425181612c460b8c1e2800903be00d401c81e90632058a021c01702f217b40a29182808305ac1474039807241a201fd62302c20c04b11800310b60f9a01ec00b177d00ee01d8f8322f6129c8bf403b80763e04254917c807712941214039a0860ccc8574035a17613848364033886a059431f8295023100be1098d68804713bc1e2816109a60c9a006c02320ea0c3c114800c805b2f5c00f8dd48057376c2e98bbf0c4602d41f8815d033600046888959085e582c0708007056e11b404e855d0a96375c6e283fb08ea3312013d4e907f500162a2800480470ca418982f8803b2c0c59384251679006e648801f16d5006605c8629160e3c6423381568023175c03b88e101dd003e139806c800b18a405c852f08c204a445c855480030044007800500361a840008cf908261be400c4011801e001400d8001053a33e40dc8757114e032c00c8055057e03b417986b0801f33e400d80050eae1d5433f86a10002092414e80cb001e1dac00e800300421efc00840218bce4aca00ec0cb011d00463b588a7099a000c23480b7002203148b18f750f6200ca008c8a7019203ea007c0cb011e33e400d88a7000a1d54000829d0e0e032c0018469007207247f981b51795001600d801d0512001400e82bd057e33e400d88a7001e118c010816906d2144c99a8371041a16f40ca8451086e199413380ad00220c5c06e81de8043003c00280cb19f200bc262400f80424ea40074021803a001415e8cf901960b749ae84d302a200840698002804333e400d8477089a082400e82c301960a0c4538469016615a403c4005803a0af416082bf058633e400d88a70196008400a803b01ae0014013825d2476076c0158759004500ae91d81db0056034c0a882f302ea485c325402b802a00ac7a085690069001600d8021000a003c3528ee302b5009e00e82bd057e0da467c80cb0036007415f82c1057a008401d801501ae52d410680270842229c23481db02e2492c02a8ac52c9e026a013cf5d035a020c1428edd0395008600e82bd057e33e40338021004a493402a402581a60542011c8a703da1d6c0598437089a0f6c179802302ea0d941b94023851200d412f8f4b1e763d24796803f1e39008600e82bf003607b40658cf9001e00840f0803d0702056a010c00f2572056a00ec0cb19f2007439e82cf059a003c0108023004a0b943ae4025803a1cf401340238042007439e800f0ea21d4c67c801b114e032c01d84cd00320102010c01d0e7a003c3a88753059a0b3c0658cf925b600840a79587027644fca05834104dd008600e87510e7a003c3a982cd19f2006c0658003004607e402a401d804a008467c801b114e032c001801508d200bca5a802d08a210dc35280b325b615a42b0801c805b000c2f388a708d20054021875b25b615a42b0802d0d4a00761a0801c80871a6c016c41d00a24aca012c02119f2006c45381ed01960c9402080030076478c2b485e301d21824016875b0166132c0ad8025089a0e5c0c285bf087e0b1c17b83728077229c21b803a8083024401a80a712a500d603a855f145a0ad400f807b0cd1009e0078019803233e2010ccf900a6003c00cc0d300aa08540a84011803607b400c801100420fdc1f1805c8047229c0a8828708ee0fbc1f484cd01d5006e02b802319f2006c01384df296a0452018c16702e6054200dc0310196000c0208cf90196009c01a804b0046010c09b8169296a045496d86e502f21e844a786e7075e55c400c801b043e040c1e6404b99f2008c02b94b5022a)) (q (ReplayFast.packedGroup 6 0x478c59d82b70f6e0042005c00305c6001c00f800b003635a2005c007003e002c00784d3001a363a007c007003e008a005c007003e002c0138d68801700f403e8007003e0d541808279084d001e003800b07e2003c05a803d2672000a005cbbf0026002c5d38007002e2f6c18080092672109c1fd82b701e20b8a007c00f177d002e0058bbf09a6004a005cbbf001652d4009400b80160fc45d7819f000e2efc5c38003001200541fd8bcd26720c1c15b400b800e2efc001804d1db602d2003cbbf000e02d4005804d03bd002e00e800a800f002c00383f1003b076400140078376077c00e8baf00162efc004801507f6001c5e6401d84ae005c5ed801b8602109c1c281d6802f1904001400b977e002c0d94013816a003e02680028017000c5df801d004e076a003c4d7081a0e9c0dd85e705c6151407181111b4a213c46494c705a6148c24582b70e3a478c01b86071c8a54143f68cf91149000e0038001065a0b8c0bb8003084e1d7c3fc85d10016188c0078d8f07e24414293834323a200b415b88e9121e190c2a58dce801f001c00184d31ad20e1410c4007800e06dc001800700261e7449082b700ae00fc0bb82e1007a077459d835d0b4e16ac0eb807b002e1efc3bd878100360fb4336880326a2181c30b8001088e0d7c17180f30122025c00782d500aa036c22d8baa8037015c3df878101521cbc1ff401780ae1eec1a881ff0065004e17095770e6a1e7402b872f023a0d44054400780ce000e0bb8003056e00c40008831000e18ec0f4800b006a0b8c01d80e100260544491802901fe1b9c2f4847f00c5004e0f480070dce00ac02192db00360ddc41940038006154c17140038b9e00e40218041008a00d40968017006200044188007000618ec0098025104a006c05a817925b605bc2ca877f0db60d340678dce8083010401a8045801618ea020c47b10664e7c479882f000220c417180e1274d00ee31d800b03bd00e641981e9000e0e0c00d807b00724b7c476838f02a2552423d883b0c76002c0bf815d185100e6311863a806327cc3fb8a18805330a400d844f202a10a467b8d12802f0194014400f86fa14f2006c5631b8a2efc614800d0a5e001409482c9003e0b8c0dd800f03be05dc2a8939f0b8e23a404391d116764b842f588511ad1003e004840f07f500361fd800980620adc00487512c6d0026004800d002a003ca688031056e178c249856109924f4c351801680631284007800d0012158400a80311032012cae7809480631284048400f80721584018800f29a201ac00a80f880731584018800f29a201ac006801526f2131c02c82e3012a573c03a828101b1003e00784930bc60f2a007d4d1006200342b0801500fe00e497b800f056e178ca6188990dc6130407b400f806200e4a68856125ee01ac04a800f158a0b8c00a802e8073181422e8561006253440358009002a1d6c8ee80f880631584937800d0012012c2b0801500624d940278493024d00c6a618561002a03e4a74801d809a02d2006c015003a0adc2b082e3001a075ca07824e805f2efc6e288fb1675003600686050ac200c429b849b005d00c602f802f808e023400ec015001a18ac9a586050ac2124c2f1845d0ea21322007c1d929cd00368f185610c8e179c04882e3056e53a42b0801503ae503c705804d1b8900263aa94e90ac200540049397056e49bca6980010e9a08ec933800f06c20b8c01d802f0c8e4bdc09d85ab0bce071c29a8617008a169412a8ac5001a0072017d26f00a200e42d295cf01020b2447d8440801f193c32685ab14c5003647d8080801301042b080150012105c208926f27a619fc04885610bce201c32381870c0a003401894530199002633f802f002a0c2c2b0926f002a00bc9e982b700920b8ca74823b24ce0d840048061001e153c3ee84571b8d00be02482e329d2158400a86650d421a743a6823b2c6e499c1b0800900c2003c017805d0fba02aa024c5610c9e19342d586050e9a14d2020c14f0531005e2b0926f002a010435493d3002e206402540178ac2005c04a40418ac249bc00a92fb00924694a0b805f00960aec098807e805b109c0e887f91b89002600480528053007c3af4027807a478c3038488804700f4614803d0046091c17191b5002a2efc18082b70336009c0028dc301e2357c26987a9138202140144023a9d22efc01e82b70046076c61483fb0bce0b8c00a8193060201040168dff01e221bc29794511ac50106171801500d23712011c03d185253a41fd82e3177e00540c98301056e008c6ea80691b85008e15b848d177e0b8c0cd8015032600f407888b1004621bc295852f00d201cc0ac81290082016a011c2e329d2005418082b70046357c49987a9012501a605c846108ce22e48d3403d80da00f4a74801500d20c0415b8ddf1b8a0fec2ea8633091a01bc6eb8c63034e1c7472c8d690f2601c459d81d90ae22b6408f8ce512822a5a038c56f02be2364240406f8602377c3158521240609e2036cbbf00d300f415b801f00d22e9c0368a4280d3007c15b803d00d253a41fd8015179a07642b891b501b6290c5ec84ad00e602fc1de406d8886007ca7494b51cb20cfc1fd8b870e3a198456a403d807a007c03687af0ebd00f601e8dda80db007c5ee801f00da31dc5d3406d80da019e170806680db007c034c37f15a9) (q (ReplayFast.packedGroup 3 0x2c00680b500120fec000801f002a3714171854501720394a3688c5119622dc417961308ca003c15b8c630c56480cb188b3a801f043c074400d87e2000c003801f002a371400483fb081e0b8a002c2e3001a001c00f80171bb6002c00a8dc5017200241fd8427016a0fc40cd84610a5e21bc002883d117204a40398dd72c36584c2b785cb1676119463185e70ad200842658d6909160402006c007003e005c6ed82e3084e00343158dd7001e0adc99c81d9063900060008d10801f001c00f80171bb600546e2800907f6151405c81f5005e161400c400d800e007c00b8ddb002a371400483fb05c6151405c84272406) (ReplayFast.packedGroup 0 0x1c00f80050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35005 : (runProg 6 (evenMask 217) (s35005,get4 s35005 0) p35005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 30] [40] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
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
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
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
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  intro h16 h28 h62 h64 h72 h78 h84 h88 h92 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35005 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3320,Z7024,(R u1 Z3 1)⟩,⟨Z908,(R (R Z4668 u62 62) u126 126),Z908,Z908⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),Z5234,(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u109 Z2313 109),Z5827,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z164,Z3559,(R Z7316 u16 16),Z164⟩,⟨(R u88 Z1122 88),(R (R Z4849 u72 72) u96 96),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1778,(R Z5364 u84 84),Z1778,Z1778⟩,⟨(R u49 Z2523 49),Z6136,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z351 u72 72),Z3799,Z7459,(R Z351 u72 72)⟩,⟨Z1301,Z4967,Z1301,Z1301⟩,⟨Z1985,Z5537,Z1985,Z1985⟩,⟨(R u113 Z2725 113),Z6526,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z592,(R Z4162 u78 78),Z592,Z592⟩,⟨(R u28 Z1420 28),(R Z5108 u78 78),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨Z2176,Z5701,Z2176,Z2176⟩,⟨Z2987,Z6856,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3382,Z7098,(R u65 Z28 65)⟩,⟨Z980,(R Z4740 u72 72),Z980,Z980⟩,⟨Z1585,(R Z5270 u96 96),Z1585,Z1585⟩,⟨(R u45 Z2331 45),(R (R Z5860 u62 62) u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3632,(R Z7364 u16 16),(R u65 Z225 65)⟩,⟨Z1146,(R Z4873 u72 72),Z1146,Z1146⟩,⟨Z1837,(R (R (R Z5388 u62 62) u84 84) u126 126),Z1837,Z1837⟩,⟨(R u113 Z2555 113),(R Z6260 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3845,Z7534,(R u65 Z440 65)⟩,⟨(R u28 Z1318 28),Z4999,(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨Z2018,(R (R Z5586 u62 62) u126 126),Z2018,Z2018⟩,⟨Z2804,Z6722,Z2804,Z2804⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4248 u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u28 Z1436 28),(R Z5131 u78 78),(R u28 Z1436 28),(R u28 Z1436 28)⟩,⟨(R u43 Z2223 43),Z5735,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3035 107),Z6908,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3454,(R Z7179 u16 16),(R u1 Z45 1)⟩,⟨(R u28 Z1009 28),(R (R Z4765 u72 72) u78 78),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1616,Z5300,Z1616,Z1616⟩,⟨Z2435,Z5996,Z2435,Z2435⟩⟩,⟨⟨Z269,Z3679,(R Z7392 u16 16),Z269⟩,⟨(R u88 Z1177 88),(R (R (R Z4903 u62 62) u72 72) u126 126),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1880,(R (R Z5429 u62 62) u126 126),Z1880,Z1880⟩,⟨(R u113 Z2613 113),Z6320,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z488,(R Z3984 u72 72),Z7619,Z488⟩,⟨Z1350,Z5024,Z1350,Z1350⟩,⟨Z2050,(R (R Z5630 u62 62) u126 126),Z2050,Z2050⟩,⟨Z2827,(R Z6770 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R Z748 u16 16),Z4422,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1499,(R (R Z5156 u78 78) u96 96),Z1499,Z1499⟩,⟨(R u107 Z2240 107),(R Z5763 u96 96),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3101 u92 92) u128 128),Z6935,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3498,(R Z7293 u16 16),(R u65 Z116 65)⟩,⟨Z1089,(R (R (R (R Z4797 u62 62) u72 72) u84 84) u126 126),Z1089,Z1089⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5331 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2505 49),Z6068,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z308,Z3733,Z7419,Z308⟩,⟨(R u120 (R u88 Z1231 88) 120),(R Z4937 u84 84),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R u109 Z1930 109),Z5487,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2665 120),Z6414,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u43 Z531 43),Z4092,Z7776,(R u43 Z531 43)⟩,⟨Z1398,(R (R (R Z5071 u62 62) u78 78) u126 126),Z1398,Z1398⟩,⟨(R u120 Z2083 120),(R Z5665 u96 96),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u113 Z2924 113),Z6800,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z828 u72 72) u96 96),(R (R Z4546 u62 62) u126 126),(R (R Z828 u72 72) u96 96),(R (R Z828 u72 72) u96 96)⟩,⟨Z1521,(R Z5193 u84 84),Z1521,Z1521⟩,⟨(R u107 Z2272 107),(R (R (R Z5788 u62 62) u96 96) u126 126),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3248,Z6967,Z3248,Z3248⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3325,(R Z7037 u16 16),(R u1 Z9 1)⟩,⟨(R Z931 u84 84),Z4700,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1573,(R (R Z5245 u62 62) u126 126),Z1573,Z1573⟩,⟨(R u109 Z2317 109),Z5836,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3585,(R Z7325 u16 16),(R (R Z188 u72 72) u84 84)⟩,⟨Z1127,(R (R (R Z4857 u62 62) u72 72) u126 126),Z1127,Z1127⟩,⟨Z1782,(R (R Z5373 u84 84) u96 96),Z1782,Z1782⟩,⟨(R u49 Z2527 49),Z6182,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z360,Z3813,Z7477,Z360⟩,⟨Z1306,Z4976,Z1306,Z1306⟩,⟨Z1990,(R Z5544 u96 96),Z1990,Z1990⟩,⟨(R (R Z2755 u56 56) u62 62),Z6588,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z604,(R (R (R Z4184 u62 62) u78 78) u126 126),Z604,Z604⟩,⟨(R u28 Z1424 28),(R Z5114 u78 78),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨Z2201,(R Z5710 u96 96),Z2201,Z2201⟩,⟨(R Z2994 u126 126),Z6869,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3393,Z7137,(R u65 Z32 65)⟩,⟨(R Z985 u84 84),(R Z4746 u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1589,(R (R (R Z5275 u62 62) u96 96) u126 126),Z1589,Z1589⟩,⟨(R u45 Z2338 45),(R (R Z5868 u62 62) u126 126),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3639,(R Z7368 u16 16),(R u65 Z232 65)⟩,⟨Z1161,(R Z4878 u72 72),Z1161,Z1161⟩,⟨Z1856,(R Z5398 u84 84),Z1856,Z1856⟩,⟨Z2574,(R Z6272 u16 16),Z2574,Z2574⟩⟩,⟨⟨Z459,Z3854,Z7552,Z459⟩,⟨(R u28 Z1322 28),Z5003,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2026,Z5597,Z2026,Z2026⟩,⟨(R Z2810 u56 56),Z6726,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4280 u84 84),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1467,(R Z5137 u78 78),Z1467,Z1467⟩,⟨(R u107 Z2227 107),(R (R Z5745 u62 62) u126 126),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3044 107),(R Z6919 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,(R Z7183 u16 16),(R u65 Z65 65)⟩,⟨Z1057,(R Z4781 u72 72),Z1057,Z1057⟩,⟨(R Z1620 u96 96),Z5311,(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨Z2483,Z6008,Z2483,Z2483⟩⟩,⟨⟨Z273,Z3684,Z7400,Z273⟩,⟨(R u88 Z1181 88),(R Z4910 u78 78),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1884,(R (R Z5441 u62 62) u126 126),Z1884,Z1884⟩,⟨Z2626,Z6340,Z2626,Z2626⟩⟩,⟨⟨Z500,(R (R (R Z4044 u62 62) u72 72) u126 126),Z7702,Z500⟩,⟨(R Z1354 u92 92),(R (R Z5034 u62 62) u126 126),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2056,Z5640,Z2056,Z2056⟩,⟨Z2839,(R Z6775 u16 16),Z2839,Z2839⟩⟩,⟨⟨Z755,Z4470,Z755,Z755⟩,⟨Z1506,(R Z5167 u78 78),Z1506,Z1506⟩,⟨(R u43 Z2244 43),(R Z5768 u96 96),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3105,Z6941,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3506,(R Z7299 u16 16),(R u65 Z126 65)⟩,⟨Z1094,(R Z4812 u72 72),Z1094,Z1094⟩,⟨Z1743,(R Z5339 u84 84),Z1743,Z1743⟩,⟨(R u113 Z2509 113),Z6076,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z321,Z3758,Z7437,Z321⟩,⟨Z1270,(R Z4941 u84 84),Z1270,Z1270⟩,⟨Z1943,(R (R Z5501 u62 62) u126 126),Z1943,Z1943⟩,⟨(R Z2678 u84 84),Z6422,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4114 u62 62) u126 126),Z7782,(R u107 Z548 107)⟩,⟨(R Z1407 u92 92),(R (R Z5079 u78 78) u84 84),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u120 Z2092 120),(R (R (R Z5670 u62 62) u96 96) u126 126),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z2942,Z6809,Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4566 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1530,(R (R Z5198 u84 84) u96 96),Z1530,Z1530⟩,⟨(R u107 Z2276 107),Z5799,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3258 u128 128),Z7002,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3351,(R Z7057 u16 16),(R u65 Z20 65)⟩,⟨Z936,(R (R Z4721 u62 62) u126 126),Z936,Z936⟩,⟨Z1577,(R (R Z5256 u62 62) u126 126),Z1577,Z1577⟩,⟨(R u109 Z2322 109),Z5842,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3598,(R Z7329 u16 16),(R (R Z192 u72 72) u84 84)⟩,⟨(R u88 Z1133 88),(R (R Z4861 u72 72) u96 96),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1807,(R (R Z5377 u84 84) u96 96),Z1807,Z1807⟩,⟨(R u49 Z2531 49),(R Z6234 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3820,Z7483,(R (R Z377 u16 16) u24 24)⟩,⟨(R u28 Z1310 28),Z4982,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z1994,(R (R (R Z5549 u62 62) u96 96) u126 126),Z1994,Z1994⟩,⟨(R u120 Z2763 120),Z6620,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z613,(R Z4214 u96 96),Z613,Z613⟩,⟨(R u28 Z1428 28),(R Z5119 u78 78),(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨Z2205,(R Z5716 u96 96),Z2205,Z2205⟩,⟨(R u43 Z3005 43),Z6874,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3401,Z7141,(R u1 Z37 1)⟩,⟨Z992,(R (R (R Z4752 u72 72) u78 78) u84 84),Z992,Z992⟩,⟨Z1594,Z5284,Z1594,Z1594⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5956,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z244,Z3653,(R Z7377 u16 16),Z244⟩,⟨Z1165,(R Z4886 u72 72),Z1165,Z1165⟩,⟨Z1863,(R (R (R Z5406 u62 62) u84 84) u126 126),Z1863,Z1863⟩,⟨(R u49 Z2587 49),(R Z6282 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z472,Z3875,Z7597,Z472⟩,⟨Z1326,(R Z5013 u96 96),Z1326,Z1326⟩,⟨Z2038,(R Z5608 u96 96),Z2038,Z2038⟩,⟨(R u120 Z2816 120),Z6742,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4312 u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1489,(R Z5147 u78 78),Z1489,Z1489⟩,⟨(R u107 Z2232 107),(R Z5753 u96 96),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 Z3063 64),(R Z6925 u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3465,Z7193,(R u65 Z69 65)⟩,⟨Z1067,(R (R Z4788 u72 72) u84 84),Z1067,Z1067⟩,⟨Z1624,(R Z5315 u84 84),Z1624,Z1624⟩,⟨(R u49 Z2490 49),Z6036,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3708,Z7406,(R (R Z295 u72 72) u78 78)⟩,⟨Z1186,(R Z4915 u78 78),Z1186,Z1186⟩,⟨Z1888,(R Z5454 u96 96),Z1888,Z1888⟩,⟨(R Z2650 u56 56),Z6352,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4058 u84 84),Z7725,(R Z507 u78 78)⟩,⟨Z1358,(R (R Z5049 u62 62) u126 126),Z1358,Z1358⟩,⟨Z2064,(R (R Z5650 u62 62) u126 126),Z2064,Z2064⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6780,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z773,Z4492,Z773,Z773⟩,⟨Z1513,(R Z5175 u78 78),Z1513,Z1513⟩,⟨(R u43 Z2248 43),(R Z5773 u96 96),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u109 Z3147 109),Z6950,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z139,Z3522,(R Z7303 u16 16),Z139⟩,⟨Z1102,(R (R (R Z4824 u62 62) u72 72) u126 126),Z1102,Z1102⟩,⟨Z1755,(R (R (R Z5350 u62 62) u84 84) u126 126),Z1755,Z1755⟩,⟨(R u113 Z2513 113),Z6092,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z341,Z3763,Z7441,Z341⟩,⟨Z1279,(R Z4946 u84 84),Z1279,Z1279⟩,⟨Z1956,(R Z5511 u96 96),Z1956,Z1956⟩,⟨(R u49 Z2694 49),Z6432,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4124 u78 78),Z7787,(R u107 Z557 107)⟩,⟨(R Z1411 u92 92),(R (R Z5087 u78 78) u84 84),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5684,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2968 u62 62),Z6837,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4581 u62 62) u96 96) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1540,(R Z5207 u84 84),Z1540,Z1540⟩,⟨(R u45 Z2301 45),(R (R Z5809 u62 62) u126 126),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3263,Z7006,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3372,(R Z7066 u16 16),(R u65 Z24 65)⟩,⟨Z959,(R (R Z4730 u62 62) u126 126),Z959,Z959⟩,⟨Z1581,(R (R Z5266 u62 62) u126 126),Z1581,Z1581⟩,⟨(R u109 Z2326 109),Z5851,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3608,(R Z7348 u16 16),(R u1 Z200 1)⟩,⟨(R u88 Z1137 88),(R (R Z4867 u72 72) u96 96),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u107 Z1827 107),(R Z5382 u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2551 113),(R Z6242 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3825,Z7520,(R u1 Z414 1)⟩,⟨Z1314,Z4988,Z1314,Z1314⟩,⟨Z2006,(R (R Z5575 u62 62) u126 126),Z2006,Z2006⟩,⟨(R u120 Z2776 120),Z6692,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z617 u92 92),Z4236,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u28 Z1432 28),(R Z5127 u78 78),(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u43 Z2216 43),Z5726,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3018 43),Z6892,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3433,(R Z7173 u16 16),(R u1 Z41 1)⟩,⟨Z999,(R (R (R Z4758 u72 72) u78 78) u96 96),Z999,Z999⟩,⟨Z1612,Z5291,Z1612,Z1612⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5972,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z262,Z3671,(R Z7384 u16 16),Z262⟩,⟨(R Z1171 u24 24),(R Z4895 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1875,(R (R (R Z5417 u62 62) u84 84) u126 126),Z1875,Z1875⟩,⟨(R u113 Z2602 113),Z6306,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z480,Z3885,Z7601,Z480⟩,⟨Z1340,(R Z5018 u96 96),Z1340,Z1340⟩,⟨Z2046,(R Z5614 u96 96),Z2046,Z2046⟩,⟨(R u120 Z2820 120),(R Z6764 u16 16),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z697 u16 16),Z4376,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1495,(R (R Z5151 u78 78) u96 96),Z1495,Z1495⟩,⟨(R u107 Z2236 107),(R Z5758 u96 96),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3080,(R Z6929 u16 16),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3491,Z7257,(R u1 Z89 1)⟩,⟨Z1077,(R (R Z4792 u72 72) u84 84),Z1077,Z1077⟩,⟨(R u64 (R u28 Z1638 28) 64),(R Z5324 u84 84),(R u64 (R u28 Z1638 28) 64),(R u64 (R u28 Z1638 28) 64)⟩,⟨(R u49 Z2495 49),Z6048,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3716,Z7414,(R (R Z299 u72 72) u78 78)⟩,⟨Z1192,Z4924,Z1192,Z1192⟩,⟨Z1913,(R Z5472 u96 96),Z1913,Z1913⟩,⟨(R Z2654 u56 56),Z6384,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z512,(R Z4084 u96 96),Z7770,Z512⟩,⟨(R u28 Z1362 28),(R Z5060 u78 78),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2077,(R (R Z5661 u62 62) u126 126),Z2077,Z2077⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6788,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z810,(R (R Z4508 u62 62) u126 126),Z810,Z810⟩,⟨Z1517,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1517,Z1517⟩,⟨(R u43 Z2252 43),(R Z5780 u96 96),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3211,Z6962,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z160,Z3543,(R Z7309 u16 16),Z160⟩,⟨Z1112,(R (R Z4839 u72 72) u96 96),Z1112,Z1112⟩,⟨Z1770,(R Z5360 u84 84),Z1770,Z1770⟩,⟨(R u113 Z2518 113),Z6116,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3773,Z7455,(R Z347 u72 72)⟩,⟨Z1286,Z4955,Z1286,Z1286⟩,⟨Z1965,Z5529,Z1965,Z1965⟩,⟨(R u113 Z2714 113),Z6440,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u28 Z568 28),(R Z4144 u78 78),Z7792,(R u28 Z568 28)⟩,⟨(R u28 Z1416 28),(R (R (R Z5100 u62 62) u78 78) u126 126),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5691 u62 62) u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2975,Z6851,Z2975,Z2975⟩⟩,⟨⟨Z904,(R Z4586 u96 96),Z904,Z904⟩,⟨Z1550,Z5223,Z1550,Z1550⟩,⟨(R u45 Z2309 45),Z5820,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u64 Z3283 64),Z7012,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3321,Z7027,(R u1 Z4 1)⟩,⟨Z926,(R (R Z4686 u62 62) u126 126),Z926,Z926⟩,⟨(R (R Z1570 u78 78) u126 126),(R Z5237 u96 96),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u109 Z2314 109),Z5829,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z165,Z3561,(R Z7318 u16 16),Z165⟩,⟨(R u88 Z1123 88),(R Z4850 u72 72),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1779,(R Z5368 u84 84),Z1779,Z1779⟩,⟨(R u49 Z2524 49),Z6140,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z352,Z3800,Z7464,Z352⟩,⟨Z1302,(R Z4969 u96 96),Z1302,Z1302⟩,⟨Z1987,(R (R Z5540 u62 62) u126 126),Z1987,Z1987⟩,⟨(R u113 Z2726 113),Z6528,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z593,(R (R (R Z4181 u62 62) u78 78) u126 126),Z593,Z593⟩,⟨(R u28 Z1421 28),(R Z5110 u78 78),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨Z2177,(R (R Z5705 u62 62) u126 126),Z2177,Z2177⟩,⟨Z2988,Z6857,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3388,Z7101,(R u65 Z29 65)⟩,⟨Z982,(R (R Z4741 u72 72) u96 96),Z982,Z982⟩,⟨Z1586,(R Z5271 u96 96),Z1586,Z1586⟩,⟨(R u45 Z2333 45),(R (R Z5862 u62 62) u126 126),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3633,(R Z7365 u16 16),(R u65 Z226 65)⟩,⟨Z1148,(R (R (R Z4874 u62 62) u72 72) u126 126),Z1148,Z1148⟩,⟨Z1849,(R Z5391 u84 84),Z1849,Z1849⟩,⟨(R u113 Z2556 113),(R Z6264 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3847,Z7535,(R u65 Z446 65)⟩,⟨(R u28 Z1319 28),(R (R Z5000 u62 62) u126 126),(R u28 Z1319 28),(R u28 Z1319 28)⟩,⟨Z2020,(R Z5588 u96 96),Z2020,Z2020⟩,⟨Z2807,Z6723,Z2807,Z2807⟩⟩,⟨⟨(R u109 Z659 109),(R Z4270 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u28 Z1437 28),(R Z5132 u78 78),(R u28 Z1437 28),(R u28 Z1437 28)⟩,⟨(R u43 Z2224 43),(R (R Z5736 u62 62) u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3037 107),Z6910,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3455,(R Z7180 u16 16),(R u65 Z62 65)⟩,⟨Z1042,(R (R (R (R Z4766 u62 62) u72 72) u78 78) u126 126),Z1042,Z1042⟩,⟨Z1617,(R (R Z5301 u62 62) u126 126),Z1617,Z1617⟩,⟨(R Z2457 u16 16),Z5997,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z270,Z3680,(R Z7393 u16 16),Z270⟩,⟨(R u88 Z1178 88),(R (R Z4905 u78 78) u84 84),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1881,Z5431,Z1881,Z1881⟩,⟨(R u113 Z2614 113),Z6332,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z489,(R Z4004 u72 72),Z7623,Z489⟩,⟨Z1351,Z5026,Z1351,Z1351⟩,⟨Z2051,Z5631,Z2051,Z2051⟩,⟨Z2828,(R Z6772 u16 16),Z2828,Z2828⟩⟩,⟨⟨(R Z749 u16 16),Z4460,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1503,(R Z5158 u78 78),Z1503,Z1503⟩,⟨(R u107 Z2241 107),(R Z5765 u96 96),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3102 u92 92),Z6937,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3500,(R Z7294 u16 16),(R u65 Z117 65)⟩,⟨Z1090,(R (R Z4798 u72 72) u84 84),Z1090,Z1090⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5333 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2506 113),Z6069,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z309,Z3735,Z7420,Z309⟩,⟨(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96),(R Z4938 u84 84),(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96)⟩,⟨(R u109 Z1931 109),(R (R Z5492 u62 62) u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2666 120),Z6416,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u107 Z542 107),Z4094,Z7777,(R u107 Z542 107)⟩,⟨Z1399,(R (R Z5076 u78 78) u84 84),Z1399,Z1399⟩,⟨Z2086,(R Z5666 u96 96),Z2086,Z2086⟩,⟨(R u113 Z2928 113),Z6801,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u96 96),(R (R Z4548 u62 62) u126 126),(R (R (R Z829 u72 72) u78 78) u96 96),(R (R (R Z829 u72 72) u78 78) u96 96)⟩,⟨Z1522,(R Z5194 u84 84),Z1522,Z1522⟩,⟨(R u107 Z2273 107),Z5793,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3250,Z6968,Z3250,Z3250⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3326,(R Z7053 u16 16),(R u1 Z12 1)⟩,⟨(R Z932 u84 84),(R (R Z4702 u62 62) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1574,Z5247,Z1574,Z1574⟩,⟨(R u109 Z2319 109),(R (R Z5837 u62 62) u126 126),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3589,(R Z7326 u16 16),(R Z189 u72 72)⟩,⟨Z1130,(R Z4858 u72 72),Z1130,Z1130⟩,⟨Z1784,(R (R Z5374 u84 84) u96 96),Z1784,Z1784⟩,⟨(R u49 Z2528 49),Z6204,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z366,Z3816,Z7479,Z366⟩,⟨Z1307,(R (R Z4977 u62 62) u126 126),Z1307,Z1307⟩,⟨Z1991,(R Z5545 u96 96),Z1991,Z1991⟩,⟨(R (R Z2756 u56 56) u62 62),Z6592,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z606,(R Z4190 u84 84),Z606,Z606⟩,⟨(R u28 Z1425 28),(R Z5115 u78 78),(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨Z2202,(R Z5711 u96 96),Z2202,Z2202⟩,⟨(R Z2995 u126 126),Z6870,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3394,Z7138,(R u65 Z34 65)⟩,⟨(R Z986 u84 84),(R Z4748 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1590,(R Z5276 u96 96),Z1590,Z1590⟩,⟨(R u109 Z2356 109),(R (R Z5872 u62 62) u126 126),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3641,(R Z7370 u16 16),(R u65 Z233 65)⟩,⟨Z1162,(R Z4880 u72 72),Z1162,Z1162⟩,⟨Z1858,(R Z5400 u84 84),Z1858,Z1858⟩,⟨Z2575,(R Z6276 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z463,Z3861,Z7558,Z463⟩,⟨(R u28 Z1323 28),Z5007,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2028,(R Z5598 u96 96),Z2028,Z2028⟩,⟨(R Z2811 u56 56),Z6727,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4296 u84 84),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1468,(R (R Z5138 u78 78) u96 96),Z1468,Z1468⟩,⟨(R u107 Z2228 107),(R (R Z5750 u62 62) u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3045 107),(R Z6921 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3462,(R Z7184 u16 16),(R u65 Z66 65)⟩,⟨Z1063,(R (R (R Z4782 u62 62) u72 72) u126 126),Z1063,Z1063⟩,⟨(R Z1621 u96 96),(R (R Z5312 u62 62) u126 126),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R Z2484 u128 128),Z6012,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z283,Z3688,Z7402,Z283⟩,⟨(R u88 Z1182 88),(R (R Z4911 u78 78) u96 96),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1885,(R Z5444 u96 96),Z1885,Z1885⟩,⟨Z2628,Z6342,Z2628,Z2628⟩⟩,⟨⟨Z501,(R Z4050 u78 78),Z7703,Z501⟩,⟨(R Z1355 u92 92),(R (R Z5040 u62 62) u126 126),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2058,(R (R Z5641 u62 62) u126 126),Z2058,Z2058⟩,⟨(R u120 Z2867 120),(R Z6776 u16 16),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z756,Z4472,Z756,Z756⟩,⟨Z1507,(R Z5169 u78 78),Z1507,Z1507⟩,⟨(R u43 Z2245 43),(R Z5769 u96 96),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u45 Z3121 45),Z6942,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3517,(R Z7300 u16 16),(R u65 Z127 65)⟩,⟨Z1095,(R (R Z4816 u72 72) u96 96),Z1095,Z1095⟩,⟨Z1744,(R (R Z5342 u84 84) u96 96),Z1744,Z1744⟩,⟨(R u113 Z2510 113),Z6078,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z322,Z3759,Z7438,Z322⟩,⟨Z1275,(R (R Z4942 u84 84) u96 96),Z1275,Z1275⟩,⟨Z1947,(R (R Z5506 u62 62) u126 126),Z1947,Z1947⟩,⟨Z2681,Z6426,Z2681,Z2681⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4116 u62 62) u126 126),Z7783,(R u107 Z551 107)⟩,⟨(R Z1408 u92 92),(R (R Z5083 u78 78) u84 84),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2097 u72 72),(R Z5671 u96 96),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2946,Z6812,Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4568 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1531,(R Z5201 u84 84),Z1531,Z1531⟩,⟨(R u107 Z2277 107),(R (R Z5800 u62 62) u126 126),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3260 u128 128),Z7003,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,(R Z7059 u16 16),(R u65 Z21 65)⟩,⟨Z941,(R (R Z4722 u62 62) u126 126),Z941,Z941⟩,⟨Z1578,Z5257,Z1578,Z1578⟩,⟨(R u109 Z2323 109),Z5844,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3599,(R Z7330 u16 16),(R (R Z193 u72 72) u84 84)⟩,⟨(R u88 Z1134 88),(R (R Z4863 u72 72) u96 96),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u107 Z1815 107),(R (R Z5379 u84 84) u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2532 49),(R Z6236 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3821,Z7492,(R (R Z378 u16 16) u24 24)⟩,⟨(R u28 Z1311 28),Z4984,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z1995,(R Z5550 u96 96),Z1995,Z1995⟩,⟨(R u120 Z2764 120),Z6640,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z614 u92 92),Z4220,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u28 Z1429 28),(R Z5120 u78 78),(R u28 Z1429 28),(R u28 Z1429 28)⟩,⟨Z2206,Z5722,Z2206,Z2206⟩,⟨(R u43 Z3009 43),Z6875,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3412,Z7142,(R u1 Z38 1)⟩,⟨Z993,(R (R Z4754 u72 72) u78 78),Z993,Z993⟩,⟨Z1609,Z5286,Z1609,Z1609⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5962,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z247,Z3654,(R Z7378 u16 16),Z247⟩,⟨Z1166,(R (R (R Z4887 u62 62) u72 72) u126 126),Z1166,Z1166⟩,⟨Z1869,(R (R (R Z5410 u62 62) u84 84) u126 126),Z1869,Z1869⟩,⟨(R u49 Z2588 49),(R Z6284 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z475,Z3880,Z7598,Z475⟩,⟨Z1327,(R Z5014 u96 96),Z1327,Z1327⟩,⟨Z2041,(R Z5609 u96 96),Z2041,Z2041⟩,⟨(R u120 Z2817 120),(R Z6748 u16 16),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z694 u16 16),Z4338,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1490,(R (R Z5148 u78 78) u96 96),Z1490,Z1490⟩,⟨(R u107 Z2233 107),(R Z5754 u96 96),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 (R u28 Z3065 28) 64),(R Z6926 u16 16),(R u64 (R u28 Z3065 28) 64),(R u64 (R u28 Z3065 28) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3467,Z7200,(R u65 Z70 65)⟩,⟨Z1068,(R (R (R Z4789 u72 72) u84 84) u96 96),Z1068,Z1068⟩,⟨(R u28 Z1626 28),(R Z5316 u84 84),(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u49 Z2491 49),(R Z6037 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3710,Z7407,(R Z296 u72 72)⟩,⟨Z1187,(R Z4918 u78 78),Z1187,Z1187⟩,⟨Z1889,(R (R Z5462 u62 62) u126 126),Z1889,Z1889⟩,⟨(R Z2651 u56 56),Z6366,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z508 u78 78),Z4074,Z7728,(R Z508 u78 78)⟩,⟨(R Z1359 u92 92),(R (R Z5054 u62 62) u126 126),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2067,(R (R Z5652 u62 62) u126 126),Z2067,Z2067⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6782,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z774,Z4494,Z774,Z774⟩,⟨Z1514,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1514,Z1514⟩,⟨(R u43 Z2249 43),(R Z5774 u96 96),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3150 109),Z6951,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z141,Z3524,(R Z7304 u16 16),Z141⟩,⟨Z1103,(R (R Z4828 u72 72) u96 96),Z1103,Z1103⟩,⟨Z1756,(R Z5351 u84 84),Z1756,Z1756⟩,⟨(R u113 Z2515 113),Z6096,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z343,Z3764,Z7442,Z343⟩,⟨Z1281,(R Z4947 u84 84),Z1281,Z1281⟩,⟨Z1959,(R (R Z5519 u62 62) u126 126),Z1959,Z1959⟩,⟨(R u49 Z2700 49),Z6434,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4130 u78 78),Z7788,(R u107 Z558 107)⟩,⟨Z1412,(R Z5088 u78 78),Z1412,Z1412⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5685 u62 62) u126 126),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2970,Z6848,Z2970,Z2970⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4582 u62 62) u96 96) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1541 u62 62),Z5208,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u45 Z2305 45),(R (R Z5814 u62 62) u126 126),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u64 Z3270 64),Z7007,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,Z7073,(R u65 Z25 65)⟩,⟨Z960,(R (R Z4732 u62 62) u126 126),Z960,Z960⟩,⟨Z1582,Z5267,Z1582,Z1582⟩,⟨(R u109 Z2327 109),(R (R Z5852 u62 62) u126 126),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3609,(R Z7351 u16 16),(R u1 Z206 1)⟩,⟨Z1138,(R Z4868 u72 72),Z1138,Z1138⟩,⟨(R u107 Z1828 107),(R Z5384 u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2552 113),(R Z6244 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z429,Z3830,Z7531,Z429⟩,⟨Z1315,(R (R Z4989 u62 62) u126 126),Z1315,Z1315⟩,⟨Z2008,Z5578,Z2008,Z2008⟩,⟨(R Z2785 u126 126),Z6696,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u45 Z622 45),Z4241,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u28 Z1433 28),(R (R Z5128 u78 78) u96 96),(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u43 Z2218 43),Z5729,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3028 107),Z6895,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3434,(R Z7174 u16 16),(R u1 Z42 1)⟩,⟨(R u28 Z1003 28),(R (R Z4759 u72 72) u78 78),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1613,Z5295,Z1613,Z1613⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5978,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z263,Z3672,(R Z7386 u16 16),Z263⟩,⟨(R Z1173 u24 24),(R (R (R Z4896 u62 62) u72 72) u126 126),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1876,Z5420,Z1876,Z1876⟩,⟨(R u113 Z2603 113),Z6308,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z483,(R Z3976 u72 72),Z7602,Z483⟩,⟨Z1341,(R (R (R Z5019 u62 62) u96 96) u126 126),Z1341,Z1341⟩,⟨Z2047,(R (R (R Z5615 u62 62) u96 96) u126 126),Z2047,Z2047⟩,⟨(R u120 Z2821 120),(R Z6765 u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z724,(R Z4382 u96 96),Z724,Z724⟩,⟨Z1496,(R (R Z5152 u78 78) u96 96),Z1496,Z1496⟩,⟨(R u107 Z2237 107),(R (R (R Z5759 u62 62) u96 96) u126 126),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3092,(R Z6930 u16 16),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3493,Z7259,(R u1 Z91 1)⟩,⟨Z1082,(R (R Z4793 u72 72) u84 84),Z1082,Z1082⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5325 u62 62) u84 84) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2496 49),Z6050,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z300,Z3719,Z7415,Z300⟩,⟨Z1193,(R Z4927 u96 96),Z1193,Z1193⟩,⟨(R u109 Z1918 109),(R (R Z5479 u62 62) u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2659 120),Z6388,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u43 Z516 43),Z4086,Z7771,(R u43 Z516 43)⟩,⟨(R u28 Z1365 28),(R (R Z5063 u78 78) u96 96),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u120 Z2078 120),Z5662,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R (R u120 Z2887 120) u128 128),Z6789,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),Z4512,(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,⟨Z1518,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1518,Z1518⟩,⟨(R u107 Z2269 107),(R (R (R Z5781 u62 62) u96 96) u126 126),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u64 Z3213 64),Z6963,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨Z161,Z3553,(R Z7311 u16 16),Z161⟩,⟨Z1113,(R Z4846 u72 72),Z1113,Z1113⟩,⟨Z1771,(R (R (R Z5361 u62 62) u84 84) u126 126),Z1771,Z1771⟩,⟨(R u113 Z2519 113),Z6118,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3793,Z7456,(R Z348 u72 72)⟩,⟨Z1287,(R Z4956 u96 96),Z1287,Z1287⟩,⟨Z1979,(R (R Z5530 u62 62) u126 126),Z1979,Z1979⟩,⟨(R u113 Z2718 113),Z6442,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u28 Z579 28),(R (R Z4150 u78 78) u96 96),Z7797,(R u28 Z579 28)⟩,⟨(R u28 Z1417 28),(R Z5102 u78 78),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5693,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2976,Z6852,Z2976,Z2976⟩⟩,⟨⟨Z905,(R (R Z4616 u62 62) u126 126),Z905,Z905⟩,⟨(R (R Z1566 u78 78) u96 96),Z5224,(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u45 Z2310 45),(R (R Z5821 u62 62) u126 126),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3317,Z7016,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3322,Z7029,(R u1 Z5 1)⟩,⟨Z929,(R (R Z4688 u62 62) u126 126),Z929,Z929⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),Z5241,(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u109 Z2315 109),(R (R Z5830 u62 62) u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z176,Z3581,(R Z7321 u16 16),Z176⟩,⟨(R u88 Z1124 88),(R Z4854 u72 72),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1780,(R (R (R Z5371 u62 62) u84 84) u126 126),Z1780,Z1780⟩,⟨(R u49 Z2525 49),Z6156,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z354,Z3810,Z7474,Z354⟩,⟨Z1304,Z4970,Z1304,Z1304⟩,⟨Z1988,Z5541,Z1988,Z1988⟩,⟨Z2731,Z6572,Z2731,Z2731⟩⟩,⟨⟨Z596,(R (R (R Z4182 u62 62) u78 78) u126 126),Z596,Z596⟩,⟨(R u28 Z1422 28),(R Z5112 u78 78),(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨Z2178,(R (R Z5707 u62 62) u126 126),Z2178,Z2178⟩,⟨Z2992,Z6858,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3390,Z7119,(R u65 Z30 65)⟩,⟨(R Z983 u84 84),(R Z4743 u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1587,(R Z5272 u96 96),Z1587,Z1587⟩,⟨(R u45 Z2334 45),(R (R Z5866 u62 62) u126 126),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3635,(R Z7366 u16 16),(R u65 Z227 65)⟩,⟨Z1159,(R Z4875 u72 72),Z1159,Z1159⟩,⟨Z1850,(R Z5392 u84 84),Z1850,Z1850⟩,⟨(R u113 Z2557 113),(R Z6266 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3848,Z7536,(R u65 Z449 65)⟩,⟨(R u28 Z1320 28),Z5001,(R u28 Z1320 28),(R u28 Z1320 28)⟩,⟨Z2021,Z5595,Z2021,Z2021⟩,⟨(R Z2808 u56 56),Z6724,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4272 u84 84),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u28 Z1439 28),(R Z5135 u78 78),(R u28 Z1439 28),(R u28 Z1439 28)⟩,⟨(R u43 Z2225 43),Z5737,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3041 107),(R Z6917 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3456,(R Z7181 u16 16),(R u65 Z63 65)⟩,⟨Z1044,(R (R Z4767 u72 72) u78 78),Z1044,Z1044⟩,⟨Z1618,(R (R Z5305 u62 62) u126 126),Z1618,Z1618⟩,⟨Z2479,Z6000,Z2479,Z2479⟩⟩,⟨⟨Z271,Z3682,(R Z7395 u16 16),Z271⟩,⟨(R u88 Z1179 88),(R Z4906 u78 78),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1882,(R Z5433 u96 96),Z1882,Z1882⟩,⟨(R u113 Z2616 113),Z6334,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z495,(R (R Z4012 u72 72) u96 96),Z7628,Z495⟩,⟨Z1352,(R (R Z5027 u62 62) u126 126),Z1352,Z1352⟩,⟨Z2053,Z5635,Z2053,Z2053⟩,⟨Z2830,(R Z6773 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z750,(R (R Z4462 u62 62) u126 126),Z750,Z750⟩,⟨Z1504,(R Z5162 u78 78),Z1504,Z1504⟩,⟨Z2242,(R (R (R Z5766 u62 62) u96 96) u126 126),Z2242,Z2242⟩,⟨(R (R Z3103 u92 92) u128 128),Z6938,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3501,(R Z7296 u16 16),(R u65 Z118 65)⟩,⟨Z1091,(R Z4808 u72 72),Z1091,Z1091⟩,⟨Z1731,(R Z5335 u84 84),Z1731,Z1731⟩,⟨(R u113 Z2507 113),Z6070,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z310,Z3741,Z7421,Z310⟩,⟨Z1254,(R Z4939 u84 84),Z1254,Z1254⟩,⟨(R u109 Z1936 109),(R (R Z5497 u62 62) u126 126),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2668,Z6418,Z2668,Z2668⟩⟩,⟨⟨(R u107 Z545 107),Z4100,Z7778,(R u107 Z545 107)⟩,⟨Z1401,(R (R Z5077 u78 78) u84 84),Z1401,Z1401⟩,⟨(R u120 Z2087 120),(R Z5667 u96 96),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u113 Z2934 113),Z6802,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4556 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1525,(R Z5195 u84 84),Z1525,Z1525⟩,⟨(R u107 Z2274 107),(R (R Z5794 u62 62) u126 126),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3252,Z6990,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3327,(R Z7054 u16 16),(R u1 Z18 1)⟩,⟨(R Z933 u84 84),(R (R Z4704 u62 62) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1575,(R Z5248 u96 96),Z1575,Z1575⟩,⟨(R u109 Z2320 109),Z5840,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3591,(R Z7327 u16 16),(R (R Z190 u72 72) u84 84)⟩,⟨Z1131,(R (R Z4859 u72 72) u96 96),Z1131,Z1131⟩,⟨(R u43 Z1789 43),(R (R Z5375 u84 84) u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2529 49),Z6206,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3817,Z7480,(R (R Z374 u16 16) u24 24)⟩,⟨(R u28 Z1308 28),Z4979,(R u28 Z1308 28),(R u28 Z1308 28)⟩,⟨Z1992,(R Z5546 u96 96),Z1992,Z1992⟩,⟨(R Z2757 u56 56),Z6612,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z609,Z4206,Z609,Z609⟩,⟨(R u28 Z1426 28),(R Z5116 u78 78),(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨Z2203,(R Z5714 u96 96),Z2203,Z2203⟩,⟨(R Z2997 u126 126),Z6871,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z3395,Z7139,Z35⟩,⟨Z988,(R (R (R Z4749 u62 62) u72 72) u126 126),Z988,Z988⟩,⟨Z1591,Z5282,Z1591,Z1591⟩,⟨(R u109 Z2357 109),Z5903,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3649,(R Z7373 u16 16),(R u65 Z237 65)⟩,⟨Z1163,(R (R (R Z4881 u62 62) u72 72) u126 126),Z1163,Z1163⟩,⟨Z1859,(R Z5402 u84 84),Z1859,Z1859⟩,⟨(R u49 Z2576 49),(R Z6278 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z466,Z3866,Z7579,Z466⟩,⟨Z1324,(R (R Z5010 u62 62) u126 126),Z1324,Z1324⟩,⟨Z2029,Z5605,Z2029,Z2029⟩,⟨(R Z2812 u56 56),(R Z6732 u16 16),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z688,(R (R (R Z4306 u62 62) u84 84) u126 126),Z688,Z688⟩,⟨Z1471,(R Z5145 u78 78),Z1471,Z1471⟩,⟨(R u107 Z2229 107),Z5751,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3047,(R Z6923 u16 16),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3463,(R Z7186 u16 16),(R u65 Z67 65)⟩,⟨Z1064,(R Z4783 u72 72),Z1064,Z1064⟩,⟨(R Z1622 u96 96),(R Z5313 u84 84),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R Z2485 u128 128),Z6016,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z292,Z3691,Z7403,Z292⟩,⟨(R u88 Z1183 88),(R Z4912 u78 78),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1886,Z5446,Z1886,Z1886⟩,⟨Z2648,Z6344,Z2648,Z2648⟩⟩,⟨⟨Z505,(R Z4052 u78 78),Z7716,Z505⟩,⟨(R Z1356 u92 92),Z5042,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2060,Z5642,Z2060,Z2060⟩,⟨(R u120 (R u88 Z2870 88) 120),(R Z6777 u16 16),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z758,Z4480,Z758,Z758⟩,⟨Z1509,(R (R (R Z5170 u62 62) u78 78) u126 126),Z1509,Z1509⟩,⟨(R u43 Z2246 43),(R Z5771 u96 96),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3143 109),Z6943,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3519,(R Z7301 u16 16),(R u65 Z128 65)⟩,⟨Z1100,(R Z4817 u72 72),Z1100,Z1100⟩,⟨Z1752,(R Z5347 u84 84),Z1752,Z1752⟩,⟨(R u113 Z2511 113),Z6084,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z323,Z3760,Z7439,Z323⟩,⟨Z1276,(R Z4943 u84 84),Z1276,Z1276⟩,⟨Z1949,Z5507,Z1949,Z1949⟩,⟨(R u49 Z2682 49),Z6428,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z554 107),Z4120,Z7784,(R u107 Z554 107)⟩,⟨(R Z1409 u92 92),(R (R Z5085 u78 78) u84 84),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2102,(R (R Z5678 u62 62) u126 126),Z2102,Z2102⟩,⟨Z2956,Z6830,Z2956,Z2956⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4570 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1533,(R Z5205 u84 84),Z1533,Z1533⟩,⟨(R u107 Z2278 107),(R (R Z5805 u62 62) u126 126),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3261 u128 128),Z7004,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3357,(R Z7060 u16 16),(R u65 Z22 65)⟩,⟨Z957,(R (R Z4723 u62 62) u126 126),Z957,Z957⟩,⟨Z1579,(R Z5258 u96 96),Z1579,Z1579⟩,⟨(R u109 Z2324 109),(R (R Z5845 u62 62) u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z194,Z3601,(R Z7344 u16 16),Z194⟩,⟨(R u88 Z1135 88),(R (R Z4865 u72 72) u96 96),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u107 Z1818 107),(R (R (R (R Z5380 u62 62) u84 84) u96 96) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2549 113),(R Z6238 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3823,Z7493,(R (R Z379 u16 16) u24 24)⟩,⟨Z1312,Z4985,Z1312,Z1312⟩,⟨Z1996,Z5569,Z1996,Z1996⟩,⟨(R u120 Z2772 120),Z6676,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z615 u92 92),Z4224,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u28 Z1430 28),(R Z5124 u78 78),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u43 Z2212 43),(R (R Z5723 u62 62) u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3015 43),Z6886,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,Z7146,(R u1 Z39 1)⟩,⟨(R u28 Z997 28),(R (R Z4755 u72 72) u78 78),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1610,Z5289,Z1610,Z1610⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5966 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z258,Z3656,(R Z7379 u16 16),Z258⟩,⟨Z1167,(R Z4888 u72 72),Z1167,Z1167⟩,⟨Z1870,(R (R (R Z5415 u62 62) u84 84) u126 126),Z1870,Z1870⟩,⟨(R u49 Z2590 49),Z6296,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z477,Z3881,Z7599,Z477⟩,⟨Z1338,(R Z5015 u96 96),Z1338,Z1338⟩,⟨Z2043,(R Z5610 u96 96),Z2043,Z2043⟩,⟨(R u120 Z2818 120),Z6755,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4362 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1493,(R (R Z5149 u78 78) u96 96),Z1493,Z1493⟩,⟨(R u107 Z2234 107),(R Z5755 u96 96),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u28 Z3067 28),(R Z6927 u16 16),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,Z7239,(R u65 Z71 65)⟩,⟨Z1070,(R (R Z4790 u72 72) u84 84),Z1070,Z1070⟩,⟨(R u64 Z1629 64),(R (R Z5317 u84 84) u96 96),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2492 49),(R Z6040 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3712,Z7408,(R (R Z297 u72 72) u78 78)⟩,⟨Z1188,(R (R (R Z4919 u62 62) u78 78) u126 126),Z1188,Z1188⟩,⟨Z1890,(R Z5470 u96 96),Z1890,Z1890⟩,⟨Z2652,Z6368,Z2652,Z2652⟩⟩,⟨⟨(R Z510 u78 78),Z4080,Z7730,(R Z510 u78 78)⟩,⟨Z1360,(R (R Z5056 u62 62) u126 126),Z1360,Z1360⟩,⟨(R Z2072 u56 56),(R Z5653 u96 96),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6784,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z775,Z4496,Z775,Z775⟩,⟨Z1515,(R Z5177 u78 78),Z1515,Z1515⟩,⟨(R u43 Z2250 43),(R Z5776 u96 96),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 Z3151 109),Z6953,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z158,Z3525,(R Z7305 u16 16),Z158⟩,⟨Z1104,(R Z4835 u72 72),Z1104,Z1104⟩,⟨Z1768,(R (R Z5353 u84 84) u96 96),Z1768,Z1768⟩,⟨(R u113 Z2516 113),(R Z6108 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z344,Z3765,Z7453,Z344⟩,⟨Z1283,(R Z4949 u84 84),Z1283,Z1283⟩,⟨Z1962,Z5521,Z1962,Z1962⟩,⟨(R u113 Z2708 113),Z6436,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z559,(R Z4142 u78 78),Z7789,Z559⟩,⟨(R u28 Z1414 28),(R Z5089 u78 78),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5686,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2971 u62 62),Z6849,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z883,(R (R (R Z4583 u62 62) u96 96) u126 126),Z883,Z883⟩,⟨(R Z1542 u62 62),Z5214,(R Z1542 u62 62),(R Z1542 u62 62)⟩,⟨(R u45 Z2306 45),Z5815,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3271 64),Z7010,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3376,Z7078,(R u65 Z26 65)⟩,⟨Z962,(R (R Z4733 u72 72) u78 78),Z962,Z962⟩,⟨Z1583,(R Z5268 u96 96),Z1583,Z1583⟩,⟨(R u109 Z2328 109),Z5854,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3613,(R Z7362 u16 16),(R u1 Z207 1)⟩,⟨Z1140,(R Z4870 u72 72),Z1140,Z1140⟩,⟨(R u107 Z1830 107),(R Z5385 u84 84),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2553 113),(R Z6252 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3842,Z7532,(R u65 Z434 65)⟩,⟨Z1316,(R Z4992 u96 96),Z1316,Z1316⟩,⟨Z2012,(R (R Z5579 u62 62) u126 126),Z2012,Z2012⟩,⟨Z2787,(R Z6715 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u45 Z628 45),Z4243,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u28 Z1434 28),(R Z5129 u78 78),(R u28 Z1434 28),(R u28 Z1434 28)⟩,⟨(R u43 Z2219 43),(R (R Z5730 u62 62) u126 126),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u107 Z3031 107),Z6897,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3451,(R Z7175 u16 16),(R u1 Z43 1)⟩,⟨(R u28 Z1004 28),(R (R Z4760 u72 72) u78 78),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1614,(R (R Z5296 u62 62) u126 126),Z1614,Z1614⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5988,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z267,Z3675,(R Z7388 u16 16),Z267⟩,⟨(R u88 Z1175 88),(R (R (R Z4901 u62 62) u72 72) u126 126),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1878,(R Z5421 u96 96),Z1878,Z1878⟩,⟨(R u113 Z2604 113),Z6314,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z484,(R (R Z3978 u72 72) u78 78),Z7603,Z484⟩,⟨Z1342,(R Z5020 u96 96),Z1342,Z1342⟩,⟨Z2048,(R (R Z5623 u62 62) u126 126),Z2048,Z2048⟩,⟨(R u120 Z2822 120),(R Z6766 u16 16),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4414 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1497,(R (R Z5154 u78 78) u96 96),Z1497,Z1497⟩,⟨(R u107 Z2238 107),(R Z5760 u96 96),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3099 u128 128),Z6932,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3495,Z7263,(R u1 Z100 1)⟩,⟨Z1083,(R (R Z4794 u72 72) u84 84),Z1083,Z1083⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5329 u84 84),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2499 49),Z6052,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z304,Z3721,Z7417,Z304⟩,⟨Z1194,Z4930,Z1194,Z1194⟩,⟨(R u109 Z1924 109),Z5481,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2660 120),Z6392,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u43 Z519 43),Z4088,Z7772,(R u43 Z519 43)⟩,⟨Z1371,(R Z5064 u78 78),Z1371,Z1371⟩,⟨Z2080,(R Z5663 u96 96),Z2080,Z2080⟩,⟨Z2893,Z6790,Z2893,Z2893⟩⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R Z4514 u96 96),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1519,(R (R (R Z5190 u62 62) u78 78) u126 126),Z1519,Z1519⟩,⟨(R u107 Z2270 107),(R Z5782 u96 96),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u64 Z3220 64),Z6965,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨Z162,Z3555,(R Z7313 u16 16),Z162⟩,⟨Z1114,(R (R (R Z4847 u62 62) u72 72) u126 126),Z1114,Z1114⟩,⟨Z1774,(R Z5362 u84 84),Z1774,Z1774⟩,⟨(R u113 Z2521 113),Z6120,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3794,Z7457,(R Z349 u72 72)⟩,⟨Z1292,(R (R Z4964 u62 62) u126 126),Z1292,Z1292⟩,⟨Z1982,Z5531,Z1982,Z1982⟩,⟨(R u113 Z2719 113),Z6504,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u28 Z581 28),(R (R Z4152 u78 78) u96 96),Z7798,(R u28 Z581 28)⟩,⟨(R u28 Z1418 28),(R Z5104 u78 78),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2155,(R (R Z5696 u62 62) u126 126),Z2155,Z2155⟩,⟨Z2982,Z6853,Z2982,Z2982⟩⟩,⟨⟨Z906,(R (R Z4644 u62 62) u126 126),Z906,Z906⟩,⟨(R (R Z1567 u96 96) u126 126),(R Z5225 u96 96),(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,⟨(R u45 Z2311 45),Z5825,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3318,Z7022,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3324,Z7031,(R u1 Z8 1)⟩,⟨(R Z930 u84 84),Z4698,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1572,Z5244,Z1572,Z1572⟩,⟨(R u109 Z2316 109),(R (R Z5835 u62 62) u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z182,Z3582,(R Z7323 u16 16),Z182⟩,⟨(R u88 Z1125 88),(R Z4856 u72 72),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1781,(R Z5372 u84 84),Z1781,Z1781⟩,⟨(R u49 Z2526 49),Z6160,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z357,Z3811,Z7475,Z357⟩,⟨Z1305,Z4972,Z1305,Z1305⟩,⟨Z1989,(R Z5542 u96 96),Z1989,Z1989⟩,⟨Z2734,Z6586,Z2734,Z2734⟩⟩,⟨⟨Z602,(R (R (R Z4183 u62 62) u78 78) u126 126),Z602,Z602⟩,⟨(R u28 Z1423 28),(R (R (R Z5113 u62 62) u78 78) u126 126),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨Z2200,(R Z5708 u96 96),Z2200,Z2200⟩,⟨(R Z2993 u126 126),Z6863,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3392,Z7126,(R u65 Z31 65)⟩,⟨(R Z984 u84 84),(R Z4745 u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1588,(R Z5274 u96 96),Z1588,Z1588⟩,⟨(R u45 Z2336 45),Z5867,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3637,(R Z7367 u16 16),(R u65 Z231 65)⟩,⟨Z1160,(R Z4876 u72 72),Z1160,Z1160⟩,⟨Z1853,(R (R (R Z5395 u62 62) u84 84) u126 126),Z1853,Z1853⟩,⟨(R u113 Z2558 113),(R Z6270 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z455,Z3849,Z7542,Z455⟩,⟨(R u28 Z1321 28),(R Z5002 u96 96),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2022,(R (R Z5596 u62 62) u126 126),Z2022,Z2022⟩,⟨(R Z2809 u56 56),Z6725,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4274 u84 84) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1466,(R (R (R Z5136 u62 62) u78 78) u126 126),Z1466,Z1466⟩,⟨(R u107 Z2226 107),(R (R Z5741 u62 62) u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3042 107),(R Z6918 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3458,(R Z7182 u16 16),(R u65 Z64 65)⟩,⟨Z1045,(R (R Z4774 u72 72) u96 96),Z1045,Z1045⟩,⟨(R Z1619 u96 96),(R (R Z5310 u62 62) u126 126),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R Z2482 u128 128),Z6006,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z272,Z3683,Z7398,Z272⟩,⟨(R u88 Z1180 88),(R Z4908 u78 78),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1883,Z5435,Z1883,Z1883⟩,⟨(R u113 Z2617 113),Z6336,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z499,(R (R (R Z4042 u62 62) u72 72) u126 126),Z7697,Z499⟩,⟨Z1353,Z5033,Z1353,Z1353⟩,⟨Z2054,(R (R Z5636 u62 62) u126 126),Z2054,Z2054⟩,⟨Z2831,(R Z6774 u16 16),Z2831,Z2831⟩⟩,⟨⟨Z752,(R (R Z4464 u62 62) u126 126),Z752,Z752⟩,⟨Z1505,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1505,Z1505⟩,⟨(R u43 Z2243 43),(R Z5767 u96 96),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3104 u92 92) u128 128),Z6940,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3503,(R Z7298 u16 16),(R u65 Z125 65)⟩,⟨Z1093,(R (R (R Z4811 u62 62) u72 72) u126 126),Z1093,Z1093⟩,⟨Z1742,(R (R (R Z5338 u62 62) u84 84) u126 126),Z1742,Z1742⟩,⟨(R u113 Z2508 113),Z6072,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z320,Z3756,Z7435,Z320⟩,⟨Z1255,(R Z4940 u84 84),Z1255,Z1255⟩,⟨Z1939,Z5500,Z1939,Z1939⟩,⟨(R u120 Z2671 120),Z6420,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u107 Z547 107),Z4104,Z7779,(R u107 Z547 107)⟩,⟨Z1404,(R (R (R Z5078 u78 78) u84 84) u96 96),Z1404,Z1404⟩,⟨(R u120 Z2089 120),(R Z5669 u96 96),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u113 Z2937 113),Z6803,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4560 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1527,(R Z5197 u84 84),Z1527,Z1527⟩,⟨(R u107 Z2275 107),Z5796,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3255,Z7001,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,(R Z7055 u16 16),(R u65 Z19 65)⟩,⟨Z934,Z4708,Z934,Z934⟩,⟨Z1576,Z5255,Z1576,Z1576⟩,⟨(R u109 Z2321 109),(R (R Z5841 u62 62) u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3595,(R Z7328 u16 16),(R Z191 u84 84)⟩,⟨(R u88 Z1132 88),(R (R Z4860 u72 72) u96 96),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u43 Z1793 43),(R (R Z5376 u84 84) u96 96),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2530 49),Z6220,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3818,Z7481,(R Z375 u16 16)⟩,⟨(R u28 Z1309 28),(R Z4981 u96 96),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z1993,(R Z5548 u96 96),Z1993,Z1993⟩,⟨(R Z2759 u62 62),Z6616,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z612 u92 92),Z4208,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u28 Z1427 28),(R (R Z5117 u78 78) u96 96),(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨Z2204,(R (R (R Z5715 u62 62) u96 96) u126 126),Z2204,Z2204⟩,⟨(R Z2998 u126 126),Z6872,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3399,Z7140,(R u1 Z36 1)⟩,⟨(R u28 Z991 28),(R (R Z4751 u72 72) u78 78),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1592,(R (R Z5283 u62 62) u126 126),Z1592,Z1592⟩,⟨(R u109 Z2360 109),Z5953,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3652,(R Z7375 u16 16),(R u65 Z239 65)⟩,⟨Z1164,(R Z4882 u72 72),Z1164,Z1164⟩,⟨Z1862,(R Z5405 u84 84),Z1862,Z1862⟩,⟨(R u49 Z2579 49),(R Z6280 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z471,Z3868,Z7586,Z471⟩,⟨Z1325,(R Z5012 u96 96),Z1325,Z1325⟩,⟨Z2035,(R (R Z5606 u62 62) u126 126),Z2035,Z2035⟩,⟨(R u120 Z2815 120),Z6739,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4308 u62 62) u84 84) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1477,(R (R (R Z5146 u62 62) u78 78) u126 126),Z1477,Z1477⟩,⟨(R u107 Z2230 107),(R (R Z5752 u62 62) u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3052,(R Z6924 u16 16),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3464,Z7191,(R u65 Z68 65)⟩,⟨Z1065,(R (R Z4785 u72 72) u84 84),Z1065,Z1065⟩,⟨(R Z1623 u96 96),(R Z5314 u84 84),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R Z2486 u128 128),Z6032,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3707,Z7405,(R (R Z294 u72 72) u78 78)⟩,⟨(R u88 Z1184 88),(R Z4913 u78 78),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1887,(R (R Z5452 u62 62) u126 126),Z1887,Z1887⟩,⟨(R Z2649 u56 56),Z6350,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R Z506 u78 78),Z4056,Z7721,(R Z506 u78 78)⟩,⟨(R Z1357 u92 92),(R (R Z5045 u62 62) u126 126),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2062,(R (R Z5645 u62 62) u126 126),Z2062,Z2062⟩,⟨(R u120 Z2872 120),Z6779,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z772,Z4484,Z772,Z772⟩,⟨Z1510,(R Z5171 u78 78),Z1510,Z1510⟩,⟨(R u43 Z2247 43),(R (R (R Z5772 u62 62) u96 96) u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3145 109),Z6944,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3521,(R Z7302 u16 16),(R u65 Z130 65)⟩,⟨Z1101,(R Z4823 u72 72),Z1101,Z1101⟩,⟨Z1754,(R Z5349 u84 84),Z1754,Z1754⟩,⟨(R u113 Z2512 113),Z6088,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z340,Z3761,Z7440,Z340⟩,⟨Z1278,(R Z4944 u84 84),Z1278,Z1278⟩,⟨Z1955,(R (R Z5508 u62 62) u126 126),Z1955,Z1955⟩,⟨(R u49 Z2688 49),Z6430,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4122 u78 78),Z7785,(R u107 Z556 107)⟩,⟨(R Z1410 u92 92),(R (R (R (R Z5086 u62 62) u78 78) u84 84) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5679,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2962,Z6833,Z2962,Z2962⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4572 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1536,(R (R (R Z5206 u62 62) u84 84) u126 126),Z1536,Z1536⟩,⟨(R u45 Z2299 45),Z5806,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3262 u128 128),Z7005,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,(R Z7064 u16 16),(R u65 Z23 65)⟩,⟨Z958,(R (R Z4724 u62 62) u126 126),Z958,Z958⟩,⟨Z1580,Z5265,Z1580,Z1580⟩,⟨(R u109 Z2325 109),(R (R Z5850 u62 62) u126 126),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3602,(R Z7346 u16 16),(R u1 Z195 1)⟩,⟨(R u88 Z1136 88),(R (R (R (R Z4866 u62 62) u72 72) u96 96) u126 126),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u107 Z1819 107),(R (R Z5381 u84 84) u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2550 113),(R Z6240 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z406,Z3824,Z7513,Z406⟩,⟨Z1313,Z4986,Z1313,Z1313⟩,⟨Z2000,(R (R Z5570 u62 62) u126 126),Z2000,Z2000⟩,⟨(R u120 Z2773 120),Z6680,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z616 u92 92),Z4232,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u28 Z1431 28),(R (R (R Z5125 u62 62) u78 78) u126 126),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u43 Z2214 43),Z5724,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3016 43),Z6888,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3418,Z7159,(R u1 Z40 1)⟩,⟨(R u28 Z998 28),(R (R Z4756 u72 72) u78 78),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1611,(R (R Z5290 u62 62) u126 126),Z1611,Z1611⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5968 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z261,Z3670,(R Z7381 u16 16),Z261⟩,⟨Z1168,(R (R (R Z4892 u62 62) u72 72) u126 126),Z1168,Z1168⟩,⟨Z1873,(R Z5416 u84 84),Z1873,Z1873⟩,⟨(R u49 Z2591 49),Z6298,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z478,Z3884,Z7600,Z478⟩,⟨Z1339,(R Z5016 u96 96),Z1339,Z1339⟩,⟨Z2044,(R Z5611 u96 96),Z2044,Z2044⟩,⟨(R u120 Z2819 120),Z6758,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z696,(R (R Z4364 u62 62) u126 126),Z696,Z696⟩,⟨Z1494,(R (R Z5150 u78 78) u96 96),Z1494,Z1494⟩,⟨(R u107 Z2235 107),(R Z5756 u96 96),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u64 (R u28 Z3070 28) 64),(R Z6928 u16 16),(R u64 (R u28 Z3070 28) 64),(R u64 (R u28 Z3070 28) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3489,Z7246,Z88⟩,⟨Z1076,(R (R Z4791 u72 72) u84 84),Z1076,Z1076⟩,⟨(R u64 (R u28 Z1632 28) 64),(R Z5319 u84 84),(R u64 (R u28 Z1632 28) 64),(R u64 (R u28 Z1632 28) 64)⟩,⟨(R u49 Z2493 49),Z6044,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3715,Z7412,(R Z298 u78 78)⟩,⟨Z1190,Z4923,Z1190,Z1190⟩,⟨(R u45 Z1892 45),(R (R (R Z5471 u62 62) u96 96) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2653 u56 56),Z6372,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4082 u96 96),Z7769,(R Z511 u78 78)⟩,⟨(R u28 Z1361 28),(R (R Z5057 u78 78) u84 84),(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨Z2076,Z5660,Z2076,Z2076⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6787,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z776,(R (R Z4506 u62 62) u126 126),Z776,Z776⟩,⟨Z1516,(R Z5180 u78 78),Z1516,Z1516⟩,⟨(R u43 Z2251 43),(R (R (R Z5777 u62 62) u96 96) u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3153 u126 126),Z6955,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨Z159,Z3540,(R Z7307 u16 16),Z159⟩,⟨Z1105,(R (R (R Z4836 u62 62) u72 72) u126 126),Z1105,Z1105⟩,⟨Z1769,(R Z5356 u84 84),Z1769,Z1769⟩,⟨(R u113 Z2517 113),Z6112,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z346,Z3767,Z7454,Z346⟩,⟨Z1284,(R (R (R Z4950 u62 62) u84 84) u126 126),Z1284,Z1284⟩,⟨Z1964,(R Z5522 u96 96),Z1964,Z1964⟩,⟨(R u113 Z2712 113),Z6438,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z565,(R Z4143 u78 78),Z7791,Z565⟩,⟨(R u28 Z1415 28),(R Z5094 u78 78),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5690,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2972 u62 62),Z6850,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨Z895,(R (R (R Z4584 u62 62) u96 96) u126 126),Z895,Z895⟩,⟨(R Z1545 u62 62),(R (R Z5220 u62 62) u126 126),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R u45 Z2308 45),(R (R Z5816 u62 62) u126 126),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u64 Z3274 64),Z7011,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3378,Z7086,(R u65 Z27 65)⟩,⟨Z979,(R Z4737 u72 72),Z979,Z979⟩,⟨Z1584,(R Z5269 u96 96),Z1584,Z1584⟩,⟨(R u45 Z2330 45),(R (R Z5855 u62 62) u126 126),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3620,(R Z7363 u16 16),(R u65 Z221 65)⟩,⟨Z1141,(R Z4871 u72 72),Z1141,Z1141⟩,⟨Z1833,(R Z5387 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2554 113),(R Z6258 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3843,Z7533,(R u65 Z437 65)⟩,⟨Z1317,Z4997,Z1317,Z1317⟩,⟨Z2017,(R (R Z5584 u62 62) u126 126),Z2017,Z2017⟩,⟨Z2801,Z6716,Z2801,Z2801⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4246 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u28 Z1435 28),(R Z5130 u78 78),(R u28 Z1435 28),(R u28 Z1435 28)⟩,⟨(R u43 Z2222 43),Z5731,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3033 107),(R Z6901 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3452,(R Z7177 u16 16),(R u1 Z44 1)⟩,⟨Z1005,(R (R Z4761 u72 72) u78 78),Z1005,Z1005⟩,⟨Z1615,Z5297,Z1615,Z1615⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5994,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z268,Z3677,(R Z7390 u16 16),Z268⟩,⟨(R u88 Z1176 88),(R Z4902 u72 72),(R u88 Z1176 88),(R u88 Z1176 88)⟩,⟨Z1879,Z5423,Z1879,Z1879⟩,⟨(R u113 Z2605 113),Z6316,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z485,(R (R Z3980 u72 72) u78 78),Z7608,Z485⟩,⟨Z1343,Z5023,Z1343,Z1343⟩,⟨Z2049,Z5629,Z2049,Z2049⟩,⟨(R u120 Z2823 120),(R Z6768 u16 16),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4416 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1498,(R (R (R (R Z5155 u62 62) u78 78) u96 96) u126 126),Z1498,Z1498⟩,⟨(R u107 Z2239 107),(R Z5761 u96 96),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3100 u92 92) u128 128),Z6933,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3496,Z7272,(R u65 Z115 65)⟩,⟨Z1088,(R (R Z4796 u72 72) u84 84),Z1088,Z1088⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5330 u84 84) u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2500 49),Z6060,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z307,Z3724,Z7418,Z307⟩,⟨Z1200,(R (R Z4935 u62 62) u126 126),Z1200,Z1200⟩,⟨(R u109 Z1925 109),(R (R Z5486 u62 62) u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2662,Z6406,Z2662,Z2662⟩⟩,⟨⟨(R u43 Z522 43),Z4090,Z7773,(R u43 Z522 43)⟩,⟨Z1397,(R Z5067 u78 78),Z1397,Z1397⟩,⟨(R u120 Z2081 120),(R Z5664 u96 96),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u49 Z2902 49),Z6797,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),(R Z4516 u96 96),(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,⟨Z1520,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1520,Z1520⟩,⟨(R u107 Z2271 107),(R (R (R Z5786 u62 62) u96 96) u126 126),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3237,Z6966,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z163,Z3557,(R Z7315 u16 16),Z163⟩,⟨Z1115,(R Z4848 u72 72),Z1115,Z1115⟩,⟨Z1775,(R (R Z5363 u84 84) u96 96),Z1775,Z1775⟩,⟨Z2522,Z6134,Z2522,Z2522⟩⟩,⟨⟨(R Z350 u72 72),Z3795,Z7458,(R Z350 u72 72)⟩,⟨Z1293,Z4966,Z1293,Z1293⟩,⟨Z1984,(R Z5532 u96 96),Z1984,Z1984⟩,⟨(R u113 Z2720 113),Z6516,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4154 u78 78),Z7803,(R Z587 u16 16)⟩,⟨(R u28 Z1419 28),(R (R Z5105 u78 78) u96 96),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨Z2175,(R (R Z5700 u62 62) u126 126),Z2175,Z2175⟩,⟨Z2986,Z6854,Z2986,Z2986⟩⟩,⟨⟨Z907,(R (R Z4666 u62 62) u126 126),Z907,Z907⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R Z5233 u62 62) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u45 Z2312 45),(R (R Z5826 u62 62) u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3319,Z7023,Z3319,Z3319⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35005 ok35005)
