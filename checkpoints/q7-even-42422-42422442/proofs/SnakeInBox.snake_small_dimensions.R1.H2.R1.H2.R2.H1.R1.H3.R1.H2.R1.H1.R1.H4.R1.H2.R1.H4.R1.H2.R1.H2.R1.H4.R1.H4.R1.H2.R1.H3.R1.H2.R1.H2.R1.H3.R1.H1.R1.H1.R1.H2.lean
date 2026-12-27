import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s40985 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443662515) (lf 8707709954294892953608) (lf 57349)) (node (lf 119307817394313) (lf 3424633) (lf 8560145031993947045938) (lf 119307817394313)) (node (lf 16577454263) (lf 819741997224149020) (lf 16577454263) (lf 16577454263)) (node (lf 44535388905489) (lf 9371810776238875213870) (lf 44535388905489) (lf 44535388905489))) (node (node (lf 40134926016521) (lf 8523817057) (lf 8781496932788888633356) (lf 40134926016521)) (node (lf 1315079681447624708) (lf 100066497314868) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 35738356244511) (lf 12885426204) (lf 35738356244511) (lf 35738356244511)) (node (lf 9076798002143725928598) (lf 9371900852629469298742) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 112159850864772) (lf 3326245) (lf 8707709960891962720276) (lf 112159850864772)) (node (lf 7315234859) (lf 711647908914774032) (lf 7315234859) (lf 7315234859)) (node (lf 55531042086981) (lf 9371783745845017919518) (lf 55531042086981) (lf 55531042086981)) (node (lf 1826975) (lf 1008922872817385556) (lf 1826975) (lf 1826975))) (node (node (lf 6493974569610265067656) (lf 3391821) (lf 6567806593440074252326) (lf 6493974569610265067656)) (node (lf 35737416622121) (lf 6715326495137909162008) (lf 35737416622121) (lf 35737416622121)) (node (lf 5302214667) (lf 102258474123308) (lf 5302214667) (lf 5302214667)) (node (lf 15503777959) (lf 1098994318964588586) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 1204359) (lf 2023543) (lf 720657313635139596) (lf 1204359)) (node (lf 33537050976269) (lf 9664225296) (lf 8707800054874742849596) (lf 33537050976269)) (node (lf 34638710399027) (lf 1144006672784883740) (lf 34638710399027) (lf 34638710399027)) (node (lf 1008921229322190992) (lf 918834384642424884) (lf 1008921229322190992) (lf 1008921229322190992))) (node (node (lf 110511187435657) (lf 3547567) (lf 6567806580245934718990) (lf 110511187435657)) (node (lf 127005875364007) (lf 864793393975787578) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823216672799) (lf 1144030862041055260) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101272217) (lf 927843785873408058) (lf 15101272217) (lf 15101272217))) (node (node (lf 96217938927759) (lf 3162419) (lf 1098969579281874982) (lf 96217938927759)) (node (lf 26941189349391) (lf 7527055287578597376016) (lf 26941189349391) (lf 26941189349391)) (node (lf 1630279) (lf 123155906297886) (lf 1630279) (lf 1630279)) (node (lf 942183) (lf 1004417075240370184) (lf 942183) (lf 942183))) (node (node (lf 29138736029715) (lf 3490133) (lf 9002812839971183280166) (lf 29138736029715)) (node (lf 106114751733905) (lf 783709901536215064) (lf 106114751733905) (lf 106114751733905)) (node (lf 114912724082885) (lf 1144014369366392876) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742763) (lf 1071979319478042684) (lf 7315742763) (lf 7315742763)))) (node (node (node (lf 4630618117) (lf 2089211) (lf 1071944681640542220) (lf 4630618117)) (node (lf 87421577519247) (lf 123156241842204) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399583387) (lf 11677319196) (lf 103916399583387) (lf 103916399583387)) (node (lf 134704738771093) (lf 1144024264971190324) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 80396297311661228071944203) (lf 3375377) (lf 801728704534691860) (lf 80396297311661228071944203)) (node (lf 57727649128457) (lf 1144026468625399884) (lf 57727649128457) (lf 57727649128457)) (node (lf 105015911243935) (lf 819741997224263710) (lf 105015911243935) (lf 105015911243935)) (node (lf 2056413) (lf 113262583201856) (lf 2056413) (lf 2056413))) (node (node (lf 44531361898509) (lf 3359035) (lf 1062946279820984368) (lf 44531361898509)) (node (lf 61026049777679) (lf 7527109330774125920272) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535120437257) (lf 1144006672784982056) (lf 44535120437257) (lf 44535120437257)) (node (lf 8929278100447367282850) (lf 116009886548010) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1237015) (lf 3473761) (lf 7010564482205951082538) (lf 1237015)) (node (lf 102816619585683) (lf 7379535382582227583000) (lf 102816619585683) (lf 102816619585683)) (node (lf 8707854109071898132676) (lf 1144027563506122796) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1639370194860933196) (lf 792721504474628104) (lf 1639370194860933196) (lf 1639370194860933196)))) (node (node (node (lf 79187223900077411688054791) (lf 137455329968348) (lf 6936768482219049484300) (lf 79187223900077411688054791)) (node (lf 123708011454617) (lf 123156241842220) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738222026781) (lf 954863182198259740) (lf 35738222026781) (lf 35738222026781)) (node (lf 974871) (lf 7822257256844736544822) (lf 974871) (lf 974871))) (node (node (lf 24740957921293) (lf 3391773) (lf 8707628896098669903892) (lf 24740957921293)) (node (lf 10994736881380318609451) (lf 684626311687372816) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 106115691421873) (lf 10603626526) (lf 106115691421873) (lf 106115691421873)) (node (lf 6241820749) (lf 13422755912) (lf 6241820749) (lf 6241820749))) (node (node (lf 114908697059469) (lf 3440961) (lf 1098981673909780540) (lf 114908697059469)) (node (lf 131404458746027) (lf 113259361976336) (lf 131404458746027) (lf 131404458746027)) (node (lf 119310502109321) (lf 113260972589096) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676933) (lf 130856044986478) (lf 15906676933) (lf 15906676933))) (node (node (lf 1253401) (lf 3244397) (lf 9002812845468741419056) (lf 1253401)) (node (lf 64325524299797) (lf 112160387203096) (lf 64325524299797) (lf 64325524299797)) (node (lf 131405666967695) (lf 11677368366) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503584176538449985582) (lf 8560054936911655288840) (lf 13503584176538449985582) (lf 13503584176538449985582))))) (node (node (node (node (lf 90119) (lf 9224480056519836713138) (lf 8560145008904202862600) (lf 90119)) (node (lf 1269787) (lf 3539321) (lf 8560226096787239862322) (lf 1269787)) (node (lf 9076653868811560468630) (lf 927828389891653660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 114912858317001) (lf 113261375242286) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 79791760605869319544422404) (lf 3162371) (lf 720657313769357326) (lf 79791760605869319544422404)) (node (lf 1315106070263595012) (lf 1335348) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 69823350956087) (lf 13422362652) (lf 69823350956087) (lf 69823350956087)) (node (lf 8120901717) (lf 12214796342) (lf 8120901717) (lf 8120901717))) (node (node (lf 43432789811215) (lf 3260711) (lf 8560226080294565445652) (lf 43432789811215)) (node (lf 4094042157) (lf 7822176171160722800656) (lf 4094042157) (lf 4094042157)) (node (lf 97926681115943859833552900) (lf 7822284265248361283614) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123709890896033) (lf 1144030862041350228) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 7674638256168252850312) (lf 3539277) (lf 8707628905994274553894) (lf 7674638256168252850312)) (node (lf 26941055115281) (lf 8264852997332330070040) (lf 26941055115281) (lf 26941055115281)) (node (lf 15772278987) (lf 123151745187884) (lf 15772278987) (lf 15772278987)) (node (lf 13282196222757368004648) (lf 1004407182319927344) (lf 13282196222757368004648) (lf 13282196222757368004648)))) (node (node (node (lf 1335435) (lf 8523800631) (lf 6936642381429482881036) (lf 1335435)) (node (lf 10478164998020038606860) (lf 783715955561054232) (lf 8781695117560772362300) (lf 10478164998020038606860)) (node (lf 34638576050203) (lf 109955994976284) (lf 34638576050203) (lf 34638576050203)) (node (lf 942163) (lf 864793387331960884) (lf 942163) (lf 942163))) (node (node (lf 7379382255801213173892) (lf 3293449) (lf 6936768483318561112078) (lf 7379382255801213173892)) (node (lf 8486322021408760414342) (lf 13087752250) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115691405495) (lf 983068) (lf 106115691405495) (lf 106115691405495)) (node (lf 761931) (lf 9371900854828492554298) (lf 761931) (lf 761931))) (node (node (lf 113810124955787) (lf 3309875) (lf 855777398426681386) (lf 113810124955787)) (node (lf 61026184060967) (lf 819734300642934800) (lf 61026184060967) (lf 61026184060967)) (node (lf 13490512007) (lf 139648580960286) (lf 13490512007) (lf 13490512007)) (node (lf 1925349) (lf 950362884863918092) (lf 1925349) (lf 1925349))) (node (node (lf 46732801155093) (lf 3424599) (lf 8560136018197622521894) (lf 46732801155093)) (node (lf 105564995960976) (lf 783709906099617816) (lf 105564995960976) (lf 105564995960976)) (node (lf 112713566560397) (lf 12482723884) (lf 112713566560397) (lf 112713566560397)) (node (lf 7181262891) (lf 6493884492663606050824) (lf 7181262891) (lf 7181262891)))) (node (node (node (lf 9463472261) (lf 17114816755) (lf 8707610877302113878028) (lf 9463472261)) (node (lf 8191210140627843104918) (lf 139651063988252) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911211163) (lf 102258474123292) (lf 105015911211163) (lf 105015911211163)) (node (lf 9003002018649834406084) (lf 113257751363636) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 13624254603) (lf 3522833) (lf 936836693356052500) (lf 13624254603)) (node (lf 11342766217) (lf 1144030866671910996) (lf 11342766217) (lf 11342766217)) (node (lf 140200551833775) (lf 10603560990) (lf 140200551833775) (lf 140200551833775)) (node (lf 1826971) (lf 954868682172563520) (lf 1826971) (lf 1826971))) (node (node (lf 26939175837705) (lf 3522875) (lf 855781796473192498) (lf 26939175837705)) (node (lf 97318524510351) (lf 7600923328666862616592) (lf 97318524510351) (lf 97318524510351)) (node (lf 99135754527527676485877828) (lf 102265856147496) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047258181) (lf 116010423418930) (lf 7047258181) (lf 7047258181))) (node (node (lf 3691192343) (lf 3162467) (lf 7231970447087142141994) (lf 3691192343)) (node (lf 1089973376620322978) (lf 102264782405656) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8707854107422429315212) (lf 15033172012) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1639370194458083372) (lf 1044923083607834632) (lf 1639370194458083372) (lf 1639370194458083372)))) (node (node (node (lf 10134610055) (lf 1126034063100707004) (lf 8707655913298387664908) (lf 10134610055)) (node (lf 1008911880453079192) (lf 10939727916) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 35738221977645) (lf 1144014369366392860) (lf 35738221977645) (lf 35738221977645)) (node (lf 1777863) (lf 9371783759039157452854) (lf 1777863) (lf 1777863))) (node (node (lf 42334217805837) (lf 3522845) (lf 7010555462912068419604) (lf 42334217805837)) (node (lf 129205167055019) (lf 684626316250775568) (lf 129205167055019) (lf 129205167055019)) (node (lf 106115691323553) (lf 7084369466302363254814) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101305037) (lf 116561923440716) (lf 15101305037) (lf 15101305037))) (node (node (lf 114909770817679) (lf 3547567) (lf 1098982773421408318) (lf 114909770817679)) (node (lf 131403384938639) (lf 9664659472) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035209) (lf 1008898683561574440) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274535) (lf 1004399485067329574) (lf 7047274535) (lf 7047274535))) (node (node (lf 10330573011789929414664) (lf 3211631) (lf 8560136023695180660784) (lf 10330573011789929414664)) (node (lf 34638307680295) (lf 116558433779736) (lf 34638307680295) (lf 34638307680295)) (node (lf 8191291231262545068174) (lf 8264961095818015064110) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 131407411798191) (lf 7010555456314998652936) (lf 131407411798191) (lf 131407411798191))))) (node (node (node (node (lf 548883) (lf 66528306045013) (lf 8707800026287440527368) (lf 548883)) (node (lf 3959660571) (lf 3359103) (lf 8560145037491505184828) (lf 3959660571)) (node (lf 12953395353) (lf 86869471903772) (lf 12953395353) (lf 12953395353)) (node (lf 114912858284177) (lf 9371900848231422787630) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 92918464454791) (lf 3252619) (lf 801728704132038670) (lf 92918464454791)) (node (lf 10846928735012546469894) (lf 139651063988276) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 34638576148527) (lf 112158239719452) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510288921) (lf 105565599039546) (lf 6510288921) (lf 6510288921))) (node (node (lf 81604190059559036492267526) (lf 3195179) (lf 801732003874881574) (lf 81604190059559036492267526)) (node (lf 59927477755949) (lf 819734300642869264) (lf 59927477755949) (lf 59927477755949)) (node (lf 117111478853765) (lf 9371810767442782191646) (lf 117111478853765) (lf 117111478853765)) (node (lf 1013431976714764448) (lf 17046683768) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 10134659219) (lf 3457359) (lf 7010555472807673069606) (lf 10134659219)) (node (lf 11215908654132681343016) (lf 756688303771942936) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 59928820162629) (lf 837769590141796396) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108541542600) (lf 1004417078730031164) (lf 128108541542600) (lf 128108541542600)))) (node (node (node (lf 7158066364012550996100) (lf 17114783927) (lf 9002677717688710758412) (lf 7158066364012550996100)) (node (lf 10551960965571011592206) (lf 89620399194136) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 94905178124558541550600218) (lf 8053424156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728659) (lf 1144016568389681204) (lf 1728659) (lf 1728659))) (node (node (lf 7379454317793767399556) (lf 3195149) (lf 7231970431693979353102) (lf 7379454317793767399556)) (node (lf 2751782921) (lf 1008913531800387648) (lf 2751782921) (lf 2751782921)) (node (lf 106115691372703) (lf 756691602306826270) (lf 106115691372703) (lf 106115691372703)) (node (lf 679963) (lf 12483231802) (lf 679963) (lf 679963))) (node (node (lf 7600770206283894702214) (lf 3424565) (lf 1062942981286101034) (lf 7600770206283894702214)) (node (lf 34637770743847) (lf 1143993478645448720) (lf 34637770743847) (lf 34637770743847)) (node (lf 8486430125394151096454) (lf 6862972514117985091624) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925351) (lf 1004406080526581774) (lf 1925351) (lf 1925351))) (node (node (lf 83418980840616371454885892) (lf 3391835) (lf 6567833617236861780010) (lf 83418980840616371454885892)) (node (lf 32439284441139) (lf 1008889885857579032) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912724033677) (lf 1008916274136809516) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726059) (lf 6493893499862860808200) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 13221601413) (lf 16846250171) (lf 7010528436916257636364) (lf 13221601413)) (node (lf 88521357598865) (lf 92369915904040) (lf 88521357598865) (lf 88521357598865)) (node (lf 7010609527555859234970) (lf 113254932578332) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9003002017000365523092) (lf 1144030862041055284) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 11476885643) (lf 3293461) (lf 1098966279941685268) (lf 11476885643)) (node (lf 15637815465) (lf 123158389522528) (lf 15637815465) (lf 15637815465)) (node (lf 9371810785588751483038) (lf 6862972508620426952734) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 2056395) (lf 12885884992) (lf 2056395) (lf 2056395))) (node (node (lf 10035389073414974177288) (lf 3277117) (lf 1071954578587369522) (lf 10035389073414974177288)) (node (lf 131403519221927) (lf 7527172381168909221904) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912455614661) (lf 864783495485456424) (lf 114912455614661) (lf 114912455614661)) (node (lf 893029) (lf 104464342736958) (lf 893029) (lf 893029))) (node (node (lf 3691175943) (lf 3342691) (lf 8781496949281563050026) (lf 3691175943)) (node (lf 4094074931) (lf 7822284261949826400280) (lf 4094074931) (lf 4094074931)) (node (lf 44535523106831) (lf 17046683692) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 6494001586253917896712) (lf 1957999) (lf 1957999)))) (node (node (node (lf 13356032135) (lf 8523735103) (lf 8560090967907697573900) (lf 13356032135)) (node (lf 1368227) (lf 819750800632234030) (lf 1368227) (lf 1368227)) (node (lf 95507501207548606221221916) (lf 1008908577555300380) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 2023635) (lf 900819989085880374) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017453136196747268) (lf 3473695) (lf 9002803822876323872788) (lf 81000834017453136196747268)) (node (lf 1053944578863022218) (lf 79168327090192) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 869299194305052832) (lf 100066161770526) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1810637) (lf 139651667968076) (lf 1810637) (lf 1810637))) (node (node (lf 114908697043081) (lf 3260741) (lf 1098986071956291652) (lf 114908697043081)) (node (lf 8781442908838841073806) (lf 83566373601304) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8560226109437932765320) (lf 1144006672785539112) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040927463) (lf 1004399485335765034) (lf 16040927463) (lf 16040927463))) (node (node (lf 88520954929289) (lf 3482023) (lf 8707718983484380266544) (lf 88520954929289)) (node (lf 11437512784544503578646) (lf 1008889887468552216) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1712209) (lf 7084387489496965791790) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983758) (lf 8781442887394336833544) (lf 1144045712696983758) (lf 1144045712696983758))))) (node (node (node (node (lf 1204357) (lf 13724904574675183108148) (lf 6493893502061884063756) (lf 1204357)) (node (lf 12550660251) (lf 3539327) (lf 8560172059089269456956) (lf 12550660251)) (node (lf 12215189656) (lf 918826688060915740) (lf 12215189656) (lf 12215189656)) (node (lf 123709085556881) (lf 11677925422) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 92918464454789) (lf 3326211) (lf 1071944681774759950) (lf 92918464454789)) (node (lf 10847144912193109417990) (lf 13087719478) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 69823216705583) (lf 1144027563506122780) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101272277) (lf 9371846811632964010042) (lf 15101272277) (lf 15101272277))) (node (node (lf 113809185431691) (lf 3326251) (lf 936839992696242214) (lf 113809185431691)) (node (lf 7315234829) (lf 9664036880) (lf 7315234829) (lf 7315234829)) (node (lf 7822338331541218279556) (lf 8265096195010743402526) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 876645) (lf 1004399483054063624) (lf 876645) (lf 876645))) (node (node (lf 12013723795) (lf 3375445) (lf 7010564480006927826982) (lf 12013723795)) (node (lf 11215908654132547092496) (lf 1008889885857513496) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 100344237589254090412032012) (lf 954863182198259756) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108541313192) (lf 1062965523153518652) (lf 128108541313192) (lf 128108541313192)))) (node (node (node (lf 73733) (lf 8121131113) (lf 801728703997820940) (lf 73733)) (node (lf 86441664369572064459407374) (lf 10939105308) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 138001528627387) (lf 837765192095219740) (lf 138001528627387) (lf 138001528627387)) (node (lf 102762089264516544363790356) (lf 105561169854516) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 5033271307) (lf 3162383) (lf 8781496933888400261134) (lf 5033271307)) (node (lf 57727112241161) (lf 13423370312) (lf 57727112241161) (lf 57727112241161)) (node (lf 140200686117023) (lf 92369580261406) (lf 140200686117023) (lf 140200686117023)) (node (lf 104576584825608356753915930) (lf 7600977398250670227520) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7600842271574514024582) (lf 3408183) (lf 846773497706807344) (lf 7600842271574514024582)) (node (lf 61027123585067) (lf 100065222246416) (lf 61027123585067) (lf 61027123585067)) (node (lf 40136939708425) (lf 837761893560385576) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990891) (lf 1098994317488193556) (lf 1990891) (lf 1990891))) (node (node (lf 954846693886673028) (lf 3318163) (lf 8560081977201117233194) (lf 954846693886673028)) (node (lf 11289920815357227335731) (lf 8264961083723387158552) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 130306960629957) (lf 13690830892) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846250155) (lf 6493920521460625080328) (lf 16846250155) (lf 16846250155)))) (node (node (node (lf 1006706695) (lf 16443613405) (lf 8707628891700623392780) (lf 1006706695)) (node (lf 123705863954577) (lf 100066497314860) (lf 123705863954577) (lf 123705863954577)) (node (lf 9224227823600260169882) (lf 139646432870428) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 729111) (lf 983092) (lf 729111) (lf 729111))) (node (node (lf 24740957888523) (lf 3473689) (lf 9002758786880050085908) (lf 24740957888523)) (node (lf 1400875) (lf 1597560) (lf 1400875) (lf 1400875)) (node (lf 4362592317) (lf 783713204634501150) (lf 4362592317) (lf 4362592317)) (node (lf 1810525) (lf 927851482454802504) (lf 1810525) (lf 1810525))) (node (node (lf 10035389090457605734408) (lf 3277119) (lf 936852087324147772) (lf 10035389090457605734408)) (node (lf 105015105904807) (lf 9371846788543219826704) (lf 105015105904807) (lf 105015105904807)) (node (lf 128106595147913) (lf 900812292504485928) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 127554087092307) (lf 15906709733) (lf 15906709733))) (node (node (lf 12282175639) (lf 3309929) (lf 6936777509209513541680) (lf 12282175639)) (node (lf 7852171315) (lf 8265042148516679974936) (lf 7852171315) (lf 7852171315)) (node (lf 100949364644900102929465358) (lf 900815587817979950) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 61029808201775) (lf 6494019600652427411464) (lf 61029808201775) (lf 61029808201775)))) (node (node (node (lf 40133315338247) (lf 1148555360443547838) (lf 7231970430594467725324) (lf 40133315338247)) (node (lf 3020234757) (lf 11678277678) (lf 3020234757) (lf 3020234757)) (node (lf 12886450362) (lf 918839882200645660) (lf 12886450362) (lf 12886450362)) (node (lf 1826967) (lf 927841586850152502) (lf 1826967) (lf 1826967))) (node (node (lf 918813498284261508) (lf 3195173) (lf 9002812830075578630164) (lf 918813498284261508)) (node (lf 26941055131661) (lf 927820693310242832) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663171) (lf 7822257243650597011486) (lf 1663171) (lf 1663171)) (node (lf 778271) (lf 13825409102) (lf 778271) (lf 778271))) (node (node (lf 97317584773257) (lf 3408201) (lf 1071984265401319528) (lf 97317584773257)) (node (lf 1450033) (lf 1008889885857382424) (lf 1450033) (lf 1450033)) (node (lf 1663051) (lf 11677319212) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 950363986388828202) (lf 16577847527) (lf 16577847527))) (node (node (lf 10805780629) (lf 3342709) (lf 7674692309255023198258) (lf 10805780629)) (node (lf 12282388631) (lf 1143997876692516888) (lf 12282388631) (lf 12282388631)) (node (lf 53331750412361) (lf 9371783754641110941742) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144045712428351662) (lf 7010609499510527197192) (lf 1144045712428351662) (lf 1144045712428351662)))))) (node (node (node (node (node (lf 90117) (lf 16846348531) (lf 8781496930589865377800) (lf 90117)) (node (lf 14563942553) (lf 3449251) (lf 8707718984583891894322) (lf 14563942553)) (node (lf 12282290327) (lf 864777994168942620) (lf 12282290327) (lf 12282290327)) (node (lf 53331750395921) (lf 109962840309806) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 40134926082057) (lf 8523817025) (lf 9002857861673805905932) (lf 40134926082057)) (node (lf 1315106070263595048) (lf 107214597963828) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 69823350956091) (lf 105561169854492) (lf 69823350956091) (lf 69823350956091)) (node (lf 1777753) (lf 123157516910646) (lf 1777753) (lf 1777753))) (node (node (lf 1171471) (lf 3162407) (lf 9002857866071852417044) (lf 1171471)) (node (lf 33538124898317) (lf 7084261372214724771856) (lf 33538124898317) (lf 33538124898317)) (node (lf 46734412128261) (lf 7379562407478526738462) (lf 46734412128261) (lf 46734412128261)) (node (lf 1843297) (lf 9371954912317672259668) (lf 1843297) (lf 1843297))) (node (node (lf 7674566190327676371080) (lf 3440973) (lf 6936741474914936373286) (lf 7674566190327676371080)) (node (lf 26941189333009) (lf 6862900447727854010392) (lf 26941189333009) (lf 26941189333009)) (node (lf 13893214411) (lf 105557411659820) (lf 13893214411) (lf 13893214411)) (node (lf 1908841) (lf 950362887279837232) (lf 1908841) (lf 1908841)))) (node (node (node (lf 1335431) (lf 8523817079) (lf 6272559594774731063308) (lf 1335431)) (node (lf 10478020865789331144716) (lf 13087408144) (lf 8781587031169715273788) (lf 10478020865789331144716)) (node (lf 34638710399019) (lf 3490021404) (lf 34638710399019) (lf 34638710399019)) (node (lf 1008921229322158224) (lf 1008906378532012084) (lf 1008921229322158224) (lf 1008921229322158224))) (node (node (lf 110512261177481) (lf 3457287) (lf 6936741461720796839950) (lf 110512261177481)) (node (lf 6715398561535624495238) (lf 878307492936286266) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823216607263) (lf 15033171996) (lf 69823216607263) (lf 69823216607263)) (node (lf 14564270233) (lf 8265096210403906191418) (lf 14564270233) (lf 14564270233))) (node (node (lf 113810124972175) (lf 3195187) (lf 792727003643379754) (lf 113810124972175)) (node (lf 61026184060971) (lf 7600842263873569800208) (lf 61026184060971) (lf 61026184060971)) (node (lf 5302198343) (lf 1008893186003435550) (lf 5302198343) (lf 5302198343)) (node (lf 942187) (lf 950352989259120652) (lf 942187) (lf 942187))) (node (node (lf 46731190509587) (lf 3539285) (lf 7010609516003201613862) (lf 46731190509587)) (node (lf 864788446912512144) (lf 6715398552731947221016) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 130306155323595) (lf 918836583665713196) (lf 130306155323595) (lf 130306155323595)) (node (lf 8255299691) (lf 1044957721847988286) (lf 8255299691) (lf 8255299691)))) (node (node (node (lf 172037) (lf 2056435) (lf 1098966279404814348) (lf 172037)) (node (lf 105014032031887) (lf 123158389325852) (lf 105014032031887) (lf 105014032031887)) (node (lf 138001394393259) (lf 95665565057052) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510330671253) (lf 13690830900) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 9597722763) (lf 3408145) (lf 846764700808478740) (lf 9597722763)) (node (lf 11879653543) (lf 13826023502) (lf 11879653543) (lf 11879653543)) (node (lf 140200551866543) (lf 837756396002181150) (lf 140200551866543) (lf 140200551866543)) (node (lf 1810587) (lf 9371873836529263165504) (lf 1810587) (lf 1810587))) (node (node (lf 26939175854089) (lf 3391803) (lf 1071953479075741744) (lf 26939175854089)) (node (lf 61027123585039) (lf 102264245534736) (lf 61027123585039) (lf 61027123585039)) (node (lf 48933166948361) (lf 8264961092519480180776) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876069) (lf 122606956314666) (lf 1876069) (lf 1876069))) (node (node (lf 1677910035) (lf 3490145) (lf 8560090984400371990570) (lf 1677910035)) (node (lf 133603213631667) (lf 7527109335172172431384) (lf 133603213631667) (lf 133603213631667)) (node (lf 8117504253868195217548) (lf 1008922871206674476) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1639370194860933164) (lf 801728703729385480) (lf 1639370194860933164) (lf 1639370194860933164)))) (node (node (node (lf 9597689991) (lf 137455329968316) (lf 7010555458514021908492) (lf 9597689991)) (node (lf 123708011454609) (lf 123158389325868) (lf 123708011454609) (lf 123708011454609)) (node (lf 33539064504365) (lf 1008906378532012060) (lf 33539064504365) (lf 33539064504365)) (node (lf 103367511432038938879508502) (lf 8264979114614571089974) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 42333143965709) (lf 3440925) (lf 9002776801278559600660) (lf 42333143965709)) (node (lf 10994736874783114616842) (lf 7379382255796850196496) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 106115691421857) (lf 86869472083998) (lf 106115691421857) (lf 106115691421857)) (node (lf 6241820701) (lf 139651399532616) (lf 6241820701) (lf 6241820701))) (node (node (lf 88520417992841) (lf 3473729) (lf 936853186835775550) (lf 88520417992841)) (node (lf 131403384971407) (lf 116557896908816) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595131529) (lf 116559507521576) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 134154579869812) (lf 16443547845) (lf 16443547845))) (node (node (lf 1261021641035644936) (lf 3309933) (lf 7010609521500759752752) (lf 1261021641035644936)) (node (lf 7852171285) (lf 918817894920978456) (lf 7852171285) (lf 7852171285)) (node (lf 131405532717199) (lf 95665565106222) (lf 131405532717199) (lf 131405532717199)) (node (lf 13503584176538181550126) (lf 8707628889501600137224) (lf 13503584176538181550126) (lf 13503584176538181550126))))) (node (node (node (node (lf 155655) (lf 2007157) (lf 8781505937789120135176) (lf 155655)) (node (lf 2080612379) (lf 3187075) (lf 9002947954557074407474) (lf 2080612379)) (node (lf 12953510057) (lf 954849988058529820) (lf 12953510057) (lf 12953510057)) (node (lf 123709085573325) (lf 927837188803641390) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 79791760605869320014209030) (lf 3187075) (lf 747685508603494414) (lf 79791760605869320014209030)) (node (lf 1368103) (lf 1597492) (lf 1368103) (lf 1368103)) (node (lf 35738356146207) (lf 109959216431132) (lf 35738356146207) (lf 35738356146207)) (node (lf 5973385241) (lf 139650191573046) (lf 5973385241) (lf 5973385241))) (node (node (lf 43433863553039) (lf 3309863) (lf 9002947938064399990804) (lf 43433863553039)) (node (lf 3288702989) (lf 92368640737296) (lf 3288702989) (lf 3288702989)) (node (lf 117111747322053) (lf 8265006123018195828766) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709622460577) (lf 15033368672) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7674638256168252833928) (lf 3359055) (lf 9002776811174164250662) (lf 7674638256168252833928)) (node (lf 35737416605713) (lf 86871619387416) (lf 35737416605713) (lf 35737416605713)) (node (lf 13893197963) (lf 426028) (lf 13893197963) (lf 13893197963)) (node (lf 13282128667113555558440) (lf 1044957720908464176) (lf 13282128667113555558440) (lf 13282128667113555558440)))) (node (node (node (lf 1597579) (lf 17114783987) (lf 7231790286609372577804) (lf 1597579)) (node (lf 85837127663780156267462668) (lf 1008913529116033048) (lf 9003056046445689634876) (lf 85837127663780156267462668)) (node (lf 94902964506261946789871642) (lf 116553870049308) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1745107) (lf 1008908577555300404) (lf 1745107) (lf 1745107))) (node (node (lf 7379454313395251101828) (lf 3326217) (lf 7674638246268285353998) (lf 7379454313395251101828)) (node (lf 8486322024707295297670) (lf 102265521111098) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691405487) (lf 17046683676) (lf 106115691405487) (lf 106115691405487)) (node (lf 1007709) (lf 123157785346106) (lf 1007709) (lf 1007709))) (node (node (lf 96217938911367) (lf 3326259) (lf 882798996190953514) (lf 96217938911367)) (node (lf 34637904994319) (lf 918813493921480720) (lf 34637904994319) (lf 34637904994319)) (node (lf 15503843527) (lf 1144001175227400222) (lf 15503843527) (lf 15503843527)) (node (lf 1990885) (lf 1004406080392364044) (lf 1990885) (lf 1990885))) (node (node (lf 46732801187861) (lf 3473751) (lf 8707709970787567370278) (lf 46732801187861)) (node (lf 864788446912512144) (lf 864774695634239512) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 130305886871693) (lf 102262634922028) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960235) (lf 6936606350433440595976) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 10000343173) (lf 17114816747) (lf 6494019602851450667020) (lf 10000343173)) (node (lf 8191210140627843104910) (lf 89620801224734) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 138001528610987) (lf 105557411659804) (lf 138001528610987) (lf 138001528610987)) (node (lf 8117540287063797563540) (lf 1144027563506122804) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 10403045515) (lf 3195157) (lf 1044923084413141012) (lf 10403045515)) (node (lf 15637749927) (lf 15033720928) (lf 15637749927) (lf 15637749927)) (node (lf 140200551833759) (lf 86869472018462) (lf 140200551833759) (lf 140200551833759)) (node (lf 1728715) (lf 9371900858127027437632) (lf 1728715) (lf 1728715))) (node (node (lf 44531361882121) (lf 3178813) (lf 882803394237464626) (lf 44531361882121)) (node (lf 131403519221931) (lf 8265006115321614434320) (lf 131403519221931) (lf 131403519221931)) (node (lf 99135164195684672269221896) (lf 837761897721184296) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 860261) (lf 122607493185586) (lf 860261) (lf 860261))) (node (node (lf 3691175955) (lf 3195235) (lf 7674692304856976687146) (lf 3691175955)) (node (lf 1089971177395601554) (lf 837753101628162072) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8707854109071898083468) (lf 123153356161068) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726093) (lf 1062937482117349384) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 11208351879) (lf 134156258083004) (lf 9002803818478277361676) (lf 11208351879)) (node (lf 1008911880453079184) (lf 13087211564) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 35738221977629) (lf 864793387331960860) (lf 35738221977629) (lf 35738221977629)) (node (lf 2023641) (lf 8265006136212335362102) (lf 2023641) (lf 2023641))) (node (node (lf 80999653353768227677749252) (lf 3359007) (lf 7674638249566820237332) (lf 80999653353768227677749252)) (node (lf 837765199679471754) (lf 711647907975233552) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12953559217) (lf 7379517371482252951582) (lf 12953559217) (lf 12953559217)) (node (lf 1843421) (lf 123158993305676) (lf 1843421) (lf 1843421))) (node (node (lf 114910844559503) (lf 3178821) (lf 1044942876427747396) (lf 114910844559503)) (node (lf 131404458745999) (lf 139647641436176) (lf 131404458745999) (lf 131404458745999)) (node (lf 128107668906121) (lf 9371954888128416448552) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986864231) (lf 1004406082137194534) (lf 7986864231) (lf 7986864231))) (node (node (lf 1261056275853262856) (lf 3244399) (lf 8707709976285125509168) (lf 1261056275853262856)) (node (lf 65425170161703) (lf 954846691940007960) (lf 65425170161703) (lf 65425170161703)) (node (lf 8781650092566125297806) (lf 100067235512366) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773452495) (lf 7674638242969750470664) (lf 140203773452495) (lf 140203773452495))))) (node (node (node (node (lf 9518817189505810874372) (lf 66528305913909) (lf 8781587002582412951560) (lf 9518817189505810874372)) (node (lf 3959676955) (lf 3383707) (lf 8707718990081450033212) (lf 3959676955)) (node (lf 105565331456152) (lf 1144001175226662940) (lf 105565331456152) (lf 105565331456152)) (node (lf 123709085573265) (lf 123156980039726) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 110510650499207) (lf 3260675) (lf 846764700405825550) (lf 110510650499207)) (node (lf 10847144912193109426215) (lf 1008913531129298998) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 34638576148511) (lf 1144026463994478620) (lf 34638576148511) (lf 34638576148511)) (node (lf 8120901705) (lf 9371810782835944980538) (lf 8120901705) (lf 8120901705))) (node (node (lf 81605370723237347941498886) (lf 3244331) (lf 846768000148668454) (lf 81605370723237347941498886)) (node (lf 59926672416781) (lf 837748699420786704) (lf 59926672416781) (lf 59926672416781)) (node (lf 117111747289221) (lf 109961766567966) (lf 117111747289221) (lf 117111747289221)) (node (lf 1013431976714698912) (lf 116009215262728) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 10403094675) (lf 3539279) (lf 8560081975002093977638) (lf 10403094675)) (node (lf 11215841098488869093392) (lf 7822176175558769311768) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 44535388872717) (lf 900819985864507436) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108541542568) (lf 1044951124644003900) (lf 128108541542568) (lf 128108541542568)))) (node (node (node (lf 1089541) (lf 16577781943) (lf 747685508469276684) (lf 1089541)) (node (lf 10551960982613777399830) (lf 83570937323544) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105016045559987) (lf 139646432804892) (lf 105016045559987) (lf 105016045559987)) (node (lf 1744981) (lf 954868679756480564) (lf 1744981) (lf 1744981))) (node (node (lf 1138699) (lf 3244301) (lf 7674692289463813898254) (lf 1138699)) (node (lf 7046766631) (lf 12886237248) (lf 7046766631) (lf 7046766631)) (node (lf 140200686117047) (lf 7379454321087469649950) (lf 140200686117047) (lf 140200686117047)) (node (lf 1007691) (lf 139650460008506) (lf 1007691) (lf 1007691))) (node (node (lf 7600842263877932630150) (lf 3506485) (lf 1071950180540858410) (lf 7600842263877932630150)) (node (lf 25841409253391) (lf 7084369458605781860368) (lf 25841409253391) (lf 25841409253391)) (node (lf 1646665) (lf 95668786282536) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 116009215361044) (lf 1990887) (lf 1990887))) (node (node (lf 117108257235091) (lf 3473755) (lf 6936768498711723900970) (lf 117108257235091)) (node (lf 32439150206995) (lf 10200973336) (lf 32439150206995) (lf 32439150206995)) (node (lf 130306960662733) (lf 13422362668) (lf 130306960662733) (lf 130306960662733)) (node (lf 16846282987) (lf 6936615357632695353352) (lf 16846282987) (lf 16846282987)))) (node (node (node (lf 13221666949) (lf 16846332141) (lf 7231889365801174908940) (lf 13221666949)) (node (lf 106113677910169) (lf 107213658423336) (lf 106113677910169) (lf 106113677910169)) (node (lf 9224227824150620029098) (lf 123151745187868) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778329) (lf 15033172020) (lf 778329) (lf 778329))) (node (node (lf 13624500363) (lf 3375385) (lf 6567788569145960087572) (lf 13624500363)) (node (lf 128104984289417) (lf 1144037463741677664) (lf 128104984289417) (lf 128104984289417)) (node (lf 9371810785588483047582) (lf 7084333437505344225310) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1663131) (lf 139650862661696) (lf 1663131) (lf 1663131))) (node (node (lf 82209907429028706310520840) (lf 3162431) (lf 1098976176351641650) (lf 82209907429028706310520840)) (node (lf 105015240155279) (lf 7822320286348798918672) (lf 105015240155279) (lf 105015240155279)) (node (lf 128106595147973) (lf 9371810772940340330536) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564549) (lf 116011631378500) (lf 7852564549) (lf 7852564549))) (node (node (lf 10268893331) (lf 3178857) (lf 9002857878166480322602) (lf 10268893331)) (node (lf 33538661834773) (lf 105563317338136) (lf 33538661834773) (lf 33538661834773)) (node (lf 61028331806735) (lf 139646433427500) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438324303) (lf 6936723444023752441864) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 7305658333200028598407) (lf 115457101795695841518534718) (lf 8707664920497642422284) (lf 7305658333200028598407)) (node (lf 1400995) (lf 837765199141748782) (lf 1400995) (lf 1400995)) (node (lf 11658630518499585720364) (lf 12482723868) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1728663) (lf 112162400469046) (lf 1728663) (lf 1728663))) (node (node (lf 112709673787531) (lf 3490079) (lf 6936777493816350752788) (lf 112709673787531)) (node (lf 8633913991695749628042) (lf 819734300642738192) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 565315) (lf 819742001653530654) (lf 565315) (lf 565315)) (node (lf 794719) (lf 116562057658446) (lf 794719) (lf 794719))) (node (node (lf 97317584773261) (lf 3293509) (lf 1062963872007028816) (lf 97317584773261)) (node (lf 8781505959783715651726) (lf 819738698689249304) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8560262138234951729288) (lf 95661001654316) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577798375) (lf 950357389318963242) (lf 16577798375) (lf 16577798375))) (node (node (lf 10805780631) (lf 3178869) (lf 8560226095687728234544) (lf 10805780631)) (node (lf 11437512784544503480342) (lf 9371954879332323426328) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 44535523156041) (lf 8264979110216524578862) (lf 44535523156041) (lf 44535523156041)) (node (lf 1144045712696983726) (lf 6936777487219280986120) (lf 1144045712696983726) (lf 1144045712696983726))))) (node (node (node (node (lf 1335429) (lf 16443662549) (lf 6936615359831718608908) (lf 1335429)) (node (lf 12550627475) (lf 107212047810576) (lf 8707746011679214305340) (lf 12550627475)) (node (lf 105565331456152) (lf 1008898681950502940) (lf 105565331456152) (lf 105565331456152)) (node (lf 123709085524113) (lf 139649654702126) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 110510650499205) (lf 3350935) (lf 1098966279539032078) (lf 110510650499205)) (node (lf 100617059377319) (lf 100066497855542) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823216705567) (lf 1008922871206674460) (lf 69823216705567) (lf 69823216705567)) (node (lf 14564368585) (lf 112162668904506) (lf 14564368585) (lf 14564368585))) (node (node (lf 87420906365063) (lf 3178801) (lf 1044926383753330726) (lf 87420906365063)) (node (lf 1433647) (lf 79172890624016) (lf 1433647) (lf 1433647)) (node (lf 8412634141899923931268) (lf 116558836432926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942181) (lf 950362884595482632) (lf 942181) (lf 942181))) (node (node (lf 12013756563) (lf 3391829) (lf 7674647266661679644710) (lf 12013756563)) (node (lf 106114751783081) (lf 10200907800) (lf 106114751783081) (lf 106114751783081)) (node (lf 100344827885064449117683724) (lf 1008906378532012076) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108407095464) (lf 1062952873400983612) (lf 128108407095464) (lf 128108407095464)))) (node (node (node (lf 4630585349) (lf 13872496543863466164312) (lf 846764700271607820) (lf 4630585349)) (node (lf 88521357615247) (lf 13086588956) (lf 88521357615247) (lf 88521357615247)) (node (lf 103916399648939) (lf 900815587817930780) (lf 103916399648939) (lf 103916399648939)) (node (lf 102762974726248130400632852) (lf 1144019866924613684) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 1812062219) (lf 3211535) (lf 747685509006147604) (lf 1812062219)) (node (lf 3288670217) (lf 1008918479804039244) (lf 3288670217) (lf 3288670217)) (node (lf 105015911309487) (lf 756691606870229022) (lf 105015911309487) (lf 105015911309487)) (node (lf 1827037) (lf 112163071557696) (lf 1827037) (lf 1827037))) (node (node (lf 1187857) (lf 3424567) (lf 855780696961564720) (lf 1187857)) (node (lf 61026049810447) (lf 819734305072136208) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535120453641) (lf 864783491727261736) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925315) (lf 116009618112550) (lf 1925315) (lf 1925315))) (node (node (lf 116558434312338) (lf 3375457) (lf 8707655929791062081578) (lf 116558434312338)) (node (lf 11289920813158069854226) (lf 100065759117336) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 121509793800333) (lf 112158239719468) (lf 121509793800333) (lf 121509793800333)) (node (lf 15772246187) (lf 7674512142180183867400) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 2617319431) (lf 16443613373) (lf 8781415867995595816972) (lf 2617319431)) (node (lf 123708011454623) (lf 102265520603180) (lf 123708011454623) (lf 123708011454623)) (node (lf 1548349) (lf 864791188308672540) (lf 1548349) (lf 1548349)) (node (lf 680007) (lf 17046683700) (lf 680007) (lf 680007))) (node (node (lf 42333143932939) (lf 3490073) (lf 6494019607249497178132) (lf 42333143932939)) (node (lf 32438747504683) (lf 17046986878) (lf 32438747504683) (lf 32438747504683)) (node (lf 4362592305) (lf 9371729702649489375262) (lf 4362592305) (lf 4362592305)) (node (lf 6510321749) (lf 116561655005256) (lf 6510321749) (lf 6510321749))) (node (node (lf 79724190736521) (lf 3350935) (lf 1044938478381236284) (lf 79724190736521)) (node (lf 96218744414351) (lf 7600977371862391160848) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107132035269) (lf 9371846801737359360040) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443580645) (lf 129756533358700) (lf 16443580645) (lf 16443580645))) (node (node (lf 10671546515) (lf 3342697) (lf 7010564485504485965872) (lf 10671546515)) (node (lf 64324987412501) (lf 109961363914776) (lf 64324987412501) (lf 64324987412501)) (node (lf 100949364644900102929432590) (lf 918829986595897390) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438094895) (lf 6936741458422261956616) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 13745036271621) (lf 1148555359906676926) (lf 7674692288364302270476) (lf 13745036271621)) (node (lf 6778363945) (lf 13087653934) (lf 6778363945) (lf 6778363945)) (node (lf 1564735) (lf 927847081589604380) (lf 1564735) (lf 1564735)) (node (lf 2023623) (lf 8265096208204882935862) (lf 2023623) (lf 2023623))) (node (node (lf 918813498284261508) (lf 3227941) (lf 7010609506107596963860) (lf 918813498284261508)) (node (lf 59926672416811) (lf 9663905808) (lf 59926672416811) (lf 59926672416811)) (node (lf 1613893) (lf 8264979101420431556638) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 139651802185806) (lf 1843423) (lf 1843423))) (node (node (lf 114909770817673) (lf 3424585) (lf 1071986464424575084) (lf 114909770817673)) (node (lf 26941189365801) (lf 10200776728) (lf 26941189365801) (lf 26941189365801)) (node (lf 5302231115) (lf 95665565057068) (lf 5302231115) (lf 5302231115)) (node (lf 16040911047) (lf 950367284923760682) (lf 16040911047) (lf 16040911047))) (node (node (lf 10268876937) (lf 3252619) (lf 8560136024794692288562) (lf 10268876937)) (node (lf 16577388723) (lf 86864371630108) (lf 16577388723) (lf 16577388723)) (node (lf 44535523123217) (lf 7600923345159537033262) (lf 44535523123217) (lf 44535523123217)) (node (lf 1990771) (lf 7231970428395444469768) (lf 1990771) (lf 1990771)))))) (node (node (node (node (node (lf 155653) (lf 16577880243) (lf 9002857859474782650376) (lf 155653)) (node (lf 14563877001) (lf 3473785) (lf 9002866889763781591090) (lf 14563877001)) (node (lf 16577388711) (lf 900806791724777500) (lf 16577388711) (lf 16577388711)) (node (lf 53331750363153) (lf 112161863598126) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 79790579942186610048679940) (lf 8523620417) (lf 8707800028486463782924) (lf 79790579942186610048679940)) (node (lf 1315106069726691332) (lf 107214866432052) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 35738356211759) (lf 1144019866924613660) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510288981) (lf 1008906380142968886) (lf 6510288981) (lf 6510288981))) (node (node (lf 43431850270731) (lf 3211559) (lf 9002866873271107174420) (lf 43431850270731)) (node (lf 59927477723179) (lf 86871082516496) (lf 59927477723179) (lf 59927477723179)) (node (lf 97926681079912863791333380) (lf 7527136360068471586846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 14228062292) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7674638247921714299016) (lf 3457357) (lf 7010528451209908797478) (lf 7674638247921714299016)) (node (lf 35737416622097) (lf 7084261376612771282968) (lf 35737416622097) (lf 35737416622097)) (node (lf 15772262603) (lf 109955995041836) (lf 15772262603) (lf 15772262603)) (node (lf 66527500738633) (lf 1004406082808283184) (lf 66527500738633) (lf 66527500738633)))) (node (node (node (lf 1597575) (lf 8121147447) (lf 6493920523659648335884) (lf 1597575)) (node (lf 10478164980977407000588) (lf 1144021517400522768) (lf 9002947960054632546364) (lf 10478164980977407000588)) (node (lf 33539064487979) (lf 100059182366748) (lf 33539064487979) (lf 33539064487979)) (node (lf 1008921229187940496) (lf 12214255668) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 110512261243017) (lf 3178761) (lf 7010528438015769264142) (lf 110512261243017)) (node (lf 8486322024707362447522) (lf 1008913531397734458) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 96114251527134608856891438) (lf 123153356161052) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 778333) (lf 116560715481146) (lf 778333) (lf 778333))) (node (node (lf 113811198713999) (lf 3227955) (lf 801734202898137130) (lf 113811198713999)) (node (lf 34637904994343) (lf 8264925050528321617936) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893181639) (lf 9371954882630858309662) (lf 13893181639) (lf 13893181639)) (node (lf 13060808272824844976194) (lf 950356287794053132) (lf 13060808272824844976194) (lf 13060808272824844976194))) (node (node (lf 29139004497941) (lf 3359063) (lf 7231970444888118886438) (lf 29139004497941)) (node (lf 105564995961000) (lf 6862972505321892069400) (lf 105564995961000) (lf 105564995961000)) (node (lf 114912724082829) (lf 954865381221548076) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960523) (lf 5239505895649074839560) (lf 7449960523) (lf 7449960523)))) (node (node (node (lf 4630683653) (lf 2056427) (lf 6494001588452941152268) (lf 4630683653)) (node (lf 105014031999119) (lf 1335324) (lf 105014031999119) (lf 105014031999119)) (node (lf 105015911276715) (lf 1144009971319816220) (lf 105015911276715) (lf 105015911276715)) (node (lf 134705007206549) (lf 112158239719476) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 10403029131) (lf 3440913) (lf 855771900063236116) (lf 10403029131)) (node (lf 97318121824393) (lf 1008922877850550356) (lf 97318121824393) (lf 97318121824393)) (node (lf 140200551866527) (lf 954849988058644510) (lf 140200551866527) (lf 140200551866527)) (node (lf 1827019) (lf 8265096213702441074752) (lf 1827019) (lf 1827019))) (node (node (lf 44531361898505) (lf 3440955) (lf 1098975076840013872) (lf 44531361898505)) (node (lf 97318524510375) (lf 837748703581650960) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729259970569) (lf 100066832859176) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726437) (lf 116010289201200) (lf 7315726437) (lf 7315726437))) (node (node (lf 2080579607) (lf 3514795) (lf 8707664936990316838954) (lf 2080579607)) (node (lf 133603213598867) (lf 7822257240352062128152) (lf 133603213598867) (lf 133603213598867)) (node (lf 8707800064226900869260) (lf 14227767340) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13429720636300764741676) (lf 846764700003172360) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 10134560903) (lf 137455329837244) (lf 7674638245168773726220) (lf 10134560903)) (node (lf 864779649745617040) (lf 1335340) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 33539064504349) (lf 12214255644) (lf 33539064504349) (lf 33539064504349)) (node (lf 1777875) (lf 102266795671606) (lf 1777875) (lf 1777875))) (node (node (lf 42334217707533) (lf 3473693) (lf 6567833605142233874452) (lf 42334217707533)) (node (lf 10994736881380184383498) (lf 7822104113566684741648) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 12953575601) (lf 1144001175226843166) (lf 12953575601) (lf 12953575601)) (node (lf 6241755165) (lf 1144024264971583560) (lf 6241755165) (lf 6241755165))) (node (node (lf 97316511015049) (lf 3506497) (lf 1062953976402378814) (lf 97316511015049)) (node (lf 105015105872015) (lf 9371900831738748370960) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107668971721) (lf 954855488033030184) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892455) (lf 134155385176180) (lf 1892455) (lf 1892455))) (node (node (lf 10330573011789929414664) (lf 3342701) (lf 7231970450385677025328) (lf 10330573011789929414664)) (node (lf 11363716799950764785684) (lf 113259898847256) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 131405532684431) (lf 1144009971319865390) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773485263) (lf 8781415865796572561416) (lf 140203773485263) (lf 140203773485263))))) (node (node (node (node (lf 155659) (lf 66528306159701) (lf 7674728314962298044424) (lf 155659)) (node (lf 1946378259) (lf 3219847) (lf 8707908135768241799218) (lf 1946378259)) (node (lf 12953510041) (lf 1008893184392282140) (lf 12953510041) (lf 12953510041)) (node (lf 114912858316945) (lf 116559910174766) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 79791760605869320014209028) (lf 3195139) (lf 765699907113009166) (lf 79791760605869320014209028)) (node (lf 30239724216359) (lf 10939727924) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823350956079) (lf 1144024264971190300) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510288969) (lf 1144014369366933558) (lf 6510288969) (lf 6510288969))) (node (node (lf 25840603750411) (lf 3326247) (lf 765703206855852070) (lf 25840603750411)) (node (lf 7315267629) (lf 756683910288834576) (lf 7315267629) (lf 7315267629)) (node (lf 112713432342661) (lf 105563719991326) (lf 112713432342661) (lf 112713432342661)) (node (lf 1013431976714764496) (lf 139653010145376) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1204243) (lf 3408207) (lf 6567833615037838524454) (lf 1204243)) (node (lf 35737416572945) (lf 711652312061558808) (lf 35737416572945) (lf 35737416572945)) (node (lf 8634004080183119200394) (lf 8053489708) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807751456828358694338600) (lf 1062972119417978928) (lf 108807751456828358694338600) (lf 108807751456828358694338600)))) (node (node (node (lf 1335443) (lf 16577880247) (lf 7674512144379207122956) (lf 1335443)) (node (lf 10478164998020038557708) (lf 10939990040) (lf 8781713131959281877052) (lf 10478164998020038557708)) (node (lf 94905178124558541550665770) (lf 123151745122332) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1728707) (lf 12482723892) (lf 1728707) (lf 1728707))) (node (node (lf 7379454317793297612932) (lf 3457291) (lf 7010564466812788293646) (lf 7379454317793297612932)) (node (lf 1384489) (lf 107214866939962) (lf 1384489) (lf 1384489)) (node (lf 106115691405471) (lf 139646433427484) (lf 106115691405471) (lf 106115691405471)) (node (lf 761883) (lf 1008908579166224442) (lf 761883) (lf 761883))) (node (node (lf 113811198828687) (lf 3375413) (lf 936842191719497770) (lf 113811198828687)) (node (lf 61027123601455) (lf 9664102416) (lf 61027123601455) (lf 61027123601455)) (node (lf 13893165191) (lf 11274649640) (lf 13893165191) (lf 13893165191)) (node (lf 1876163) (lf 1062972117002059788) (lf 1876163) (lf 1876163))) (node (node (lf 83417800140907063963435012) (lf 3539287) (lf 8781496947082539794470) (lf 83417800140907063963435012)) (node (lf 105564995911824) (lf 900803493190074392) (lf 105564995911824) (lf 105564995911824)) (node (lf 121510062301381) (lf 1144016568389681196) (lf 121510062301381) (lf 121510062301381)) (node (lf 16846266603) (lf 7231754255613330292744) (lf 16846266603) (lf 16846266603)))) (node (node (node (lf 13221568645) (lf 17114816699) (lf 6567806579146423091212) (lf 13221568645)) (node (lf 8191210140627843072142) (lf 10940039198) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 102816351084699) (lf 109955995041820) (lf 102816351084699) (lf 102816351084699)) (node (lf 9003002018649834406036) (lf 14227767348) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 11476787339) (lf 3227925) (lf 1062937482922655764) (lf 11476787339)) (node (lf 128104447402121) (lf 15033983072) (lf 128104447402121) (lf 128104447402121)) (node (lf 140200551768223) (lf 1144001175226777630) (lf 140200551768223) (lf 140200551768223)) (node (lf 2056403) (lf 123158187999296) (lf 2056403) (lf 2056403))) (node (node (lf 44533509398541) (lf 3195197) (lf 936846589766008882) (lf 44533509398541)) (node (lf 105015240155303) (lf 105562780467216) (lf 105015240155303) (lf 105015240155303)) (node (lf 99135754527527676485877768) (lf 8265006128515753967656) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852630117) (lf 116011094507580) (lf 7852630117) (lf 7852630117))) (node (node (lf 2080563207) (lf 3228003) (lf 8560136020396645777450) (lf 2080563207)) (node (lf 1089973376418857106) (lf 9371783742546483036184) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1695823) (lf 1144037459110920236) (lf 1695823) (lf 1695823)) (node (lf 15906676941) (lf 1071944681372106760) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 13355835527) (lf 2089087) (lf 6936777489418304241676) (lf 13355835527)) (node (lf 8265006124671624741008) (lf 139648916504620) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738221912093) (lf 918836583665713180) (lf 35738221912093) (lf 35738221912093)) (node (lf 1777815) (lf 105565330604086) (lf 1777815) (lf 1777815))) (node (node (lf 81000833945388945089052676) (lf 3408159) (lf 8560081965106489327636) (lf 81000833945388945089052676)) (node (lf 1053944579064422562) (lf 756683904920027152) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12953559201) (lf 7822239229252087496734) (lf 12953559201) (lf 12953559201)) (node (lf 14832804045) (lf 1008918474770874444) (lf 14832804045) (lf 14832804045))) (node (node (lf 88520417976457) (lf 3195205) (lf 1062957274937262148) (lf 88520417976457)) (node (lf 7010555477762724118670) (lf 1143993478646005776) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560262142083443769540) (lf 11275272232) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927751) (lf 1044957720237375526) (lf 7449927751) (lf 7449927751))) (node (node (lf 1261056275853246472) (lf 3285391) (lf 8781496952580097933360) (lf 1261056275853246472)) (node (lf 11437260579116744491030) (lf 9371900836136794882072) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8781650092566125265038) (lf 819750797746552878) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773452463) (lf 8560081958509419560968) (lf 140203773452463) (lf 140203773452463))))) (node (node (node (node (lf 1106053) (lf 64328208916533) (lf 9002947931467330224136) (lf 1106053)) (node (lf 10671579283) (lf 3473791) (lf 8781505966376422457404) (lf 10671579283)) (node (lf 12886393000) (lf 92362466721820) (lf 12886393000) (lf 12886393000)) (node (lf 123709085556937) (lf 1008901982096457774) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 110511187370119) (lf 3293443) (lf 855771899660582926) (lf 110511187370119)) (node (lf 10847144907794660253702) (lf 12215148598) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 69823216705591) (lf 954876376337989660) (lf 69823216705591) (lf 69823216705591)) (node (lf 5973286937) (lf 109963645616186) (lf 5973286937) (lf 5973286937))) (node (node (lf 87420906365067) (lf 3260715) (lf 855775199403425830) (lf 87420906365067)) (node (lf 4094009357) (lf 864770297587662864) (lf 4094009357) (lf 4094009357)) (node (lf 125908377182341) (lf 112160789856286) (lf 125908377182341) (lf 125908377182341)) (node (lf 1013431976446263456) (lf 1004393985495842824) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 12013707411) (lf 3211601) (lf 8707655927592038826022) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 92369177608216) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 59928551661581) (lf 918834384642424876) (lf 59928551661581) (lf 59928551661581)) (node (lf 1049465172316979368) (lf 1044957721713770556) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 872488965) (lf 1144050111280365750) (lf 765699906978791436) (lf 872488965)) (node (lf 10551960982613777399822) (lf 107212585238552) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105016045559979) (lf 95661001654300) (lf 105016045559979) (lf 105016045559979)) (node (lf 64327135043605) (lf 1008911876090232884) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 1006739467) (lf 3293453) (lf 8560136005003482988558) (lf 1006739467)) (node (lf 26940786663433) (lf 12885450816) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691307167) (lf 7527028273677414498334) (lf 106115691307167) (lf 106115691307167)) (node (lf 614427) (lf 1144016568390189114) (lf 614427) (lf 614427))) (node (node (lf 7600842271574581174410) (lf 3522869) (lf 1098971778305130538) (lf 7600842271574581174410)) (node (lf 61026049810471) (lf 7527091316375616405520) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535120453701) (lf 783718702192640040) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892547) (lf 122606285127700) (lf 1892547) (lf 1892547))) (node (node (lf 117108257235077) (lf 3490139) (lf 7010555475006696325162) (lf 117108257235077)) (node (lf 32439284424723) (lf 83570937200664) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510062301325) (lf 109959216431148) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943819) (lf 7674485120582419595272) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 882786900221427845) (lf 16846332093) (lf 7674611223571009454092) (lf 882786900221427845)) (node (lf 123705863954585) (lf 10939170860) (lf 123705863954585) (lf 123705863954585)) (node (lf 9224227824150620029082) (lf 426012) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 729159) (lf 123153356161076) (lf 729159) (lf 729159))) (node (node (lf 1155085) (lf 3408153) (lf 6936723450620822208532) (lf 1155085)) (node (lf 15637749897) (lf 1335416) (lf 15637749897) (lf 15637749897)) (node (lf 1581121) (lf 8264925058224903012382) (lf 1581121) (lf 1581121)) (node (lf 2056347) (lf 112163608428616) (lf 2056347) (lf 2056347))) (node (node (lf 10035389090457605750796) (lf 3211583) (lf 855787294031331388) (lf 10035389090457605750796)) (node (lf 131404458762415) (lf 109960827043856) (lf 131404458762415) (lf 131404458762415)) (node (lf 128107132035271) (lf 7822320299542938452008) (lf 128107132035271) (lf 128107132035271)) (node (lf 958565) (lf 116012436684880) (lf 958565) (lf 958565))) (node (node (lf 10671562903) (lf 3211625) (lf 8707718980185845383210) (lf 10671562903)) (node (lf 64325524299827) (lf 864774699392434200) (lf 64325524299827) (lf 64325524299827)) (node (lf 100949364644900102929465414) (lf 819750793317351470) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 61030076637231) (lf 7674593206973476683784) (lf 61030076637231) (lf 61030076637231)))) (node (node (node (lf 1122313) (lf 140204310388927) (lf 9002812825677532119052) (lf 1122313)) (node (lf 1466531) (lf 1008901984982138926) (lf 1466531) (lf 1466531)) (node (lf 11658617006051033448476) (lf 102262634922012) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1827015) (lf 918834387595395126) (lf 1827015) (lf 1827015))) (node (node (lf 112709673787525) (lf 3522847) (lf 7010564470111323176980) (lf 112709673787525)) (node (lf 3288703019) (lf 837748699420655632) (lf 3288703019) (lf 3288703019)) (node (lf 1614019) (lf 9371765731446508404766) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 123159127523406) (lf 778319) (lf 778319))) (node (node (lf 114909770817677) (lf 3342661) (lf 1098992669026058320) (lf 114909770817677)) (node (lf 8781505959783715618958) (lf 864774695634042904) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8560262142083443769480) (lf 837765192095219756) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257863) (lf 950362886877184042) (lf 15638257863) (lf 15638257863))) (node (node (lf 10268893321) (lf 3277173) (lf 8707800048277673082928) (lf 10268893321)) (node (lf 12819292339) (lf 10201530392) (lf 12819292339) (lf 12819292339)) (node (lf 53331750412365) (lf 102266258800686) (lf 53331750412365) (lf 53331750412365)) (node (lf 1076488969238724782) (lf 7674647250169005228040) (lf 1076488969238724782) (lf 1076488969238724782))))) (node (node (node (node (lf 1597573) (lf 16443547861) (lf 7674485122781442850828) (lf 1597573)) (node (lf 12550627467) (lf 1008913528579162128) (lf 8781532987974186729532) (lf 12550627467)) (node (lf 12886278296) (lf 11274616860) (lf 12886278296) (lf 12886278296)) (node (lf 1008921229322191048) (lf 1144009971320422446) (lf 1008921229322191048) (lf 1008921229322191048))) (node (node (lf 110512261111941) (lf 3482023) (lf 6936723447322287325198) (lf 110512261111941)) (node (lf 96218610196615) (lf 107214598504502) (lf 96218610196615) (lf 96218610196615)) (node (lf 34638307647519) (lf 14227767324) (lf 34638307647519) (lf 34638307647519)) (node (lf 14564368537) (lf 918836586618650682) (lf 14564368537) (lf 14564368537))) (node (node (lf 96216999387271) (lf 3211569) (lf 1062940782262845478) (lf 96216999387271)) (node (lf 26941189349415) (lf 1143993478645383184) (lf 26941189349415) (lf 26941189349415)) (node (lf 8412670170696942895236) (lf 954849990474891294) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 827459) (lf 1004406080123928584) (lf 827459) (lf 827459))) (node (node (lf 7748434236364146507923) (lf 3424597) (lf 8560090982201348735014) (lf 7748434236364146507923)) (node (lf 97318524493969) (lf 83570937135128) (lf 97318524493969) (lf 97318524493969)) (node (lf 100344827939109294114947084) (lf 12214255660) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1925227) (lf 1062972120223285308) (lf 1925227) (lf 1925227)))) (node (node (node (lf 1409392645) (lf 2056315) (lf 882793497290637324) (lf 1409392645)) (node (lf 105014166282395) (lf 95668450738204) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399648923) (lf 954858784151683100) (lf 103916399648923) (lf 103916399648923)) (node (lf 102762974708232082422267924) (lf 13422362676) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 2885804043) (lf 3244303) (lf 765699907515662356) (lf 2885804043)) (node (lf 7046832169) (lf 13691543628) (lf 7046832169) (lf 7046832169)) (node (lf 105015911309471) (lf 9371702681051725103134) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810643) (lf 918839885153534016) (lf 1810643) (lf 1810643))) (node (node (lf 9346855575561) (lf 3506487) (lf 882802294725836848) (lf 9346855575561)) (node (lf 34637770711055) (lf 9371765723749927010320) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729259986953) (lf 11274715176) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925283) (lf 122606687879206) (lf 1925283) (lf 1925283))) (node (node (lf 116558232961156) (lf 3408225) (lf 9002803834970951778346) (lf 116558232961156)) (node (lf 11289920815357093109778) (lf 819738703118647320) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 130305886822541) (lf 1144026463994478636) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 747685508200841224) (lf 9224444023324234301610) (lf 9224444023324234301610)))) (node (node (node (lf 2617368583) (lf 16443482301) (lf 9002776796880513089548) (lf 2617368583)) (node (lf 106113677861009) (lf 116559171977260) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738222026805) (lf 900819985864507420) (lf 35738222026805) (lf 35738222026805)) (node (lf 974919) (lf 139646433427508) (lf 974919) (lf 974919))) (node (node (lf 42334217674763) (lf 3522841) (lf 6567806583544469602324) (lf 42334217674763)) (node (lf 32438747488267) (lf 17046683715) (lf 32438747488267) (lf 32438747488267)) (node (lf 1441187619047702576) (lf 819741997224329246) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510321741) (lf 123158724870216) (lf 6510321741) (lf 6510321741))) (node (node (lf 88520417992845) (lf 3375425) (lf 1062952876890751036) (lf 88520417992845)) (node (lf 131403384971431) (lf 112159850332176) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912455598217) (lf 112161460944936) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241477) (lf 129757338665068) (lf 15638241477) (lf 15638241477))) (node (node (lf 10671546503) (lf 3178861) (lf 8560090987698906873904) (lf 10671546503)) (node (lf 4094074901) (lf 900803496411463704) (lf 4094074901) (lf 4094074901)) (node (lf 131405666967755) (lf 954858784151732270) (lf 131405666967755) (lf 131405666967755)) (node (lf 13503584176538450182190) (lf 7010528434717234380808) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 22541666230281) (lf 1148553160883421374) (lf 8560136003903971360780) (lf 22541666230281)) (node (lf 6778429481) (lf 95668451344430) (lf 6778429481) (lf 6778429481)) (node (lf 35738356244535) (lf 954868679756480540) (lf 35738356244535) (lf 35738356244535)) (node (lf 1630359) (lf 116560447045686) (lf 1630359) (lf 1630359))) (node (node (lf 112159850864778) (lf 3260709) (lf 7674692292762348781588) (lf 112159850864778)) (node (lf 4094009387) (lf 79172890492944) (lf 4094009387) (lf 4094009387)) (node (lf 46734412161093) (lf 102265185058846) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827023) (lf 1144027563506466894) (lf 1827023) (lf 1827023))) (node (node (lf 114910844559497) (lf 3457353) (lf 1099008062188847212) (lf 114910844559497)) (node (lf 35737416622125) (lf 83570937004056) (lf 35737416622125) (lf 35737416622125)) (node (lf 5167996939) (lf 1144009971319816236) (lf 5167996939) (lf 5167996939)) (node (lf 16040911015) (lf 1044951123436044330) (lf 16040911015) (lf 16040911015))) (node (node (lf 14563877013) (lf 3375481) (lf 8707709977384637136946) (lf 14563877013)) (node (lf 12819292327) (lf 783713199668314140) (lf 12819292327) (lf 12819292327)) (node (lf 53331750412305) (lf 8265006131814288850990) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679219) (lf 7674692286165279014920) (lf 7852679219) (lf 7852679219)))))) (node (node (node (node (node (lf 548869) (lf 16846315699) (lf 7674701293364533772296) (lf 548869)) (node (lf 7969714099905612644488) (lf 3506553) (lf 8560172053591711318066) (lf 7969714099905612644488)) (node (lf 105015642742935) (lf 918821190502694940) (lf 105015642742935) (lf 105015642742935)) (node (lf 12396576851988690042896) (lf 918829989548884014) (lf 12396576851988690042896) (lf 12396576851988690042896))) (node (node (lf 79791760605864921497911300) (lf 8120967233) (lf 8707908114877520871436) (lf 79791760605864921497911300)) (node (lf 1315106070263562244) (lf 123158389325876) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 35738356211743) (lf 918844280247222300) (lf 35738356211743) (lf 35738356211743)) (node (lf 5973385289) (lf 9371954895824997842998) (lf 5973385289) (lf 5973385289))) (node (node (lf 25840603766799) (lf 3227943) (lf 9002893894868871446548) (lf 25840603766799)) (node (lf 59926403964941) (lf 756683905188560912) (lf 59926403964941) (lf 59926403964941)) (node (lf 97926681115941660810297348) (lf 7600923336363444011038) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890961569) (lf 139652204838996) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 7674638256168252850316) (lf 3490125) (lf 8560054953404329705510) (lf 7674638256168252850316)) (node (lf 35737416605737) (lf 7822131139562495524888) (lf 35737416605737) (lf 35737416605737)) (node (lf 13758980235) (lf 116553870114860) (lf 13758980235) (lf 13758980235)) (node (lf 66527500509225) (lf 950363986791481392) (lf 66527500509225) (lf 66527500509225)))) (node (node (node (lf 1204363) (lf 8523800679) (lf 6567707499954620760076) (lf 1204363)) (node (lf 10478164998020038606868) (lf 89620398571544) (lf 8707908141265799938108) (lf 10478164998020038606868)) (node (lf 34638576115755) (lf 102258474057756) (lf 34638576115755) (lf 34638576115755)) (node (lf 696403) (lf 100063611633716) (lf 696403) (lf 696403))) (node (node (lf 6198790635083801870468) (lf 3211529) (lf 8707628892800135020558) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 12483584058) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96114251527134608856825886) (lf 1144037459110920220) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 761939) (lf 954865383637680186) (lf 761939) (lf 761939))) (node (node (lf 96217938911371) (lf 3277107) (lf 846770199171924010) (lf 96217938911371)) (node (lf 26941189316623) (lf 95667175669776) (lf 26941189316623) (lf 26941189316623)) (node (lf 15503794375) (lf 10604183582) (lf 15503794375) (lf 15503794375)) (node (lf 1892581) (lf 1004399483322499084) (lf 1892581) (lf 1892581))) (node (node (lf 46731190542357) (lf 3408215) (lf 7674692302657953431590) (lf 46731190542357)) (node (lf 97318457376912) (lf 95667712540696) (lf 97318457376912) (lf 97318457376912)) (node (lf 130305886871749) (lf 1008908577555300396) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960491) (lf 5460866824533992112136) (lf 7449960491) (lf 7449960491)))) (node (node (node (lf 565253) (lf 2056379) (lf 6936723446222775697420) (lf 565253)) (node (lf 8191075032088930599054) (lf 1597468) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105015911276699) (lf 100059182432284) (lf 105015911276699) (lf 105015911276699)) (node (lf 134704470204565) (lf 13825065012) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 11476770955) (lf 3457297) (lf 882793497827508244) (lf 11476770955)) (node (lf 128104984289447) (lf 14228676692) (lf 128104984289447) (lf 128104984289447)) (node (lf 105015642808479) (lf 1008893184392396830) (lf 105015642808479) (lf 105015642808479)) (node (lf 2056415) (lf 116561118134336) (lf 2056415) (lf 2056415))) (node (node (lf 44533509398543) (lf 3506491) (lf 846774597218435122) (lf 44533509398543)) (node (lf 105015240155307) (lf 7527136352371890192400) (lf 105015240155307) (lf 105015240155307)) (node (lf 57729796874249) (lf 7600896320263237877800) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852597349) (lf 122607358967856) (lf 7852597349) (lf 7852597349))) (node (node (lf 1677910023) (lf 3539297) (lf 7010609518202224869418) (lf 1677910023)) (node (lf 837769598262853778) (lf 8264979098121896673304) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8707854109071898132620) (lf 1144030862041055276) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13429720636300764741676) (lf 936836692550746120) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 11208302727) (lf 137454792966332) (lf 8560081960708442816524) (lf 11208302727)) (node (lf 1008894837821472912) (lf 1597484) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 33539064438813) (lf 100063611633692) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827033) (lf 837769594302578742) (lf 1827033) (lf 1827033))) (node (node (lf 24740957888517) (lf 3490077) (lf 6936768486617095995412) (lf 24740957888517)) (node (lf 10994736881380318601226) (lf 83572547584016) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 12953575585) (lf 6863008537417445982238) (lf 12953575585) (lf 12953575585)) (node (lf 15101305045) (lf 113263388508236) (lf 15101305045) (lf 15101305045))) (node (node (lf 97317584773263) (lf 3522881) (lf 1071961175657136190) (lf 97317584773263)) (node (lf 131404458746023) (lf 123154966773776) (lf 131404458746023) (lf 131404458746023)) (node (lf 119311039013001) (lf 123156577386536) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449944167) (lf 950352991003951142) (lf 7449944167) (lf 7449944167))) (node (node (lf 1261056275853262868) (lf 3162479) (lf 7674692308155511570480) (lf 1261056275853262868)) (node (lf 1499191) (lf 8265096191712208519192) (lf 1499191) (lf 1499191)) (node (lf 8781650092566125297862) (lf 7527091332868290822190) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773485231) (lf 6936768480020026228744) (lf 140203773485231) (lf 140203773485231))))) (node (node (node (node (lf 548875) (lf 64329148440629) (lf 8560226073697495678984) (lf 548875)) (node (lf 1946378251) (lf 3416479) (lf 7674701321951836094524) (lf 1946378251)) (node (lf 12282306713) (lf 10603446300) (lf 12282306713) (lf 12282306713)) (node (lf 123709085573321) (lf 954858786567913518) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 84122371432583) (lf 3227907) (lf 792721504877281294) (lf 84122371432583)) (node (lf 56628540203047) (lf 13087211572) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823350956063) (lf 13690830876) (lf 69823350956063) (lf 69823350956063)) (node (lf 8120967257) (lf 8265006138411358617658) (lf 8120967257) (lf 8120967257))) (node (node (lf 43433863667727) (lf 3162411) (lf 792724804620124198) (lf 43433863667727)) (node (lf 33538393350157) (lf 9371702673355143708688) (lf 33538393350157) (lf 33538393350157)) (node (lf 125908377215173) (lf 864777997927317534) (lf 125908377215173) (lf 125908377215173)) (node (lf 8302034753247350751392) (lf 1144037459111116896) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 3422724115) (lf 3440975) (lf 6936768496512700645414) (lf 3422724115)) (node (lf 91880723694654925561987088) (lf 9371657641756916432920) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1679437) (lf 139646432870444) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 1004407183125233724) (lf 128108608430249) (lf 128108608430249)))) (node (node (node (lf 1597587) (lf 17114783975) (lf 8707529812508821061644) (lf 1597587)) (node (lf 1302559) (lf 13087473688) (lf 9003074060844199149628) (lf 1302559)) (node (lf 94905178124558541550665754) (lf 360476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990867) (lf 102262634922036) (lf 1990867) (lf 1990867))) (node (node (lf 7379454317793767399558) (lf 3178765) (lf 7010609502809062080526) (lf 7379454317793767399558)) (node (lf 3288670247) (lf 1144021520219095098) (lf 3288670247) (lf 3288670247)) (node (lf 140200686117051) (lf 6420223629252828135454) (lf 140200686117051) (lf 140200686117051)) (node (lf 680011) (lf 9371954898024021098554) (lf 680011) (lf 680011))) (node (node (lf 6420178585566483398790) (lf 3391797) (lf 1044928582776586282) (lf 6420178585566483398790)) (node (lf 61026184060943) (lf 79172890689552) (lf 61026184060943) (lf 61026184060943)) (node (lf 15503777927) (lf 783718697629237288) (lf 15503777927) (lf 15503777927)) (node (lf 1876131) (lf 950362884998135822) (lf 1876131) (lf 1876131))) (node (node (lf 83418980840614172431630340) (lf 3359067) (lf 8560226090190170095654) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 927825091356950552) (lf 1466419) (lf 1466419)) (node (lf 130306155323589) (lf 12885426220) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 7674476113383164837896) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 10000375941) (lf 16846315707) (lf 6936741460621285212172) (lf 10000375941)) (node (lf 8191210140077751713934) (lf 13087522846) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138001260109995) (lf 112155286732828) (lf 138001260109995) (lf 138001260109995)) (node (lf 9002984002601856041108) (lf 116556286296116) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 13624270987) (lf 3277077) (lf 1071944682177413140) (lf 13624270987)) (node (lf 11879653513) (lf 123156242038880) (lf 11879653513) (lf 11879653513)) (node (lf 7084410014100092207262) (lf 783713200071098398) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1728667) (lf 1008911877701107776) (lf 1728667) (lf 1728667))) (node (node (lf 44533509398537) (lf 3244349) (lf 1062947379332612146) (lf 44533509398537)) (node (lf 97318524477583) (lf 9371810759746200797200) (lf 97318524477583) (lf 97318524477583)) (node (lf 99135754527527676485861384) (lf 105564391079976) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315693637) (lf 122608164274236) (lf 7315693637) (lf 7315693637))) (node (node (lf 3691241495) (lf 3309923) (lf 8707709972986590625834) (lf 3691241495)) (node (lf 8929061901273685835922) (lf 7527136356769936703512) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 61028331806795) (lf 983084) (lf 61028331806795) (lf 61028331806795)) (node (lf 130307833233612) (lf 1098966279136378888) (lf 130307833233612) (lf 130307833233612)))) (node (node (node (lf 11208417415) (lf 8523833455) (lf 7010564465713276665868) (lf 11208417415)) (node (lf 1008911880453030032) (lf 107214061076526) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 33538661785629) (lf 954865381221548060) (lf 33538661785629) (lf 33538661785629)) (node (lf 1728711) (lf 109963377180726) (lf 1728711) (lf 1728711))) (node (node (lf 81000834017446539126980612) (lf 3440927) (lf 8707655917696434176020) (lf 81000834017446539126980612)) (node (lf 1053937981793255562) (lf 783705503086903312) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12953460897) (lf 8264961087021922041886) (lf 12953460897) (lf 12953460897)) (node (lf 1810645) (lf 13691191372) (lf 1810645) (lf 1810645))) (node (node (lf 97316510998665) (lf 3227973) (lf 1071964474192019524) (lf 97316510998665)) (node (lf 8781505959783715651750) (lf 711652306021744664) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7969930299079227113608) (lf 139649252048936) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449927719) (lf 950356289807319082) (lf 7449927719) (lf 7449927719))) (node (node (lf 10268893333) (lf 3342703) (lf 9002857881465015205936) (lf 10268893333)) (node (lf 11437512784544503578662) (lf 123155503644696) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8781650092016033906830) (lf 9371765740242601426990) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773255855) (lf 8707655911099364409352) (lf 140203773255855) (lf 140203773255855))))) (node (node (node (node (lf 1138821) (lf 13724918087124272316468) (lf 6272532573176966791180) (lf 1138821)) (node (lf 10671579275) (lf 3506559) (lf 7674728343549600366652) (lf 10671579275)) (node (lf 12886392984) (lf 864783491727163420) (lf 12886392984) (lf 12886392984)) (node (lf 114912724066449) (lf 9371954891426951331886) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 84122371432581) (lf 3318163) (lf 1062937482520002574) (lf 84122371432581)) (node (lf 10847144912192706764806) (lf 12214362166) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 34638576082975) (lf 13825064988) (lf 34638576082975) (lf 34638576082975)) (node (lf 8120901657) (lf 900822188109135930) (lf 8120901657) (lf 8120901657))) (node (node (lf 96216999387275) (lf 3309867) (lf 882796797167697958) (lf 96216999387275)) (node (lf 7315365933) (lf 1008885487811002384) (lf 7315365933) (lf 7315365933)) (node (lf 8412670172896167502018) (lf 113260301500446) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 843877) (lf 950352988990685192) (lf 843877) (lf 843877))) (node (node (lf 10403111059) (lf 3244369) (lf 6936777503711955402790) (lf 10403111059)) (node (lf 11215908654132681310224) (lf 9371702677753190219800) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 100344827939109294114947140) (lf 927841584031383596) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1049465172316979368) (lf 1062952873400885308) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 1409359877) (lf 8121147497) (lf 792721504743063564) (lf 1409359877)) (node (lf 10551960982613777367054) (lf 1144021517937393688) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105016045559963) (lf 819750793317302300) (lf 105016045559963) (lf 105016045559963)) (node (lf 102762974726248130400632900) (lf 12885426228) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 2885787659) (lf 3326221) (lf 8707709957593427836942) (lf 2885787659)) (node (lf 57727649128487) (lf 13087801408) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200686117039) (lf 7600815249972386922526) (lf 140200686117039) (lf 140200686117039)) (node (lf 1007643) (lf 109964048269376) (lf 1007643) (lf 1007643))) (node (node (lf 7600842271574581174406) (lf 3359031) (lf 801737501433020464) (lf 7600842271574581174406)) (node (lf 34637770743823) (lf 7822239221555506102288) (lf 34637770743823) (lf 34637770743823)) (node (lf 57729259987013) (lf 9371729708147047514152) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892515) (lf 950352989795991572) (lf 1892515) (lf 1892515))) (node (node (lf 83572884127876) (lf 3539291) (lf 7674638261661448142890) (lf 83572884127876)) (node (lf 11289668611578937106450) (lf 1143997876691959832) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 130306155323533) (lf 1144024264971190316) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943787) (lf 720657313366704136) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 1105927) (lf 16846266557) (lf 8560054939110678544396) (lf 1105927)) (node (lf 106113677910161) (lf 13086654508) (lf 106113677910161) (lf 106113677910161)) (node (lf 9224227824150619963546) (lf 8053489692) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 974937) (lf 1144037459110920244) (lf 974937) (lf 974937))) (node (node (lf 15944059559947) (lf 3424537) (lf 7010510426915794632724) (lf 15944059559947)) (node (lf 1044931881915957384) (lf 983107) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 35738356260913) (lf 95668115193886) (lf 35738356260913) (lf 35738356260913)) (node (lf 9224371956932425629850) (lf 113263120072776) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 10035389090457605750792) (lf 3244351) (lf 882808891795603516) (lf 10035389090457605750792)) (node (lf 131403519221903) (lf 900799098364952592) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912455614601) (lf 109962437656616) (lf 114912455614601) (lf 114912455614601)) (node (lf 827461) (lf 122609506451536) (lf 827461) (lf 827461))) (node (node (lf 10268893319) (lf 3228009) (lf 8707800044979138199594) (lf 10268893319)) (node (lf 3557187605) (lf 7822320290746845429784) (lf 3557187605) (lf 3557187605)) (node (lf 100948774286038799349235726) (lf 837765192095268910) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438291535) (lf 8560036922513145774088) (lf 69826438291535) (lf 69826438291535)))) (node (node (node (lf 13745036271623) (lf 1148555360443678942) (lf 7010609501709550452748) (lf 13745036271623)) (node (lf 3557138473) (lf 1008913530592428078) (lf 3557138473) (lf 3557138473)) (node (lf 12953559227) (lf 900825483422728220) (lf 12953559227) (lf 12953559227)) (node (lf 2023647) (lf 113261912113206) (lf 2023647) (lf 2023647))) (node (node (lf 79174300680324) (lf 3178789) (lf 7674647256766074994708) (lf 79174300680324)) (node (lf 33538393350187) (lf 864770297587531792) (lf 33538393350187) (lf 33538393350187)) (node (lf 1630403) (lf 7084387480700872769566) (lf 1630403) (lf 1630403)) (node (lf 1040479) (lf 1008919574282502222) (lf 1040479) (lf 1040479))) (node (node (lf 114910844559501) (lf 3375433) (lf 1062977066146562152) (lf 114910844559501)) (node (lf 8781505959233624260750) (lf 918817891967795224) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560262142083443753096) (lf 918829986595848236) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257831) (lf 1004406082405629994) (lf 15638257831) (lf 15638257831))) (node (node (lf 88520954912905) (lf 3309941) (lf 7010609522600271380530) (lf 88520954912905)) (node (lf 12282388647) (lf 139648178307096) (lf 12282388647) (lf 12282388647)) (node (lf 44535523155985) (lf 837765196256067630) (lf 44535523155985) (lf 44535523155985)) (node (lf 1144045712696787118) (lf 8560090965708674318344) (lf 1144045712696787118) (lf 1144045712696787118))))) (node (node (node (node (lf 1138823) (lf 134706416615636) (lf 8707502790911056789516) (lf 1138823)) (node (lf 837756402512576650) (lf 10939924496) (lf 8560226102284798001212) (lf 837756402512576650)) (node (lf 1531963) (lf 92367030124572) (lf 1531963) (lf 1531963)) (node (lf 941365585509941392) (lf 837769590141796404) (lf 941365585509941392) (lf 941365585509941392))) (node (node (lf 92919001391241) (lf 3514795) (lf 6494019603950962294798) (lf 92919001391241)) (node (lf 127005338443943) (lf 1144014371850010678) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823216672815) (lf 116556286296092) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101272265) (lf 113262180548666) (lf 15101272265) (lf 15101272265))) (node (node (lf 113809185431687) (lf 3244337) (lf 1071947981517602854) (lf 113809185431687)) (node (lf 34637904994347) (lf 7084333429808762830864) (lf 34637904994347) (lf 34637904994347)) (node (lf 8412670172895966150788) (lf 9371900839435329765406) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 876647) (lf 950373879711924232) (lf 876647) (lf 876647))) (node (node (lf 1220629) (lf 3473749) (lf 8707664934791293583398) (lf 1220629)) (node (lf 106114751783057) (lf 1143997876691894296) (lf 106114751783057) (lf 106114751783057)) (node (lf 100344827939109294114897932) (lf 100063611633708) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976939) (lf 1071972722408276028) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 106501) (lf 8523833403) (lf 1062937482385784844) (lf 106501)) (node (lf 105014166282383) (lf 13086654492) (lf 105014166282383) (lf 105014166282383)) (node (lf 138001394393267) (lf 1008901980485435420) (lf 138001394393267) (lf 138001394393267)) (node (lf 134704738771141) (lf 109959216431156) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 5033517067) (lf 3293455) (lf 792721505279934484) (lf 5033517067)) (node (lf 7046766601) (lf 13691805772) (lf 7046766601) (lf 7046766601)) (node (lf 140200551866551) (lf 86864908615710) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810635) (lf 8265069192104676802624) (lf 1810635) (lf 1810635))) (node (node (lf 26939175854093) (lf 3522871) (lf 1044931881311469616) (lf 26939175854093)) (node (lf 61027123585063) (lf 7084387473004291375120) (lf 61027123585063) (lf 61027123585063)) (node (lf 57729796874309) (lf 92367030222888) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990851) (lf 93469226459178) (lf 1990851) (lf 1990851))) (node (node (lf 116558434312324) (lf 3440993) (lf 6936777505910978658346) (lf 116558434312324)) (node (lf 11289920815357227327506) (lf 9371765728147973521432) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 130306960629901) (lf 13825065004) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941613) (lf 765699906710355976) (lf 1941613) (lf 1941613)))) (node (node (node (lf 4764852231) (lf 15906611389) (lf 6567833600744187363340) (lf 4764852231)) (node (lf 123705863905425) (lf 116561319460908) (lf 123705863905425) (lf 123705863905425)) (node (lf 35738222026797) (lf 918834384642424860) (lf 35738222026797) (lf 35738222026797)) (node (lf 581655) (lf 7379535399074901999670) (lf 581655) (lf 581655))) (node (node (lf 15944059559941) (lf 3375389) (lf 6936741465019331723284) (lf 15944059559941)) (node (lf 10994520702001000833034) (lf 17047249022) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12953575613) (lf 864777994169122846) (lf 12953575613) (lf 12953575613)) (node (lf 6510321693) (lf 1008916275747618888) (lf 6510321693) (lf 6510321693))) (node (node (lf 97316511015053) (lf 3408193) (lf 1071960076145508412) (lf 97316511015053)) (node (lf 105015105904783) (lf 918813496874467344) (lf 105015105904783) (lf 105015105904783)) (node (lf 128107668906181) (lf 918826691014000680) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443613413) (lf 130852622024787) (lf 16443613413) (lf 16443613413))) (node (node (lf 12282224791) (lf 3195245) (lf 8707664940288851722288) (lf 12282224791)) (node (lf 7852236853) (lf 9371846792941266337816) (lf 7852236853) (lf 7852236853)) (node (lf 131405666967751) (lf 1008901980485484590) (lf 131405666967751) (lf 131405666967751)) (node (lf 13503516619794991923246) (lf 7674611221371986198536) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 40133852274697) (lf 9408965512754617893054) (lf 8707709956493916209164) (lf 40133852274697)) (node (lf 6778331141) (lf 107214061633582) (lf 6778331141) (lf 6778331141)) (node (lf 35738356244527) (lf 1008911876090232860) (lf 35738356244527) (lf 35738356244527)) (node (lf 2023575) (lf 954863184614424630) (lf 2023575) (lf 2023575))) (node (node (lf 112159649513604) (lf 3309861) (lf 8560136008302017871892) (lf 112159649513604)) (node (lf 3020251149) (lf 1143993478645252112) (lf 3020251149) (lf 3020251149)) (node (lf 46734143692805) (lf 837756400163045406) (lf 46734143692805) (lf 46734143692805)) (node (lf 2089183) (lf 123159530176596) (lf 2089183) (lf 2089183))) (node (node (lf 114910844690577) (lf 3375437) (lf 6494019617145101828134) (lf 114910844690577)) (node (lf 26941189365777) (lf 6420178589958019465240) (lf 26941189365777) (lf 26941189365777)) (node (lf 7181295691) (lf 100059182432300) (lf 7181295691) (lf 7181295691)) (node (lf 16577781927) (lf 1062965521945559082) (lf 16577781927) (lf 16577781927))) (node (node (lf 10805780617) (lf 3408249) (lf 9002857882564526833714) (lf 10805780617)) (node (lf 12819292311) (lf 86864908501020) (lf 12819292311) (lf 12819292311)) (node (lf 53331750395977) (lf 105564793733166) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577896691) (lf 8560136001704948105224) (lf 16577896691) (lf 16577896691)))))))
set_option maxRecDepth 524288 in
private def p40985 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f7c222843b200e3ff426b83df1a760a0a9adc90f12060b8416f871f00120a52658c90f1faa3fac13a8027033606640ca8fbb19624d7c1e48739100240549b182f126b54d9e2c787c4a6cb40342dc851ea6b70f8c48789031fbe4cfc17082e30ede002405e901305223ed47908d7306d6401c211847d09263ff46c1935b197d4d8e17a82f11fbd4d7e9af936186120bd495c535f883e3eec02182e11fbe111421d90071ffa4a9426b828126bb23e4506891d072132c60ca8fbb0086243c4818fd51fd61c6438f8293052a002402e8fb51962107c6728fdf088a10ec8038ffd254a0c2426b82871a7723ec4fd894f08e5339617a82de99631e740ca8fbb0332066c0138feb04ea3c841e4872b0e66201c4028801202a0f8c67282d71a5e34e41788fdf0f4e404c1b59007084611f42498ffd1a7632c49adc4ed04914d661798fde99cb0f8c3ce8f1f1e4233941798fdf0f4e404c3fa85e50d021e44949869b201a18d46ee4ce58f3a3c841788fdf0f4e0bd480982df06d6401c211847d092612547fe935909da21e41248ce4a6b321e471d535787ce0fdc7ea82af05254d561fc819907954d4e3ae8415083a0fe41fd81fd26a34a4c34087750f2d4d367ea88f7007e1d4414282b3201e0ab478f8f210eb6105420e81d926a23fd420483d7106620b47dd934d103e191c806535183b21d6c40083fb103e1a7434087750f254d3e34d8680a69b13cc47b803f050a0ab44ee896b0f42165497a8505202a14cc3ad8794a697191c0de53498eb61e4a929d25320214d169a2900ca68f01c4154534587ae0f647dd90152687014c94449f984e23ff495283d107be3fd480a83f7100248ca44dc89b13f1003e171800f0e494d0610e821b00614cfe481890f052a002417148b1941a22c299ec6f110c94cee4898891255d4ce6377851ea66f1e9c809533589661fca999c7390fe522264448012a6630d6c03582ef0e620aaa997c32d07214cb64468012a657200480a532989aa105a122c245025d4c9e18d8293052a0fa402e900706be3ed2445c921111627cc40c53258b7a03fa991c7b90dad4c864fd89e0a63f217c42b9236872f4b8c1cb531d8c6618d4806931b89ea4c662de851ea62f13cc3a986350a114c562768fc68b7316e42d386d691bb282c49048a1914223724fbc89713ed4c4e49289fb12254c461b3900690d74bac20e486390c61b04435530f86ca3ed2986c4f50a3d4c2e3b88792a61313cc284881912e24c1e4f689f4a60b243c505896aa60701ac1535301941a247297fc2a3054a007c39882f2a5fb14cc28e52fb9136279297cca0b12054bde96982e4a5eb1d342ca87c6a5e7240c44589dd0f854bc614a805d1f694bbe42d90109123224448352ed90b64052975c1f91f8d4ae695c8fdea5d31e8417052e78f5a4b963d786d6a5c7240c505891aa5c31ce417852df8876234296ec90525b7283448852d9802a005c153873105dd4b5e0c783b6a56f0cc495b8fdea5ab21c425252b786360cfc19e92b691a31ec41784897912e2342969ca0b121d4b463d887cea59f24145068922a59b05cc7e345cb803e0bba2e2c5cb0d7e1712965c6a30ae94b264dc88b4a58f27ec4b752c590020f32961c34705d54b064f092bf93f623ea95ec75100860a2295dc7bb01a60bc295cc43b1ff94ade7da9013256b0334959c7b705dd4ac637386990e1d4abe02e833305294ab646092ab942623aa09bc76110c104d609a801f026d4aa66938b6902123be2953c801103d4a967fe83dd1f75402e952900b16ba17cc5b052a596aa3b542fb8ed6a01718042fd8ee69fe32cbc5da807f1c7d3f9602d8fdd8ed20a527eccfd91fba3fa419c8ff09fbb0c8c18f900a9fb33f647f2832d1fb9281e06986d6940b03343d882f2913f1bec38588770da2179a3cdc79b1a2522765028a07113a227c4be88db0a9a197c0f452a393e225f2950cfd51fd60c747ef529f8df61a7c30d870e8f3732e43c38d268f331e6c3938798a53b0e145d3529b86fe36ba94cc6fb0c561a6434052978df6182c2c185e8a4d31bf49345295818e03da949c55f0aa61a02948c7b70fe94a3e3dc82ee90071a0436b88030e82212c41a528d90a2213c3a0528b842e00c22bbc10f164d15c62bb86690ae14a2627a86470ec6147a3dac7b50f661b5a943c5890dae1ecc2f75285941e266a941c6e30c724a06112927f933a49f650188e2a4f71b7c112870524f3238450789bca4ef11ac26e52758af61662939c58b0bdd49c634f86fb0c1e499c35f870ca4d71a7c307852524ce49ac2ba858924df1dc43f9526d8dfa14942c186090bd149ae37d860f24d314942f652678a4a499637d860f0bd1498e426887aa4c31bec30a86e90e19497e37f8831109a21fc1b184568ff31edc17947f78ff21cc43fb525d83d6496e4758a1311a5496647989c5142d495e1088465085d49563dd86d6932b110406882f088a725b4506899488a3114c36a8450a4a71e843e1525183b60854127524f86d20aaa926c75b0f21492e3e592498f9a1d02923c6f9041648f2922c2190491490e23e924187620fc291fc1c9035207a2541c67b0cd602942b94a81903a2a0c5408740a47b121c91c46a5840e027c20a46538c4e194c352863aa477180c5b45239839e08ca91bc0c501921b5a91ac33908460b82919c195079548c601f80391f59) (ReplayFast.packedGroup 6 0x66c13a83cb119b1cac39c87ce83370a5c78f8f21004e00640cd88cd25423ff421d843f1fbe0bfc1808faf19624042950c2971e3e3c8418a82fd062e3ebc7ef9011089e32c607f85bf8b5616fc36b48cd832a3eec0218297033606340178019004e107c0078f1f1e424db47fe92a5196240449509377202a1d7c4238475129e27ec47d88cd051206c43ab863326c94dde0218755051223ec47e89fb13da253c46781ad08e24dc60f09328a54308847e392a11f5d32c60ca936d254a3ff47dd8019004e0a5c20f800f0ea24af447d89fb13c2253c23a82211f8e3ebc0b9929501f23f7c2c78cb0a6db06547dd8043052e008420f800f04ea4dac21d843309d63f7c8039311263a0f8c80a885b20224ba448989fb11f60a141568414a6b30acc7ea531d851223dc505890f05c20b7c3d380bd20263ed41ab8d72a6230c6c1988fd505860a8a14bc00f052e4c72929c2c305510a5e007937504ea0a5c1e48801202a0f1c0ca8fbb07c64d643aa8043051223f44f688cf033606349b68417044207847d79253035d0a5e007931107ee3f541fa900707f60fe41f39359001e09d478f8f211ffa4ddc80a8801258a009c0ca8fbb254a010c14b9371201e4dd49a853718e961da4159828926e2282c47b535185a2107440f86ef26a14dde1fa900726b24ddc7fe83df09b2360a9bcc1f908394dde007937589de3f1a9b9c195009e06da9b8c903121e0a4c96d831b067e3f7c3fc9012a6a31a749a8864aa6df16a436b42978e521d0c3ad8289201e23dc3b482b31416240c14b829306623f7a9b6d35904ea0f241e38801031a065480a8fbb0eaa010c1f1828911fa27b446781ad03c2105a9aec7690f194d6613a800f25e23f7c17e931ca5e34bc498ecffd262313ac23c52f1862a0c5c7d7901111a3031c46852e18692404c7da876f25bf017414c52db8662108c17082df0e3e002414c52a182e603da929c02f0032009c78f8f210c6618d480692a124a63f7a950c2f125761ca43dc851f0b761b5a929c635201a1d54021828911f627ec4f092a10ec2494a950c635201a18cc01780190eaa147c98e858f202232c63d087c6852f09d465882f3004e03341e78fb507ce017414b4cb186360d2497843a389ca0e8a1e2c529006101b627986350a0d003e7f5800f055e3f5415683f704ea0af48078777055201bc03880211e3e3c841e5872b100a1a0420c86a30f2d003e7f5827500da0fdc658841f25be0c6c9708fdf05ea4b6c98892a105523ff4165936b087e403c9ac873f0ff60f14400901526ba23dc505890f1392339400780bd20260da47da535d9e3e3c84141828507c600cc023803f1f7600c48068faf246e190c0de535985ea0c6c13a923326ba3eec809804306d20a147da88f7017a282c48782dea6231ccc3be87772026403c3a5935ca5b7107c78f8f21002a0084038806f00d64d647da880510021a0496d9014a5c33fac0368cb125be0c6c1ac843b2622401a96fc41f07ee09d4970935905460aac165877d201e404c3a5935d1fbe10ec2228ffd200e0c2419692dea6bb09d417a83230f4e0b8448989fb11f60a1402192331f754d661fb827500420f2a9a5c0bd19c94b8620f83f704ea3c7c79087330e720f1440288010556405400a801f00e201bc03586811f6a4b6c1778fdea5b71d5419082f5017a0b7c48989fb11f60a0c1f18fbb03fa06da658c06d07ee09d465892db0e664b8415552db84ea0fdc1e44cb180da0fdc13a92db19624b8601083c6a5b701b41fb82750e660f22658cfeb00da0fdc65882751e420aa4165900f0e964b6c7ef82f507920f1c3fd8801033606640ca90151f76010c1f1828111ee23e45058a0d121e272448e800f20260d9c1b49007049e3ed405e8ce50722120423e8cdc801f1e9c3b3800ea5430bd41fb8275269623dc505890f254202f47da924f06ca404c80392358f4e48d296dc06d25b60fdc97053119ffa0c2496f52e184ea4b841e452dfa696135c9ae52db87ee09d401383c6a5430c241718ce50f4e108c9889012996309d418d8cb1003e009c1558733079d32c618d827519620aac010806b079e3ed439c832126b132c618d87310efa0bcc80983231fbd01b67f582751faa01b418d832725420ca41928fb52026401c06687b7088a0bca036cfd51fd609d478f8f211962282c47b934b1ffa4b7c9b58285006600040018047008600fc8068fbb1f5e13d40ca81b7037a07f40f781f90c864b6c3958807100a48dc34080310a5201b428d85a90dae10f410f83c707ea093296dc19504ea48cc1e683e7083e10ec1488fdf120a4b6c16f536b8eaa4d5e9aa9014a5bf09d418582f5061a3ebc7ef9011018e4b7a9aac75125dd4d2e22d830926ae40549aa90110ea20a0c14292a50066011c0ca934b20194d5613a880126aa3c7c790875f26320a0414292a50eae1d2c919900d201e0fec27a80530c8e4a4c28e53198ebe00cc0238043007e40347dd8faf09ea191c98c53578eaa0f7c1414cb19faa3fac9ab8cb0a6d3031c1785361a022404c9afc79f0f854d5e4a9890f120609d41f3935707ea0a443b2871f0ede401c004805d20263ed49af82e31fbe1edc1b180cd05e6107c21d8ffd09ae129443687f2a6bf09d4185830905ea3ebc7fe8fdf018e10ec1b182ea99633f547f5827519620f1c1e58801202a4d843aa841f26b6)) (q (ReplayFast.packedGroup 6 0x3ebc80890150b7a4a2297ad30111f14bae3be87f2a5c3034436b52db868e1ec417652c3818e4b0a96ac355266e0c6c1a982e3017a3ed2080c75f10c903f607e801702014ae626a92d4a56f0c6c1a282df1fbd172e3be87b70b960aaa952c75925431ddc163879288eb09d423a443f8f4e10fa91ad0131f6a35de3d3833b1ae702f417149f5869e1ddc163930292a301741998951052a1c5c38f8283115e111a4a8c903120a282c50688f712220a0c38c8446929f04bc0348680913f19a4335889e916727b44a8451f9082219223ac1952589111e05e833305c510fe19a876f267d104e3b787dc87f71b9c326429780e20a9a078c0cd2701003e007937508263ff407883f71faa0fd4803829707860fec1fc83e7001e09d478f8f21087e3eec95280430a3e3f7c226844f088e11d44598317256e3ebc80880c70b7e1ec4177834b0692404c7da876f0f9e01743ac8299201e240c1598a0b11ee0a1a23ac51f1fbe4a9423a88f71416240c95b8d7306964b82223cf1f1e421d543a5844688eb3eec02192a51e3e3c8423a451f9f76010c9528ffd1e3e3c8417e8d77141623dc23ac28926b21d54223d00f129e405221fc44708263ff414b8f1f1e4211d4806851f1fbe0bf47908f1f001e0a5c209844708ea403428f8fdf01e20fdc7ea83f5200e3ff41f38d77141623dc21f9359201e0b449a9443f807e3ebc2de843e8a3f014c3b084f5089a113c2dc851f25121bbc4324475888e104c7fe80f107ee3f541fa9007052e0f0c1f384fb0eae011c4fa8fdf05fa11d447b8a0b1aef240c48792da88eb3ff4144828526b20f7c156900f202a1d6423a42df85fa48d416f9013017a0d5c7da49f584ea03c41fb8fd507ea111c209829707ce003c78f8f21089a113c4fa88b31f5e16fc21f49f58f62401c95b8ffd1e3e3c844fa82ef1ae6034c1ef86d710b240524fac0470eae0d2c1a490131f6a1dbc02e82991206282c47b8285055a0eb496693790305111e2098ffd01e20fdc7ea83f5200e0a5c1e083e7001e09d48088751062e27d447b88fb141627ec481890f13c2111c96d8faf1fbe113c95b92a1201a17142ca8d770696404c3e3c79f0f8d4a8695092b8a5cb1c7c14c52b980a606f2950c6470c8621a24fac0f1052e0f044fa803f088e3eba4fac4131ffa0c5c3a880f1052e0f0c78f8f2105120a149ac83df055a403c80a875b26a611d640f87930f3219043ba856e888f013c97581b6887f013c9b2441381e20fdc7ea83f5200e0a5c1e083c307f60fe420f800f04ea3c7c790936b087610fc21e84eb1fbe0cc4209844720221e849748913123227ec4ad88fb13ca11d47d7936713ea013c07f81bd0dde48da4facf1f1e423eec02192bd07c60a1480a82b3201e253e3ad935088eb401c7ea833125d224644ad89e5122e26e445a891313f623ec4878a0b0f4213ac78f8f21007e02dc98e8285269a0acc80a900f07c64bd47dd900d26ee13d402992930eba04ec28d858f01dd111e2758f1f1e42111c23a8faf007e4e0c16f8913122e27ec4dc88fb116a0a14159900f0eb24ddc09d80ef0b1e1f3c42f92e488eb16fc17244479f76216c021901507c64c72209c29708763f7c007843d087e3c7c79088b306023ebc80885bf263e4b3407e42e5809e066e98f80fe81e30a5c078901103360c5c18092b8833703c4808819b25ee40543aa8297083e003c13a84471f5e00fc23a8ffd087610cc2758fdf200e1e8405b92a105ca4c7448983e313f63eec47d8285055a4bac2094475888e3ebc01f819b25ee40543aa8297083e09d4995828911f623f44fd89ed129e27d423a822126fe3eec31992330ff62062992c4d50829111e078819b25ee0a5c13a8f1f1e42111c0198047008640347dd84f524661cac403932510d21bc499c5325887a06f437793118dae48dc992444783364bdc80a82751e3e3c84223931107c60f2c7dd8807009e06f40db81fd0dde1b5c91b8649264b16a407f531183364bdc80a8755052e107c14488fb13f6253c9888fdf087611147fe900709b211ca988c8f71416243c0789011052e107c00782750f424ba4172831b254202f48038fb509ca057c1d4444781e240440cd92f7202a1d5414b841f001e09d421e844d088e3ff47ef900726561e84950828905c222be96988f681e3066c97b90150eaa0a5c20f800f04ea22bc078821d087a113410c84471ffa3f7c803932b05fa4a84988828911ee282c487923505be404c05b80bd1f5e3ed40af835701ee005409753118066011c01f900d264a3eba97bc27510020f2a950c33706624c447da806b1fa922be423829681e3066c14b841f001e09d478f8f212542163c2dc85bf201a3ebc3ab8047270622cc07893851ffa10ec21984eb07963f7c3998739100a217c36b887926ee160c09d87f101de404c45787a725ed4e1614b88b3008e1d5c279819b26564dfc144863311fe14244b9c9b912e522ce17f8315257103c620f827501e222cc45789fb141623ec487828505120ab499583cb1ffa1ccc21d84331fbe401c16f831b06620a947ea5383816602dc05a8fdf1f6a1ec49c0c34905dd4dfe1108fbb1f8e07e40dd532b84ea0f7c99583caa6fb4be447b537b89ca0b0c1a683a4a6b31d2c9ac5377875a0ea415682d10636403c16f874b12264db695f8284a6cb4b34080535985120a144fc9358a543) (q (ReplayFast.packedGroup 6 0xa4c4818a0b13ba23dc1418faf11a202dc808879d0ea20c340f74283855e003c7fa830b007e0a0414283d926ad00460048feb1faa0abc0078ff5000e401c1f484271fbe107c18d810300ba0dd414887b7120624145058a0d11ee22340088281076602dc7d7803f016a0a1438e8012816f09cc9b4401184e60c2c9b180c71f5d002600390070636003c7fa80b7202a0f643aa87fd0012107c2138fdf04e60d241a2834b1f6a3f54809805d07d21dbc14c8903120a282c50688f712460eec00292f1051100260078ff5016e40543fe875507b20c6c1418fdf00123f541a8834f05ca404c7da80bd05ce244c4fd88fb124a27341de800500220a2439283010ece4044952900e80130a0c7ef800f1fea02dc80a87fd07b2001c803831b07d20ee449389ed1212245416f8fb506ae404c3d3876f00110b7e05e805d25ca0b9a141c00f1fea02dc80a87fd07b2001c803831b06920d141a58fb51faa404c1f4805d0ede0ee49678298816f001c803831b001e3fd416f80b70e861c5c3ab8751201a40441418349068a1ec47da8fd50f9e0fa402e85bd10b60a647d78ffd12060c5421083d109b2282c4a5847285070b7c05b8007200e0c6c0078ff51fbe109c2af8fb5069e3f5414183e9122627ec13e4283800e401c0078ff5084e0b7c05b875120220c6c141427d8e361c5c4838925052609f41dc455f800e157c16f80b70e96403c3a8901102064a941bb455f85be02dc38b8007200e0c6c0078ff506960d441ab8fdf1faa3ed421383e900ba02f414c92dd05cd0b7e00390070636003c7fa871f05ca3f541f4876520260d2c1ab855f1fbe3ed4808842700ba0a644828a0d12220a0e16f82828ecb003c7fa8007200e1e7c808876508420a0a3b2c31b05ca3f5438f800f1fea001c80383e90f4e3f7c1a48fb500ba0a644828a0d12461e7c808872307720f4414142e5868a0d4499b8fde816f001c803800f1fea02dc3b282e507d23f541a882c320261d9c9a4900e85cb1d9400390070636003c7fa82e520260d2c1a883571fbe3f547da84270ed2017405e900f05ce1d6c48989fb120e0a44401c2ad0f250b963908007200e0c6c0078ff50ede1d9c7ea900f068a0d3c1638fdf1f6a109c05e82e7122624444fd8a0d124a25541df92b9031e21ac7dd40b7816e40442af82e52025157e00390070636003c7fa834b06a20d5c7ef8fd51f6a10fc1f4805d1226224414c42e5816e404400390070636003c7fa82e5141a244421f8fdf06920d147da8fd500ba0fa40cd8298887f109c18092e885cb001c803831b13d209fa141c85b1ff909fe43887dc84f3057c07b419b920e21c44fd89eb0fb902de98c8007200e0c6c0078ff510b63ff421083d1016e0bf418a8fdf1f5e0d241a2834b1f6a3f54809805d07d20a644818907141627ec47b8957050e4b3495c82ad075902de0078ff507a2001c803842106360a2447b8a0b1206243c17092b71fbe3f541a483e925be3ed2004c29900120b9a003c31b000e0ab41418fdf016e0bd417e8feb1ffa0d341a9835509c23f547da901300ba02f43d3876f03360b9c48989fb120e09fc14c419b85063f7c05b830120220bd47f58007069a3f541aa90130ede1e9c1a98fb5017a017417f8faf05fa3ff413d82790636003c7fa885b202a1ff40cd872513a2256c486889905320ed4009419b9e3e3c84279900d0b7a01440cd4283800e0d1c1ac8feb055e3f5205bc007016e27ec48992d51fd60abc7ea836706ca48d205bc007055a0c6c48380b7069a0d4c1aa8fd51f6a404c02e876f0532139413fc3e7082902de05b892511f6001c1568feb055e3f541b3836520263ed46bb891912b627949b0800f1fea3c7c790827f202a0f643fe8289000a011c021803f077a40347dd8faf084a16f41728ffc84ff0ff498c8289031a27e205bc925111e001c156800f1fea1c6c13e80b71f76063c1dd83bd07ce10947fe818d89be105205bc755202a1d448088757201a001c13f871d0e320c6c02986472512163c2de8faf016e0b8c48b89b9116a03bc1418feb069a0d4c7ea8fb500ba004c0c681bc8507001c157813f261e3f52003c00f1fea001c7ea834d06b20d9c1b28feb1fbe404c7da82f50f4e35dc489891913f6256c47d89e505020f641e890151ffa4d540f7c00f1fea0a041ec901507ae3eec1428033008e4c64806901126ce4a22003c31b001e3fd41418fdf000e40443a887a1060210fc1eb83d91f7640540f783b10aa627ec48982e300060024142937d0521154e47d8907050a000414841ef86021d4478f8f2125d24d6c4898a0b13f623dc483828500660004023803f052a0a448068faf0eca1da41f384f50ec6191c94485bb201e14740df85a9037a157c2a981ef005a064c401400792a2001c7fe495185063f7c0078ff507a20bf421f4007801e3fd40039301087f0a0c7ef828112a223dc7da8a0b06d610fc809400785063f7c0078ff505ea3fac1a983551f6a404c3d3876f255e240c4828a0b141a23dc4e5931d10b640543aa87fd050e001c392531d801e3fd4980c3d925d90a0e0078ff504e60d1c1b08feb20261dbc99389031416277447b828306160c241868faf1ffa404421a88d08507404c0078ff505020f641e890151ffa216c80887510f3e1f14142858f008e4d12140c281050600cc0238043007e1d443aa900d1f76) (ReplayFast.packedGroup 6 0x211c43251f787aa284c49b83f0a02b1bfc25c82490daa21e24f0c1c909264052475c9e111d5405634886f304262c541195013909621243a0501189be430a807c04f036e403601380fea00f18bc42488089feb0cec8f64feb8dfe2134262887e9fbf048c2f44fd58c5619327e3c50b0c913eee30685830b853ed63158648938727144e14faf8f560a4a790c1c50d16079a78fc195078d360e1088461044d34ee1138ce5916a23523b2c20b038a1d941194b15a4b6079a058c1c5124d02be057801501612c1e4208b018dd62192508c7e70fda1d02503c07f0a9527e60d388fb8c4e23ea4f4c6ff108221e24f2c3b123ed278650989ba93bb1c0425881df0491275e10b8115048d24463458627122124fe4b4893e93a3270c4e6c9c512c92676313868b038a06a40f388d311aa284c50788eb133608cc356863a92af1ec41774955942628424a9c13d044925461748740929b12f40ef924492970a842044281897e0a02493c6f90902084c119492587620f922a7c54f1247266c490ca0f12f12456501899c922318ec0f3890f9336283c46a49078dfe12bc43c49039336283c47648fb8c76267450188e3044d23863b8887691b7271447948b5941e2382446c6eb0e2121ae4758a1312b9200e10592470ecb089c38dc8eb1426237a38cc1d524891c5e37d92b08abf148c2a545538d221c1226bc21704911226023828488e71bb4285864a877f162c93343b7818e0d7495943b3810e0e564818a0b11490b7e3c0877f0d010a5e3db87f2850321340f7c83110f100ce3a388390f11004697b8801005e1d02007c2710f024d1a005c271082a10143408781052d00261398995140e0bba002c00f1fea3c7c79080091fd6004400282f5061a0c2c1848fdf20223ebc7fe82730f6223440638995088616fc0038fbb00860f5c0c7800b00660a1c47b8a0b12420ef43fe92ec806700247f58005061a40441848ffd0eaa4bb2005cf211e3e00247f58005061a404417a8fdf06123ff413987b1132a0c2c7d788d1088616fc15e82de800f013c07f4005802200247f5831b001e3fd40f7813b000a002c7ea8033201e0af414088f71416243c4908007077a00340c78ce507663eea170c04f01ed001e00280091fd600cc80782bd050223e4506891d11ee282c4f38921121e002c7ea8011000e401c18d800f1fea1c8c39082e11fbe0d7480987dd0722122496b83b71f7500ce0028033072a1d0c3ae8289008e40321dbc00500163f540f7813b002200247f5831b05c20ece7ef835b1f6a04fc7d7804f25290e56002800b1faa0b2c1c7c7770f2500ce0028007200e00247f580331ffa135c0088d3a84fb271446d4033800a00247f58007200e136c98a8d82800b003c7fa83d11ffa0e3c7ea800507ce00cc1659315082900ce0f7813b002200247f58007200e0c6c80782bd0e960e5448f891b13f6282c47d890f050a00cc001803f19ca3ebc94a8fde800b003c7fa83d11ffa0f6480a885b071e3f540078ff507a23ff400282cb1f8e13b413e4005a0221d440078ff507b240541eb8fbb002200247f5900f057a0ecc4fd88fb124a275c1428033000a011c1df900d0e4213d43b1864725fa1e2a1d9c0091fd6403c15e8007200e0c6c48f839589b60e421c7c00f1fea001c80383e907a23ff41ec901500123fac18d84db25de0abc3a88553072227ec48f41ef80123fac003900709b607ba005c0091fd60abc0078ff5000e401c1f4801106360a0447b8a0b12062484148800b076d09f60078ff507ae10740fc8fba83df00440048feb000e401c18d800f1fea07bc7da827d1faa0da41ad90131fbe1e9c1708911141a24741ca427d87d20abc1c7891f13f609f42a941ef80123fac00390070636003c7fa81ef1faa0fa4157805d071e4b8c14842e58eb21e4a0f7c2e5002200247f58007200e0c6c0078ff507660f5c7dd81ef1236282c487895326963f7c1ae901310e212941f38fc703f2105a1d9c01100123fac00390070636003c7fa83b320260d747ef80bd19ca2444506891d03dd0ece4388395123e246c4fd8a0b11f624944f383b3051200141de87230e421f72172c01105ca4c547fe81ef123a28344a6847287671c5c38c87dc85cb003c7fa83d1262a3ff20f7c0091fd60c6c1ca4011800e401c0078ff5084e3f7c008835d20260d6c00481ef030a3fac7d7830b1f6a04fc17282ad057a403c3bb83b320221e7c3a8831b0abe0e5448e8a0d13be1f0a2afc007200e002426d8fea87731d7494987968767401c0078ff5084e3f7c13984211ffa107c79087b1132a0bc400f82a90806093c5808481262a2c52172c0091fd6001c803800f1fea109c7ef801106b63ed40f78faf027e00fc185818505ca0a143a5900f05962c1a172c0091fd6001c803800f1fea109c7ef801106b63ed40f78faf027e0c2c18d88f9141a24741c942dfa01e0a4e3ac87ce83df001c803800f1fea109c7ef8273083e00247f588d1016e40443ce8751061a07bc141c8fb13f627843e141ef8012001c803800f1fea109c7ef841f016e1cc439481ef1fd60af4401900e83df00247f58007200e003c7fa84271fbe09cc20f88d120220c343a884211ffa02dc3ce831b03de277c506891d0722135423c4011800e401c0078ff5084e3f7c13984211ffa107c0048feb06363f541f482af00223ed41b190130ede)))) (q (q (ReplayFast.packedGroup 6 0x26a64d786b8934f26c435c46639356198a456c9ad0cc5228e4d486629133269c33140c1915a0302030c8a300c1004e44c80129127224c009488f911e004a9ffc1cf04671be411953fd8d221c163798704a7f720040cc83f907953f1e34d86ed1f8d48f637c923c8a1f1bbc28748e18dfe238295cc6fb25714f4e35193d289af1c0426b4f1f84ea3c7a446c6ff11194c5e022931681e309cc078530384e24c0a1dbc273076d28161398a04a58b09d4962528f84e64a3a931c6ff24c549ce37e92728ff309cc3fc451789ea145a28ec4f50a3920263178808932b09cc4ca419d8c620672154c27105510aae13882aa85d709cc17547138df61c4a388c6fb0e211c3e37d870e8e1b1bec38642a784e20a9a152c27105490a8e13882a28ca318ac328464b8c56192a327c62b0c9d163627c858c8a3313d428c451b89ea146a2f4c6fd0bd11c5637d87148a6313dc29842f384e60bca176c27305d90bc613982f085df09cc17745eb8dfa17aa2f3c6fd0bcd17b637e85ec8bdf1bf42f7487f8dfe21fa43bc6ff10ed21ee37f887a879b09d41e643cf84ea0f3a1e5c27507950f1e13a83c6879309d41e4523384ea48ca126c7010499091e3808246a48b1c0492242498e020922125c701049521e637f887890fb1bfc43e53218d3e4c829b4c4bd26d1401e415900691a309cc46849f584e227d295dc2732575498634f9260a4a31c04928424f8e02093a9fcc6db12214fde109847b27bd149e2938680a7eb08c435a85d6a7e714943088574a56307242a9c6910de607ac9588552a7e3160c2e353ef8092029a287c62b103a143a470c82f11c14fb642081eea77706a49dd53eb8dfa149434049d78e02275a9f4c1c912214c8637d86e90c2a1c3a4b7d32112dd25f64be89f111b2078a4cdc99b141e23540f14987938a261a490c52324ea152c49089809247248c2a453519336198450788d503d1046e9a8883a822b045408d8030a7cf032c10f53e583aa4ba29edcd3b03c54f2e374860b0b814ec612a894c8e331bec12a871885034e6c9d88daf050234b46d493cb1b921a7c34c93daa7bf1be40e28232a7ab1b8c0d38d82a79734b41408daf27be4ec49cd8da910821bfc6e48b9b0dd6223438693d5279609929edcb9b1b8a4f6c6d953e3834e37129d8cdaf27621a849f18dc8a76336bc9f2846127be4f8c37f8d2d1b9e3724375888d04aa097c3868cc927120eb458c85f109024ec426e92610c1e258c6dc8dbf13e2038c08488c702a94f961408da8a7c7221c6e753e1833e078a9eac2590c3633249ea8db2a7bf36bc9eed3ad1ba1273642288430e8125ee501897a8c73189c0d38d8324fe18e2479c8f3139a13729d9d3b309b923a64b488e8a7b7020c9ecc6e3034e078c6728d82a7af116c43253d58d2a020c0e281eb24b6249a9e9c1d504a2028410353d191c64a240f153cf88f221929e6c83f092a495a9e5c1ef08353f7e38085250c223f7a9e4c7bf10cd07be38084cb03dd4f1e07a8030a78b189c31c53c381c608a29e0c4c310f14efe0e293bd834a1b8c9ddc81312214ee637193b7834e24429dac08102b14ece45a895ea75f1eac98e4281a73e1bec9d78dd1050210529d8cd2d27121e646d98b190f0e02040ff8fec918b25ec50188c4a75f36bc9d6c8831b9d4eae3c38db2a753116c11353a78a4615329d2c98b11814d963729364a747097c94f48fb8dc623ea9d0c1ab11f50f6e0d5822687ab0f6c1ea8226a73f4e6c6e4539d91de24ec1f9539ba736373a44ac013137222529cdc8871b5d4e660e281e68c9b18ac377864ca72f01f40f54d959622038c6ca52398df2128491c53958dfe0a029c9c20703b210529c8c6f9093a48e29c7c8b5118526864e289a0919325a4464538da51223124c5ca1313154e2e405883aa7130e3458c4957809203da0f6c27312ad078e0f6865903c54e1e24f92b4a70b1bac99bc6fb04aa4cda9c1c6b70d56089a9c0d28912c14dfe31386890356204c371863a9f8f18ac7e3537981c617dc0aa44738c5611ca9bbc7870d26020429185fb0a99192637888608a1f143c324525f9062497c7f551918412089a7f4cfe9056246429bac12104dd4bf634592fca56b0a341f9527d99ca079a92fc84d097e08649b4845724be4ad246bc1e50dca038c46b927d04494dae4058864a6d31c040ef8219049d4d9e1088465034a089a9b2c0e304494d8e2c186d6a6c306cc018535b91be08a29acc1ab0dc6204c47d5357906227a29aac6c10d8611524a6c70112994d4e37d9336a6a34a144ff534d812e023c018534b8dfe210441884b310f14d1e1f8842f268b24e44a1ca0f12854cfe31384fd0c6d4ce602480fa926f284c49b53378d421c42995c7e726394c9e29189a594262694331531d905620bc3a0531990ca219c98ac7ab261f1d7c3e7464d8d3a19324b3c96912cd285650a899193e22642980c07f03d54bf60d381e6a5e31bec44652ef904a4902976c4af08ee13c233bc701109a19dc43c52578762495a974c701098a49124a8d28d12a14b9631786d692a312ec22a84570786254291ac47724694b7e03f81e4a59b1c0496652d58e0212c44ee84d7259f0854018468d8d1a181438246778cee19fc966c4ad24890fee31583fa91eb25a447a52b98dd2186438752b78daa219249dca0312754ace0f392b1937e4a2650188d6a46b) (q (ReplayFast.packedGroup 6 0x37449a5851e837f517c5cd41bb837e00640dd54eba55652baa2fd45f29d63722a68d28711dd517e6178daf034e1b8c6e8934b1b3a07246e789111026362aa1fc84108ee12bca689234a633210427384ed263227a443288670f961d7c98e4953802e02a2487c1c504161a2c0d386e3121e18ec4cc89a3255623a44a982309b2b26a446f4d939016501a2cbc6870b2d147e0d386e304b6147c66081c9199624444098cbe8a3f1a2c0d386eb0dc6098c10581c5287e147c6d08d951082364c03f890f1016219422d93da8a3f071410581a70dc64b5448888d311aa202c95588b5246a51cc1138dad08b6147aa1fc1a70dc62c4458e891111aa2104a1f4d97901624426cac1c504161a7c3868d950c1e0894a2f8d96a87f202c45a943ea8bf0424a0f49038466240c31d4d959b2a1ba4930870d1b2617c4305807f1b2e148ca2f54f981c6035c28294f792ea004a4f3c0cd13cd2c4696a8b10a9eb1d6443154f38f6e0d7417754f1a88a176aa77c6bf0e194a9e3af92a69afb4a240f24d7b9af622046be54ed818e0bbaa75c8811b9d53a649b88d2a9cf019c9f754e589f21b5aa71c10f046114de29b883aa9b3128ca6c54e18db61c12a6fc80b24694c6642084e709da4c6443d54dd8cfe093aa6dc49d29b3041c11b54d7819a0bbaa6ac4970469534e0e281a903ce244446986ad255648e2a68c8670ebe27a49d7887aa99f1d7c40f54cd9102363aa65c7ab0e81532692c9462a98f213422a5471821251c42ec54c58d6a1672a61c10902a153060848230a8c7084ca3154bf80fa4ac2a5ec289297725d448054b98fd61f943a054b79faa3ed443081b5296b1d8428d536b88b64daaa59c4fd0356283aa58c1ab1245529643b88790fa211eca5285daa95f082c91c54ad9316175aa55c20b046552a62988680a83b18dca0e859ea94f1b8493a941d0c6d40f627e903ca94b264c47a8234a947237c955898b28ef51dc11854a1a55608d2922c47b2489527e06180f6a93b213443f549b8cf615d2a4cc7752499525e29285e6a92b492c4e68860a927082c113549186c64a42a47c57b13515236335867f040d522e2919386a91314743b085c6a90f093ca42c127025600c24b4c06b12d1493e291924ea323116c8c8548391d61c12a40c83d28ff1efc430547d878620224e0c991138151ee31d928528f326f438254778cbe175aa3ac5f5270d4f269e4859ca8e7124c10993fea8e31ad4118546f8dd6515aa36c8b5044951ae03f81e2a8d3211c43354678cf617baa1ec0e32879519626582488a9f13f4370854f27894ace9598704a8c7126c9ef546180a2146aa2fc1c502120794a2ed2892865516e06180faa8b319fc124490f921e18eaa2bc69f0e21515627d819f0c9550c634a880b0ca213eca18854aa8a720c4265887ea8a31674a27c98511c9513603180a8a49f0424927544b898a51264268878a88f21e443b847b0fa208dc2ec9445932223c2a21c5c100a21472a20c0c300a203daa1fd3d7044d50f637288b513020894a1dc6b50b31027604e85110add198e33192a30a9950e610c824ea86f012c0545435804e06daa19c8ef131e493aa18c65f03d5178e3da85e30b1950be29285e8a85b161c2e1542b839207aaa14c5230bad509e0268518a84b4a0c054542390ae1b5aa10d2ab0461507e38d82308b2f13f49e28597283b26144cf49238dc213f449193c4942f26ac50b541b8d324bc2a0cc1db0061505e29c93c4a82b1d8c28d54138b06179aa08c6eb0e25503e14292f50731503635a85d6a8170e740c454098f6a1fd2a03c7bf10c54c26420887a93631b940d39308912b22544d85405906221e2a01c6eb28031a7c38653fd8eba146a487c90f03c94fd606380fea7831b9c34c870ca7431edc1785389908221da9c3c57b0ba94cc636f93fca65b014c28d530989fa4bfe9e289a311424bf296dc5a30dad4b66374870ca5ab072497e529b8dc64ff44df9287a5124bf2941c04b009a192a93dc5250add494e2cb85d5131625fa927c6f527e948fe3d587ce9fcb1b8c9d04a8183be4b523b2c6f90ec927e637189f894271d4c984489d8d2a2272507c62725052836379927a9417206c5404a0390524e1a4cec6f91339004613a801084ff1d9c13f4a018dfa4a1a4fdc68b247d27c637f93c093df0e1c9c4468d8de61a32244c757091127b613992fe93cf09cc99849df84e64b6a4edc27124a5172e13985ca939f0e1494d49cb85723f924e2c27325b108d637c823492d309c4927450589e61412283c4f30a0d142627985088c7b189c31e45d78dea175a31dc6270c7518de313863684731be411c42318df208c211bc6f9046d21ce37b88728bb71bd42ed45d58dea17522ecc6f50bb125264b48948926b25a449a49ab938a26aa473c9c511cd223e4fd888e935f28344d749c9941a4cb24b6ca0d12d9232e50688ca91f3283447c49b9941a277a060c9f1018101864f88060930b27c44c248c793e2231a451ca03114526de5018a009263280c49849a7941e269a4c0ca0f130124be507892e9353284c4d44941942625024adc95b13dd26d64ad89da92eb256c4ba48bf937222fa454c9b9115125664f68958919f27b4467472594161c92444ca0b111126ce50589e69173282c45c472593921c924d8c9cf0e4926be4e587248d7326dc35c49ad93661ae24d5c9b50d71) (ReplayFast.packedGroup 6 0x268c45093e91ce251ac59d4a198816104459e80b913f61a2c0d386530dc618ec4d188a1273226643138e411432349c74c8e8903921bd47888ee110524c9a50cd4110c263be24fdcb3d1e0926ae30994108ca72cf43298f0493430484125465388161044a9d8b3d0ca602e24a4c6e92a9124ce22d84f08ca7069c371880b0dd64bc4a2b92350cd619b4aa686531d1a39c47338e27042211949ed894500fe126424d8b3b1bda52c467946539016396437592f10cd655343369235034e194c75a8465076224cc4a2d011218924ce75a847b092634ac12482152a89194e978866d0dd648d4a2b81a70dc6203c329847b092a092474b82090daa24cc43288e32751194e0e494570d16189c0e88e970ca626c474e4653a8ae3a5c41481c90e26182c3298ea0926720a437b81c90d16189c94489151146505c4fd41d190520742407c829039254b40e58cff03a30ec4a7e41cb834e1a2c1058b1481732fac5be8bbd017255845be8bb517d606ac3718a31146a1bac978943f0cda1a0c5fc92cd0c762e34a75899881732ed45de8bcb0762119410881ab0dc6189c51989331016203c40a86eb25e2515c335868317ba55345fc86f710524f3441f8495129225144a389ab1432268c49d88e710e64f141f783f104561dbc3d284ff0396074405c889492672f2c1d8846503561b8c1f28933134218ec34192f0967b10442058d97167a556c9a28be90356204c9bf89a3126a2f2423283e52acf0ec45dd534588222cf49a292f10cda4b345c55345967a10445f4955b1b2e4dfc4cc92ab08222cf42059345177652bc5fb55658c261c4aab1c6890d262f5aab0c80b2abf1bac91a555da59a19b4978555b967a55562088b7aa68b213425788790cd64bc259ecb3d268a3272aa6c8412a994d162058d97167a204c0d4934519563a64aaa55598392071460055558d2e3194607882503921be40f48c8928ae1b6448853458dd6208c37b869728ae319464481c903d133ae412882318d12cf66758b3d1b2e102c74c8e7d1e0e0724978866d259a4d1475254b1896a4056090824c9d335164388866b0cda4052675cb3d1a36082c34b8d97034a4e6446992ab27be11ec59e840b25e219ac4f48e7d295e3c1a59ecd97034a1a5c205937f1346228459e939925aa33c259ecd9708163a64299937f1346228440981a50d2e1bac38987110cd619b480a92cd167a33ac0e4954703d21bdc37a8b6b0c263bea675d37f134623a445089990dc6204c3138ceb16723a2c73286190c261bdc108883f1ce6523c73b4b3d8be214cc9bf89a311d2228440986970cba2094411883719d62cf4a5886191ce53a666cb81a508161bac9bf89a3126a26644a0881328ae1c44335866d202a4b3473795551d32555e1d8846507c955569e68e94a8b31b0c36084b928b2397e25c887899d71b8c0d2890f03c64d9c03f8e5f259a33aa9a2d503268a4f32aa9c4b50499554634481e31f6e235416a92852aa2432aaa7c6f5264d260e93a94a71306392e4bd854990721522720c69f0c361c526cbcd9718a9198e37a85230cc5365e3758e4d2a761044205954f1c4a2ecc37192f10cd61baca2b87130392069c6cb8e4125aa244446a8e2d107222d410890cb044a0b4416a90bf02923eda720c1a70dc61a243138e411cb6392caa8c8390c75392e0e488252aa62662720c1c9104a17c434486272aa24f144cc899f2546554c7208b310a92184c2918e4aaaa71bdc4d28e3d165a148c3098e46aaa338f459684fd0c32390a08dc689023618ea6cbc1a70dc621044f484df1b2e2192aa7d235101638945d993b78dc607249db554d90ca552e26f89e8aa93186438955478d2e01fca155545878e4302a9cc1cf2a71550e46d893caa83043ca78553f99c62ed4a8f8ff124ba51caa78d4f10471507637084fd283954f61e890c2aa7710440dd553989264bba58ac1cf162a4ffaa9bc8132a6b18eca99d50507c946f683582ff237954c675183b11cf554be3368710aa5b12542508cfeaa5754b4a9591b3062a412aa96c2f506160c24827552b85fa0bfc830552985ea0c3418491ceaa4f0bf418091eaa0bb0bd4185905caa4b1ccc40f552389264522a90cde11c5a0b6c6c54e239cf6204c711551d8d1e54724ffcea30a6f220475441e98c4e14dc4cc89a3250a269445089ff03d214f441d4b89971e22045c44bcd978e22045e64bbf977222045df4e699cc6220473449fd838a2c549ef493f9086219a329c6f70a4622b449f83f10c7b0ec475845378c4e194c31e89fd03d2234c45089a5141214da4fec5390a8a26944fe883aaa3f073c0e48b8caa3b1a2434b8be68aab15942aa8680aa371dd43b98680aa331b6c31d492588c624925ecd51b2a321a3c34b869317b1546e342868b0d0e2f62a8ccbeb0d223c02a8bd4f5139954564c0859caa27543472c54f58eb653d2a88cbf71d164fa4783550f83924fe2a86ce531102396aa85c1c903cd542627e93c4aa0f07146795505934224caa81c49525dd09f649e827d03cd54060e494ff8762125441494fda79a4d141f854fb976a4b5471341bf837e3712a68c1a503cd06fe0df8b9a8a3f22d411441bf9b5e06fc28f8c2ea8bf0714a6894628a3f1a2c0d3825b04c61b8c58c8cc904160714487880b0dd648d46d4851f28c623b447788b5251208940f280e300fe36e49308db28a3f))) (q (ReplayFast.packedGroup 6 0x348c7428f010dc61a2c23b8dcb1d5a0ec4492880b1706074424a8f0e970711dc4f4884128b221ec33f882b10c21eac12483c9132a439417a90dc97031eac92449258c7654144924b37928a137c27584ed126a104429b89fb2a76102c348845b217e317423b8b37167628d45a24b37966e07040e48b3d2962135c6cf8e671bda0bac16d90bc966f42fc34886df180e079c67f8dab11aa4a2445a89bf045a4cc406a82f9062617c40c390bd219a048450249458a6e349c49a80b90a6e10444fd8945166e095c78581c90d22534494489bf2662301c758923b1e0a3bbc5c686f129bd2cdea9d8537082227ec519d0c308de373a4a2c40b2a7602e429b841113f624d47428e7f0d0a25142378d9e928b430c277825721ce317459d41d1839207447848f0f1d6a1a2c60341d1839220a40e88ea7171a4bf45198944926b14dc49a49ff8d0a1b8c30180e30e0a28344de86b513024a142ce8d930c7524d62088bf48cef037ca7c4537882202e4a8e840b0cee24d429b84b9095e27fc68c8cf919da28d60e48c0693ff1b8c9bf89a3114223a49b392d519cd14de2058411017219dc49a84e709be5474a9d8a35095a14dc371937f13fe268c45088e926ce4b5473145378a6e39ec6348ea28a6f069486184650a6d28d605c8a351a3e220468c4a358816104405c8677126a139c9bf89a3114227fc96a8cee93ff4dfc4d188a125aa2cda49ac9ff126a12b45c44935946a204c9bf81ab177e268c5e689352aad27fe25c84af170e2e045c1880f90264dfc0d58465076254ca33bc411017254ec205880f08b613b427589ff10264dfc0d589a3126a0f9433b8e6125da559c5e44e6986160c648774e618cee203c22d840b082254ec05c84ed09d627fc40981ab26fe268c49a83e5177e0ec423b8bcc8cef203c20584112a7602e427684eb13fe4dfc4d188a125aa19da5b7c78b010e2c4645489d88cef203c22d840b082254ec05c84ed09d627fc0d5937f13464a144de88e911421b8ca8e8b6f0cee5384aa890bf045a17c403a814f061603540c58b108cef33bc33b93671cc5365e1cc875126da247a5b7d37f134623a4371847726ce39a259bd37f134623a40d586e310262e349b38881038239a49668cf493ff2cdc5b78a352a3a31a423b89fe98d3072460394ff1e05301e0d286df15c52cde22d951d13d211dc41583c917d2069459b953121812cde0d2884110f627a433f90c5217e430462e8c0719da2cdc73084d72962109c3fc90bc980f0ec47524ae3a4fa4d9a407cae3101e10445f4480f81722b8c77f840b082202e44078ae3034a547436f8c0714321bc46344c9f8bc21882634ce7d1dd2072430192b2980f2b8c6348c0698df031c99c4c6996c6095c68d4c5d8dbe31740f1814f02921c1493c822c98bb1b7c46a9289116a26fc116814d2661301e571880f2a76104460381a521862fb62378dc495c754ec2058ae317da54ec20886e303564dfc4d188e909aa13bc0df846f21ce0c2c1164ae3901e104405c953b10261b8c0d58c0726fe4a144de84d5143227a4335867b104220ac08d8ae31462440a571c7830de2547440f876317de53845c58be10be217fc12b86030ada2b8a603cb8b28b228625f6d37f1346228496a81ab218611bc6ce480f882202e4205880f16de204c0d586e31d062204a884b6f9cf62204740480f882202e44074b6591022fda407d51d101e0724a6888d5250a4dfc78388811dfd28d65f3888117d9203e5fb888117dd02e6a9d8411081602e427784ed09ce096c4078a3516de2d946788b8b0d2e0724a6888d5250a4dfc68d4b659822203c5b28bbb16e71a5c0e281a503ce2354942937f1cf92d964078b65041613545b994af11da4a149bf8be896e72fb43448813035628c447d4b65839e082c13184d50d2e53440d28b1511aa128445a928526fe2d940df846f01c2088a5b7ca3508161044a9d80b909de13b4273880f04b6327c5b98b6f1816300460986972ab2204c0d488250dee24440f486e1180a49846034b738df231bc6308b7318d21a2440981a92ab2208c48881e90dc231749308c5e98df34746378d9716f531be40588132abe31ba6cbc697039e209437c8c9d0352534c48881e90dc232349308c929a3b54e4aa19472946b28d462a4cdd908e115251ac411146a2eca594c6d110f528d620580b904b62ca451a8e4c993f02e427384ed18231bac50c4b3184360f2a594c1c9038a337251ac1a70dc6102c208953b017213bc27684e7101e1a5c12d81e71222234c46a92ab116a338420584112a7602e427784ed09ce203c131820b0462089451a8b29295e1bac50c8b30946b04f409f8fb910720b54876480f84c6096c4078bb51c9e315ca7d8ce3165e2cf437181a711a6235410592ab116a08c411281090282038c09f8e491c8a182c875480f84b613544fd86eb1432203c64f8c6716fa32b460895590d1620a425081e729a643ec519d1f711a5203e51a8b3d1466211c68e86e325fa235445a93671cce203c75a4d1d9cfe3c2468e8ea709420742519cb3d10ca202c5c68e7f1e1228cc68e4b8d8dc6244259ec1c92a0d28d65de8b8d17f228ce25090fb146311bc0df4a1993d221044158865299e219a4fdc9fb193e06a45be49fb834a06ac5f5465383ba506205ccb3d1952102c2088b3d0172194c4fd8a1928de1a2c0d386e30c76) (q (ReplayFast.packedGroup 6 0x15f606380f88a7b53dc283453b8e6a1cec3fa43b58e521fd216ec2ab105e1df443f40c181822c54a8940c18a7614f405c86ef1c8a396458a8e53055a0304086ca8b151250fc71640c18dba073c412868f0c662784249821328e6067c47788f1255626dc944893b137607ac1f983f10e0a00dc02d83b50c0617fc04388a5114e22ac97c88cb136a06c45dc880b10761da44e5878b0e3a222408682dd01b615f4060453d88222eca29dc41117662c5472980b90dde39140e78e59104a2a2c5448e43287e38b44f0849328e6067c47792ab137614ec2398e3c8a771a3c94481eb136e1bbc5448a8b287e2104379853b10ce21943e687cb1016206c98c931d0e8220ec43b87ed0a7a54841768f3f114514ee94481eb0de613b426f8f5118aa228c29d93309c8b102c7124e3faa2a26f26c9c45108aa08741774b158172104420586e70d323464273825b04c64f042f88b15176a389c62b8ce3167a2cbc1058e3f24c2183c6c98e451c9213ec084864b0462067c7114e3f965e338c5da8e3f1fe21a540f5953f11a638bc955898b29b648e49278de31cba39847244d93841617c4930860f1c8a392407186e50af61664084942112fd2c5668c825b19c2364c20584110172346413186e70d322c540cf864b09f638949e084e71ce22cb4477928911da26040e78e8d1c7a1a4c9808bb29d0323c44c888ef0df23a02746c5f124c2183c7218c551c8e038c37292749ce348e47384b159a32098c12d84e70822102c58a4e818212148c4518e7b8d5e175a58ace25162a33845d981cf0d2e079c46992ab1b2639c6a3981cf272208c47388109165939c67168e5b1bc2391c730c7ef24c52c566708b151765388e47680e30dca51b258ac4a10d2e2c546c9c20b18a9347e34b81e69a33506c05c4c9b9f6a326c7ea480789da1c42402c3c9100e201443c4ced8432099a673cfd51f6a065464dc053036d31a636086c308ad318e37789e9108219ac43d8fd50fce207498e4c5d8dde3f525f9c2df05552fb6071860102a12fae31184730c412f9e2c5803097c71b4c12744738d3611ca5e6c62b0dde2f2e42386d6978f1a6c2ba4bbf864e447a5dec7310f212ee6377954d0cd63f525ccc04f00a2192a08ac93502292e363ac82d6822b04545c4c935049a092c0ee928a970f4c7443e411d822e04740184b83818604ca5bcd013120f21e4995887a83a3213448340b983a2104405c8bb29483095c25684f0930713f429186db130524f627d92fe9023086412541cb908209f472f887b0f561d8498e40b9839602e40e88e528ba312e4a8641cb83a239640e581d11c9914d64df93308397074420581cb1c4909f64208a4110c5072e0e8827d102224f462a805f8392209436d86270d221bcc0d392d50416072c46988d52512127495589a5116a4a144df8231044a4f14a7085d100be02d402081410a6a164c0898b378a0a27ee4b688ba927b27ec49e81d119c124f60e886db097224f40d392d511aa22d459b84ed04ae28643788b2d13fe390a59bc8411cbe19fc25c94590492464450c4a4190c213b4a2c411f8a5a047c2f449fb83a202e4a89427d84fa069c49ec1d118a909f60e8840b2a1e38920e8c27d127a27ec40986db148206a49f4840b03a23192520c1d12aa928ce39c881e946328c41eb953c946343041ee914693f7074464e493d83a232a249ac21503b60922492c6f1246924461d88cfe84fb074405c827d194914dea5d850487ab124c0e79539042624f446d823884fb074405c841116f2074405c953b0822102c1ea827d1936204c0d4884708ee318c60681c9095a086448884550db214dc91a427d993606a4a8e827d124a079c469893718c6329ca818c70924b0724631427d902606a4492847b097233bc67d81c904fa4bba492c1a913d2318c638882b03920ec41e4891121821b642768a1887ab02e40e8840b07aa318c68e8c7087ab02e4205841103a20f5464d4537a54e219a1eacc630352071440989112a3a1b64a698ca714862904a1f41d18172104420581d1041614dca8e8925146227ec49a81cf07aa06940f38b1511aa1284942937f1e050f560e78bf317ce1b8c0d583d4946324d40e78d1d178e4ef475149fb895e249429b81d101721044205847714321b64a8e820b126a27ec5f388131fca11bc5cc49fb839e082c0d281e711aa22d4942822726fe11bc6e14935977239ec71181c5034a2e32492c4110a6e24940e88935017254741058be91fca11bc5cd49458796009c177493590262fa2492c1d10dbe104405c85372a3a082c0e281a503ce235445a9285044e4dfc5f6453783a2082c208840b13f614dc36f8925177a39fc0e28691180e079c9fc8e6711aa4a244059235116a4a144df86f1044a4f1499885931ce9249620881d1045e547c29b86df13f6082ca9d8925126a1a440f388d5146622d49d44935924a10440e8822f2a3e14dc36f89fb04162fac34283d517f221044a288ed126a22d49428be3044e18ec378936a928b1044a39939117962ea41cd92ec924b10444928bf4926b1a1436f88ed255622d494289bb044a4f142c9870487ab082c41484a1295e23b447788b5250a24ec31d83d507e124960e8822f0822547c29b86df13f6082c26a869103ce235445a8a31044d14de05c8f0a83a302e4a9d8411081614dc4fd8935128a13b427584df166e) (ReplayFast.packedGroup 6 0x8a49c7815494b344ec1f4910e94ab0b6c894910d064a13ac891463da69611dc31e810c947b315c63a83b118cd18f6744863d1cb12446671891119e524e672a8ead07623a12086c9e90cd64bc49a58477100a116c41086710cfe210443d86ff021a0b6495d87b705e202dc176899509ae0d2c36b86ef017224e451e8e891d623c046934a3d947a295452c82771971296613e8a5784ee352252aca5719e239941098a5494af09dc6a14a558d1e31949ac8e7c947b33847168f011c4924e650d8d8b199236a46ce827d842654e42498938821b13ac08641cb83960c0417f90728397471418c904c821b04340e589e90cd64bc49a58477100a09f420880c108522e746188dab1b96367c51dc1c914731a44603427d839627a49a58477100a210443d841904fa10a46969137055e4442214c42906020bd48ef4a27804e06f2214d1c5061a46c213ec82f0cfe19ac4208271054a0aa43f38015004200940338429263904360e589e9105e19fc335884110f64d2c086827d04e20a9415487e7002a00840128067263a1064214c207037a1bbc548427d821a072c9a58477100a289c275827d238a46c48c0830d145109f64f484eb269611dc402827d23be467c17a8a2884fb13ac23b882f10824d2c51e8a3b14721e643c980a10eb6218413e86f101fa10a46ce8da91b1634746644a3d904219ac33f820714aa067c51d8a390f321e4c287875b037a218401386d90de2025c2148a3c94ab067c02781b5085228ec51c87930eb6218436c8a3d9b8a43746c54a3b860234b415e82b3231928e68ee919d05f628a61578d2c944f04349a58418821b072c4f4866b25e24d2c23b8805108221ec2758411017203043778861144e47048e291b114524604192830d021928a611690a1061a0cac0864a27a696210443d8477100a27a40e5867f09d602e43778861103a1044513831b063e09c411682dd049a008400f86710dfe28d410f87b4863f28a418f8331231928a68ed831d2331289e9a5884110f611dc40289e90cd64bc40e584eb01721bbc430881d0182104422d86710dfe28ec0868f0f246e289c5148a350e761f943da8b991472476c17d92029473082407f8115043e00840c981390c9616c40c48075147233546f484931be528e651e8c3714722e8a51eca3d14722ff42498c38947b2dfc2498ba494731b7c0d293da946b19ac7a88a5d263a009458a4a2994e228f45398a75146a28a2513c6ff0ce248dc33f866b29621f9c7a88a5d01fe06dc10f936f0c95043640e86ef0cd6289c6bc87e71ea2297498e81b70219289e5308a59144e296c51c8a358d1e28d251dd34b108211dc40289e90cd6072c27580b90dde218440e84110ce21bfc5258f0f147635e2525d237173203da51dc6ef13d219ac9a58477100a210443d87e71ea229740db864b09ea318c01480f7085229920e5d34b08ee072c402912487ab19ac1ea41cb90be216c420887b0f5627a433581cb082202e41eacc9b1f6a1d8452e41cb89d6217c9a58477100a27a4417882b0ce2210443d86ff07aa00a401592371702072a1ead34b083213ac23b880513d20f5404b81cb839610a617f8f3e8397210443d87ab0f9e1d64275934b08ee20146968a3b1b16216c42f89e90cd6210443d87ab0f9e1d847da84eb269611dc402845b0396286c6648da90852124c6cc8c25147f1a249ac4a3ba3b60af49004a1b9b56367ca918cca87ab13ac42f885b108221ec3d5934b08ee20144f4882f105619c433f866b0dfe1f343c98f5114ba29ac50d821f0dae16e427c85831f6a2e043fa81bd04e23c241b682ff0206295452d8a4b14d20f5452c4a1b8dfe210443d89e90cfe19c441784770f561f347a88a5d14d64d2c402882b049a43ac50d8b8114ca2ee45444a1b89d6217c42d866b09ea3ed40de8f0914362ee451d4a1b94ae28fc0708a1a9e13417c83a9071204e0bd441c83e31b1929ae3d585bf01ee087c52fd0eb04992976016802f2639025e33f866b000e03f407f8097040d072e278884110f61eac97689e90cfe135c178893503964044784904c839724d4278885b1476072c00d8a5d14d241bc51c4a3b803a297c5358a3b20df06f440981ab21f1072e27889e90cfe0924104824d10b619ac978884110f61eac417867b03964c743ac90eb193e15b48378dc8a1d752c409187f4a0df373c8378b18a1bb204c08d506f8d1e30bc6dc8db31b8a038ca594bb989d60b6442f885b0cd640447878bb91f6a16f4003501185fe13ac17a905f0602477c42d91e107c643947dcc04f03793d4600d801d26393c3e787904d1e7f0bd482f4f0f85fe3c2618591b09e03073c109849323b60fc483782f9127324e44a1842a92d31b94074822a845b1df44b4422384461ab41164ea38ada0b542b74b15836e00c4086c4f50c950306060810d19c12a4640e8860821b2c5472980b908222a24086802f003a13d45478881152212e44f486ef0cd63a360db864a821b043472c4e718bb21aa4382410d962a394c440810d0972396a086cb15081602e471295130dde27a4420866b10f604343d5931d03b720743b08fb4821b210443d86ef021a50fc4f481db10ce4c7427687e70f6e54846f0849122513916841883920f92fb616d912883b7207413e41298cfa076c0ee81290bd1278625c8114825304a401848a780a2516a38ec07f17d9))))) (q (q (q (ReplayFast.packedGroup 6 0xd4405c82a4980f21044f4866b026e025ca7a83d5105e20ac33d887b269613c405c8a3d05520a9400a801f0042019c3f793190dd61bc463480ff079e02e4a958d2d17da18842ba900b000a0afc9044b4182be05dc2f447e7905e0a9415487e70045032e11d80cb025d295e13987b714ae0bc2589cb13184e038c6d14a858b6e03f2538c34b1b262942537c21f0dad07de0fb80a68047008c012931c94bb2974184830d242529768f8831723c5295e015931c92231a14a3d43d587aa295c1d889112696367252bc9111b150f5604b83af07aa4d544888da894a7094c1244a3d86ba0a9250cc4651fc9282e071815887ab0ebc04b89e90cd6210443d8a1910ce1eac5058273151e13d432583d5151a29421eac09713d213c40fc83d494170ebc04b845113d2210443d88670f5619ac50c813714ba219441786710cfe4d2c37f8a3d151e0f54012802b09f21b5c10f825309e2093420889db06ae282c52b83b11531282e4178a0b150a29bc5388a52947b2a2404b934b075e114454a83b114ad24461d7809713d220bc33d86710cfe19ac420887b0dfe2a344888a1910ce04dc3d58f5114ba309451e8aad073e1f3c3fa860d0b061b5c2f4816721d64f9a556c4f12a56095c91b821f196128f6420887b012e2d0448883af151a2ee46038aad184a471c9a58a3d151e09c48c183e9152928f6420887b012e2d0448883af151a2ee46038aad184a54ac9a58a99238e0ec451e83e914de0d448c14c25908221ec04b88670f5609cc178802b151d301e210842506120c548318a5120a12ff6305870c96830ebc546891114ad2cd613092f094af2a9c5548a8e927324e407480e11681244652b89110de21bac37783af151a025c7168c731d563a945a18e9b165706ac4ff4a5792221bbc1d78a8d012e4d2c5f683a114ae38b257ad4f50f252a760d389fe94b30bf481a493995ea039463649118de21bbc1d78a8d012e27a49a5891109e22fb405c841903fe2ee449c84630842119c5788c4f182a03941c4906292731bc4375867b0cd6210443d952b04e61edc1788b1500561fbc98e862129ea15d4805907b0616479a488c6f10dd60ebc5468097108221ec9a58a5112222ee449c8a590fde0d5c1a88621153a2ab48e383e923052ab62138aab85fe41da54ecaab084e41dc8578a9d241d2aae82790a323962a76555814115e5296649c8a5907622a748278aab15e6039462f4aab81d2038459a4a9d884e0b6c83b8c3701d2379a52cc93914b2109c16d9077186a03a46ed4a59a38e413c52c80e901c22caa52ccc350922311a49cc4630842119c2128af1189e03948284911908221ec1d78a8d14a2244404b89e9105e4d2c1d0839f054a24e41d88de109220b6c51e918508ce0a3460a4a3d89220b6c8e349398de228f46238dd51c42119c0748938947b1bbc2318deb05b624e452c91d310b20c648e7493985b6471c827918302be0cf48514911875e2a349a589111c4e2a6c7338a9d08c62a3c51e86d90dde1bac37882111cfe3a1473a81ab0d0a25a4471891507b218ea488c3af151a025c9a5891107622aac5568c75151e1bbc37586f11d4e24e474e81ab13fe2d145f683a104ee352a5f6c4f104ba2e9605c8418951f025c4f4866b108221ec50c8867026e4eba546c09713d219ac420887b08aa11449aa821d04e61edc50c943f05de0f5427a834b0c9607e49764911875e025c5478a8d12224d54a1f491198ae025c4f4882f108221ec9a58e2f08ce24445288ba5165e03845dc904f084e41da5dcc09713d219c433588410dfe03f43788a4b14312e961d0839f1a7e378c152828d09220b6c8c249119c5e119c27889111747030420c49119c5e0844129825d04c22444597893928e6038436f851f8a3e23b253acd8d076236aa539c4930922333a1eac66b10821bbc09b83d4812f13b404b4a35a46e0b8209bc6ef103a04dc7da43d587aa00ac51a4a55a4f208a2086c8b528f1025e9a580971c4a043404b8a732696295252cc8131cf9295613b8d4494a30d2c58a463da5761edc4ca86d6821b025c53989e908ee210443d934b021a18f420880b9152a2a641ea87ab0f6e44ec89482fb22c918f61cd8b151cca2fb46f5410da69627a404b8a7308ee19fc420887b021a0e6c58a8e651bd6125c52a8cf1045a0932086d34b13d2025c539810d08ee210443d841101722a5454c8e6507aa109c3d587b722460c34898409794ea030453a8a730c7a04344f48477105e210443d934b14b20a9458a809707d25484275917f061a462442d918b10720b948c34097908221ec23b8a59162a4d2c4f4882f054a29d4539882b0ce21bfc88a8ba309d610648da82af061a0c2c5298a5123aa414442f8b81246e025a5d1c4772a412dfe6ef82db1c552c563db82ec94b329d4539810d13d219ac9788477108221ec9a58e5308b619fc69e8e2d18aa1b7c275821114b233842499473227623b4185851e94b30934a58822d165a0e2452c4a7594ea04341d889e908ee19ac9788eaa94eb043423b8a7516290f563778841263a20741ea8860962b0ec46394a7594e609dc53a810d076211dc6a44a758c7a1a3c08683b108ee116c4f4867f082229d2548c301219929d636f8bc903920694a6888d5116a089ca498209049233f2539ca7308ee36a2539d34b021a36741d88d8a94e31244146911494b7) (q (ReplayFast.packedGroup 6 0x1c0468884971d25419e6558ca3110232a27b4c77d05493c661a188711c353c564408ef89a0301ac1514cd19a0233426fdcdfb1ed20ac478c4dfb855e0aec78a4cdb9bf6042458f4cd18dfe1c0466d8df9091e334266dc6ff0e0212042418cdaa09b3e141578f6aa04f019c153501180ce0a8a7c5c777054d3db67c582af057a3db27c5cf8b05663da27fbc13d00b202127f2d25910e53f769be8f009c031d543fe88169be31bfc3808df119a6126c7004fd180b63a726b9c3371ae5340637f8701091a122c23f8d009ea3041c0858d169e7f1e9c1714f098ece1e2a780c05d06823a72753c05d1d3b1dbc14a4e7f8dfa1bfc3fb4e75818604c2715c05d1fb9389e10586df044938862fe8d609bcf1a14a704ddb852a37563c58da3936a24326ccc06302610fbe3be930287db0fbc33083ec9b2703341ad82ee9aeb00e41424d6580e201ac2f440f18f6203c26afd2c10f89350e02e8d429a970d8c1774d438ed234fe193839325c60a52679c0370a824c5c631c087189f25d445549a1896a2682608c6a104be4ae25f6c5230bf2175a4d0c25713412f660969368880f19fc43b88790efa0d9c20382aa965701240ad945a955b2ab476a85f91dcd2ab62fa85ff1dad2a362b1875d009a1472535c5f72985299e31d927f26c9299633e8559040d297e343941c94af01ac16e48eb8caa197c38288eb046528a60ef84b104ae09324a2c8250f0e20ea3f3d061063247aa04bc04d0eba158c28d405f82da05ec2e1401193d220ac04b801110c61f9c02f872d1082313c43343d586960bba008c0110de20f52008c01107ab1f9c02f873b0e5a1f3a008c8410dfe1f9c02f84f913d219c436b872d10f6004452b844d1519004642080970dfe1f9c02f84f913d219c436b8865003a1cec017802b0e5a20bc33f887b26960f544a2801108a229aa4a2c0f704ae087c008845087ab210404b87e700be27a4432873b0e5a0f54417934b128a004467149458fce299c02f49118dde1bc4986431f84e609c413a831f2382460419291b08fcf1f9c5328273012e09d4228873d005a006c014872f07aa27a441786710cfe210443d86ff19c6244443387cf155a05cc5354911803600a437880fe8fcf09cc13a83d5012e0c146718a64860b006c01480f680bf210404b8c63143621ec182894509e24c6437587ef13d220bc52f80b915ea260c488861d00be1f9c9a58bed201603f48f991af151e28a2488c67b0cd624424c1c7610ec6218a02fc097128a13c418293190dd6210443d87ef18c6286c4f4882f14be02e457a867b0cd6017c488c5730ada05ec310405f812e2514278830526321bac420887b0fde318c50d874314be02e49a58b2b1222097412b8bd90f36319c4c18c891db62f6c737805f1db9260e3c38c1d1ace35846b18d5d01d217fc4c149119082025c6318a1b128a13c498c86eb0db2297c05c87e72696106405c81ff177234f46b1881312212cae04b894509e24c64375884118c6286c52f80b90fce4d2c5f6841903fe2ee469f8b0d183e357c6b48b2b1ac92ee615e82bf05663f42182c841012e318c39489e9105e251452f80b915ea0c14608886510c61d845dc4c6d862a41aa5dcc097017213c44f4867b0cd64d2c5dc4c119082025c39480b909e227a433d866b26961d7c3b1886717732fb420c81ff0ae6025c4f4882b108221ec9a58bb918da319c6c98b152a550c1652f8945060a025c9a58bed1771301e60391cd05ea47a2603c30905fa46e25c0c7b729d92a3e538907d061647a2538c3150612419a182ca5f128a025c9a58a8f17da1bc41824a5f8dde2a3a182c097128a02e427887e707aa27a4415867b0cd6210443d934b151e304420c81ff14be0c144314a5f8f5631b49aa91fb20e22c5418a8cf2860b210443d8859103e1d8c394857318da18949aa91fb240e3fdc9048b15060a15046d94911961630746b38d631aba180c0d58910928b210404b8c63143625145c04a1b8de21f3443349458fce318c4a2884113d219ac09b809729ea1ca41ea882f105619fc43d934b07420e7c6038d2d0fea297c547841918da4d545388a1b19e64eac05093f299e7470c8ce91fb2402108c1988d7498db0f2c1e4802705de31a2633cd2d2756373a5c0c7e718c625145c08097108227a4335813729ea0f5433d887b182231b43b18c6698db21044f4866b026e025c60894f507aa19ec43d88630ec2319e63687ef07361884696856d2016466c159920897032e0404b89e910564d2c5478c6907912e06631884113d219ac09b887b069631b25a0c5e90fe925166318729012e27a4417882b0cf6210443d8c6717021d7c43286bf128a2d0407e49459082025c633875f10ca1ca44a28c6907aa4d2c4028ce399c646fc18a904c99c70bf417f906c999f0bf417f907a9963472c18a9054928b210404b89e9105621ec9a5894498db02e41d34c678e520f5404b89e91056210443d934b10ce1afc6338c6d128b29c41a5894498db31a440281ca98cf27a4417867b108221ec5dc8b41873e2d043fa4c63812e27a4415884110f64c743d5886710c6313e377881e987330e418c8301209d30e683f82ff239d309618a82fd20b1301e26a825d037d0c168e1830524191f9e04b89e9108221ec9a58c070e521eac3f388670dde02e2603c9e9263a21044f4866b026e21ec9a5882f180e) (ReplayFast.packedGroup 6 0x572676a87871ab9571e1c28b2cab8b4d0436b54a1a9422572aafc6192abd570e14d841ca94704242bd94a30451570652a8c1cab7f23a44c955bd8f0e358aaddc689102656eaa28c0e328a24ef2addc20b035611ac47d5581890e399231bd5810c6d56e627e8636ab6f13f474a55b58af65692ad9c60f1d6d18de34486e10c6d149e4198526ab5b04242bd95acab6320c425f949cab5f1a7cac655ad846e5114ad255ab8f761632ad4c5f724e9569e1c2815485b30b6421855a58bee175aad1c67110ed568639387f487f71a641fd559f8d3e1494307856e878b13dc1e2498991922622acec84708ae0ba43e7559b91820552503c601140d566634c8b992ac5565e3078ec0ab2b20c4264887eab274ab40aa558f8df2563aac8c83110ed563e2bd81090bee536c118865b134e23b2ac6c60f0e19562e3ac8790ab13384c1be8dc8ab0f384c1c08d66ab0b20747ea55838c2249a2ac0c991133d26b64c889acaaff122c2408df2aafb0b7c154557b8e6a1cfc41a9492aaf31cb439a8790aaef546c3c84ccf8e6a13dc39d84f9199d1cbe39787370f2521a65198868aaeb030c5c9c063025d2b965c9808115c945ae27e916a978b13f45e255739306145a9c6c8e115e9055e9c68156aae31ca43988792aadf1d7c968556d8ad21e62ab5c0c3025d55a6397873d0f9d559e15182a500de0b7aab1c69907f65054900451b8aba4a0c28d556181a60bca743d2bb0dad167e3d882f08b37166c354859e9cc7398c24d84931d0d398e75784a11cc5544625795110e214ff62ad93fcaabf184c2c6555b8212175aaabc063014d50162599404aaab1a2434b8be8aaa31d8caa4c051261955160e294c0aa7f20c443e46678cce1b5aa9ec75f0ec21942a9dc7b105d954ce4208866a6371bf4292931aaa631efc52f552f819a0dd2a96c4af24c5125e24b9190aa4f196c2eb43c38786207aa90c5f51d81547654a8a990061545608494a4aa2319aca24550f8a4a0462a84c0670155541e2f585ef0a4a1892a82c07f286128ce3948a32aa07041c11a54fd896e0042a7dc2db086153e69418206a9c3005400b812ea9bf27bc1c58d2ca9b715ec084823129a751142eb54d1879a10229ddc6e12775533e419852b2531530e2649356a96333346e081091639480e9d791baa14f42dc17e90a6a38b47148ea9203084a484a8e2d4b1239e10848e254b1884e108c8fe549389ee18b4340547b99121e1c60e54798dfe18ac3778841246d51b61728759230d5196335867f10621a92a2dc6650ce6081aa2cc1d3033950be817830d204950ae8f291e70b2247aaa10c063009202aa046c6a3040e029420a408b8116000404641d783ae0254103541d89822042a0cc24b049a1b0ca9754178c2250ba9fcc84110f2241c3358136a7d320c441583caa7cf077c263824ca797184c38786690cda17a43698246a7871b84a844d438e6e09c4139873d0fe20dba589c2b71a8524e649c8b1284fb0ec413e53bd8dca4f0a876c1c929a1153e343854e92471a1c4914df182fa43b2688cd111be107de02581f694cb19a453253af85ea549a04ec69b01394ea634b942aa6db1b7ca4946b78ec61ada8edc2c523b5344618d8d10a6d71dc41724a3d8efa28f25fec6e917f9294e0ea8a52880f01bc20343d58f6e0f529a7c6972ac54d1612b94b0a657077ca3252c384e64b0a2e5c35d0b954c9e0ea9326a4031a649004b358d422cd274cc25b1d31143e34d850e97cf17b42f5852d17cd4c9e12992cca63718ac9a745e38bf2148c2ea40cf8dae033c2f152538af6494a98cc2190e02211c37886d6a5ff086412352e38af62fb2959c0a30c394a9e4408adea51713d427c93caa4fb1a643738fb49faf13e439d84f70e6a184c2f481250fe6179a667c7f30bdd2ee636a886694ab2ee452a82af05763f5a658cccf196130e60d39028984b30e418b8c24a49f112436b422b91d208aa481c6e31205464e418924e9c7f1b742fa857b1c7e379a7f6c0a10d4615ba52acbb91fda0ac48c946db8db629546f35279842227e2927c1d90d0149262328211044d48ee25c8010a4734cc493c9366920706ac1058902a41311ac904520d81d2088a904c1ab0dc6200a903c3d92181162e9d993d4823304642c585e8a4031b9c32546b78c8e1472216c4c3289110ae21686b7085527e634589f8a3f71dc43d987409eef1a844464d4b819a1edc6a54f719ee20bd41848f769ee33e1417e8f70a373031c0f684ab11a13e3e00a801f01f53e368dc8309062e3e32765c0510ec24c6a764cf8f06123e22762cecb1d8a220476446c58d8a1aec2b491f78ac6170a8f9c8811d9947c64408d26a31b386c7098f2d91023862795d18d1e560c5c79651dd818e07b269fc05d1a7d476e0b794e6a3a71cc417751c384e60bc439d8030a383006c07f51b99f3a0c347c251b1818e0baa8d7cf5d061a3d1a8cfc3fd233b1ddc152519b8ffa0ef2793d19b1e4e0c24795519b86160c547c24d69910a35a28c8c21327bd3a4e04f8268859b0b34749518d86320c547ce518b915223fa8c4c795230f1cc43e751819866220c6185147859e0eb2876c2d3075943ae2e98b60a143019c3be82a8a0eb15a40554c7f98fe320c4408c84a0e31ddc154506f80ce018c1b8506b9aee244c95f92bc9d271ddc03382a89a231c046688d110946126467b4d118dfe))) (q (ReplayFast.packedGroup 6 0x37946f188811bbd25c64b89143177e42624b8c971065e0d048874971a11e0ca4845418d88020b540c68970a1f30c0495e50f3808a4494509913498a7316462b888118a50f7e89c82af22250f468ff90f307be0f4487c50f3a3fe43cc1ec9102a3ff0f8c1ee83d723fd5a3600f8017014d067610a819c92e30b54a7a87730f25224e20282cc836305bc06ec0492529036e102856b015d03661f186350ea613cc06d828901b2004c4498975119e4c5c07481b081b3036406e89710361036e31a84f311ee23f447f8889119e25cc0d880db262d06be0c781ae8acb15943cc568b8ffa0eea8c5c75507c6010c1434d778076462c0434917817a35dc08988bf122d5a263a58286ad0f229c595856ead0b1b541275683891e1d92b40c2591c8108de08781cf046d59fe3ae8796a803186ca00530184be4d4a1e2c6952601025635183c5006202542b7561780c62e0aacdc1091ce2566aaffc26126a5534e4c592ab0416585aa27c6e507f649f40cf84fb289e088a9e5c613279523ae087848b046a23aca69542d81421a8c376850b08e6185caff856f03660f14079942c93ef063c31a87fd035e27dc40c497192e21422509c6350ffa284ab3ec76328c159ee2c485eeacf300840138132acef151c5aa56759da23c2c4428f10a3e759d48f98ed2aceb220c4438f0cace7005401081bd03ad08ae11589a2ace3073ca7f518ba3161222a0fc20b283e389a086c68f0dbe04349b6566f9ada59b66b388811add527612c929e8b8f21349b185830ce2171c2f0949cacd7131410c944924c619fc6a5824e989f313c28245d18ba20044a8654cda99a3622b34c9430855599e06682eaaccb18c431581bca847217ca1156639a7a1e1c71e54f98d3a06d4a7c566190020f22b2fc059006a04f4043565d8e92272cb27c50512da2412a97c75711f225b4b278286a9bb4dfc0d589a311d2088a067c0cf29b9295e176952f05e10b7610c884d1fd6352c22b41dd85ba295c0ee824e80ab1a6c02a4f578f720bc27aacf551eae1b5a097c5e70bd614b409740eb803e0a9a01ec03d044203aab2dc05d064e0a523f3d65b0fce0c24185907e8fcf596c83483150fcd596e18b8319061a418225dc4ab0976105ab2cc82907e5595e3dc82ecacab06943b253a593164aaca3b45d98af617dc08585d9274a4de2b29c6ef10822182b0dc193036d4ad641292b497472e8c20b42f3a72a20c417987b910ed4f2e09193cb04b21afc36185e90cfa091aa12c5fd284a19544dd961aaca3213443b564f8352141ab26c5450a09592e1e383c900421ccc1554a19842228623ddc7bb05dd535e3d894d6ac93069c4fe5647834e1d92b22c213090208d2b15c8310fde132443e561b846e08d432c961a9ce3262c95594708cab23c473889910caa176a5d2cba5082d4f2e12c93ca928b1a4c4a255198d0a5462a10c21b2c554f0e34393c29a23056ca1041d78d46075a668ccd11a2155863dd956083d31a540f44a678dc6299a525c62b149552de37794b69d0317ec74049b18d1626c2a59c687296524862f98920a8cf519c43e56438bfa3be2b20d24b10cd579e08495e70bb158feb1d8454a88f21e423d81090bfa1ab432c8655288e1ad4a78563d858e0eaaa12c5fd2c6542ae002852d2849407611682d69aab130ca4e4b09961201fc6aa4d59a03a05248554b0d961a01fc6ac563b8c6218bc1e55639821e2e9ab1bce77021e37aa392c725102d58d693683570c114c369868eb6ac67262c9558109281b08dc11a865f281958c61c28b38ab4f041cad3550f8c22543aa72c62d29c90f0e1e18454ac5f17242e285830c4558b6317881eac570f04a2c5629824a1834b13c5830bd525c64678970ab97160cae585eeac4b0e2c6ce56238bfa39da9b1c6fd26c55886289864aac3f16dc2d585e6ac3b25b44ea5471821251c432f85daa9ab084ca6a46098b061824a4b49c18986241a356c87710f21f4423d8e71046a1ab435a870513821762972c741251a4b92b0dc6ad0e09586641884b310f9585e2bd9477821251da738c8f1255626444dd8e70a9ab041ca6a55418a46084caa056158a561a02b09c46f12d1496692c8238ac232444430560f88ce36ba4a5c4bb129558360d3863aac17006c01681b6a61b17e47604d538ec24c326a6cd4d1102354ab04c301224d581e01c8751050d5816470958b249a218235bc0530d6d580e18c9140933b204c4ce541592b624325e2c64b282a3f525e1cbc51785045e08b9237030151fe405947eac03073c2438236abff1a8c0da8054abfb130cafdc88d0cd627a2afcc20b034a27f2a3ec81b28f957de15a8fd0abeb4aac493540b8146502aaf9cc5903523282af8c27504e61142acac81b2b2957be1fe8878abab11b4aea55ed823e4d02af5c8e912d157a629185f30a953216261926298b732149ca8c5aa56b073c24e92b4a73b073c24e9391051a4e72af3c99311ea08c2af2cce52731578e3d88994abc3071492e8230abbf018c01855dd81c613f450755db80720a1aa44d4890b8557663548228abaf186438b47258e4a27caaeac6e501d208a2ac9d5930469574e41894df899221e24f7c9ef29be2c2aae8c0e1045130de2458487186d573e035812e8c6f13f431b948a80ab14449418b9900a9522e2f9948aab2b2844aca55cda53a2b9aa27c57b289e1662ae5c66f0dad) (q (ReplayFast.packedGroup 6 0xa26230960e84434cec22341d7aa7a19447ea85bd0d3651820ccc35b0eee4c0a077c0ef1612020c03e8b5281df2b945eb40b38eba1472036c5910a821412006d09901de1dcc05982e7001a01b40eb83bb0eee0f8c1ee8221083a10540ec83f71e96454c3ad81990f2d08862758a311e9e00f48b041d7844241c40eb8ba284430eec4fa877707ee100c7a590910f860ee40218751229a452c2c88221054e007c0338fc30a8205142828973258e23fc4cb90f901b24494a79915084430d141a8912522a20c04835406d801a0b9c0369110835b1a8438a41998d462994340406d808622dc88f879f0ea23cec79e803d22420f8c0368283051101b618b8301222644342758057887611e201ec7990eb64fec40087932a361a6c40f400d85ce015c79e8f3b2222447402187590f320b942998733084a444c1ee843f00da445c2b192930ab63ef41fc819927f644641e79121083e1d5414488fd11fe233c45992c9007a40cc110800d08e2078426a841a807b16f4a36400d8442052c01e800d035901b60218757297a01b2212c4eb084901b6283806d0c66207c890443f9e763cf417e831528da443481988d1108e11342df43bb9e920fdcb1d405793ea1ddc952914f1eb63d7484b804307ee226c16682a520e21f0c1dc8fcb06360d141a8802100ae45cc8b6913122f64bdc2a081450eae02f42e9917d022627ec03642e7a18242ec1fb82e7087d02ce84c80ef0ee602cc85d83bb087f4a9486644218ba610821ddc9f521123ccc79a877711361d4417383fd07760a9c03380711f6e00e43e183b92192431c2a081450b221414963899701b2433c3c987290fe61fd42f486d110f10eee17383fd218a1d447998f350eee226c18d834506a242f48678301087e246497d8f331e6a1f0c1dc90c9218e16443e342e793ea42247998f350eee226c16682a520e23edc18d834506a2015c85e90cf0f860c0486481450ba6245a059d09901de1dcc1dd8777269202ca06cc5d30c0d02ce17389f50eee063c1eb80d91ec6426c7b2889b0772010c3a8917109e61f0c8ba85910d763f3c02c85410a0a25ac46e8889016602f489a834505d60a9420f83e725ad1aee3bb82cd00ce0ff4153831b068a1aea3e1c5550f3103661eb82e70eee063c06c82a5054e0f9c201801f2d16237447b87c305de1ca43c947c387ae0ebc87c8f431e820ee444b912a81b31d343fe89f50eee063c18d834d068a1f0c7a18f4111360ee4895863501b20f9c44540d99e823d0c3bb889b077244ac021818f20e2005400f805701b240d4509858f0b2244b40bb80f8913719b4201806e912f43cc2c785950b2240d489687fb82ee03f23e1d0f90f420c0447b92d3087e0b8c05e90948d770f5c8b4913521f222bc21f438f8d761b1c43042e7871e27d43bb818f0e861d743ad875922da45f484b83e30ffa1f0c18d834d068a0d448b2913122f61e9c05e842705ce4c4c1de47c387c618d4022818f054a0a9c1f380672d163f2c49488dd12e6225c47b8507035e020c8c544219d823bd44428efa8777426407787730842444c27583bb223a109642b879905ca51b499088e11c610eee3b9909901de108488984eb07ae0ebc21291210eb6105420e83e703c2076420483bb21f24af48868319086a4b0c81943bb87ae010c0c788f711fa237446783bb035e1fec319881e884b42643b98043116e447c3cf875107ae226c48092fb0f860c641809033084a443244dc043116e1d441eb90f9257a443418c9033084b1ff488f879f031e109420f83bd12564bec44d87c11032163c3198635222e1d74aa44425aae202da210c3d700861e6429984210e861d743ad8759222e448488e8635084a52ec2834e31a3e659d2212c317257910861eb8043116e38c41f3911f1e763cf41d78e57223a1e6417285330e66108496b892911ba25cc47b84250eaa1d5c8909117103e4a4c23983ff25a238ea212c289062a51b4819858f0b7a141488b4421883e1084212911513be443272bc751220538c622d83af082a10642729115084238c245bc771116d38c688a911f10fa21c472e8e3126aa57fca864e3b88b61144716406f801e0aa4037868083af075c3cc48939cba38ec4438e568ee742fc88787771e8e3d1407790990ee60f9c20183f7077244dc89e889326924512391c7230f81224e3ab818f07ae18d43fe888b91165a2a3b9d0bf00861ddc7a38f4505521064010806f03c2075c1dc8797227a1cac3a1875b0796451489b83e313ed03be077889321321014335867f040e1062077d0992176443c0778fbd006e1dcc172911d0cf619ac3cc87930a661d0c3ae875b222e15bc89083e30c6a141c4b988ff257a0c6418b9033222605dc6b9c4eb075922de172911d0f321e4c29987430eba1d6c88b912107c618d4283897311fe4af487c8319221a40cc0c6c0c707a903be84c8773221e0b9488e90bb211e445c02280ef074e063488a88b706ae0d2c84587990f2644342b4875b0f424464890859106024c5c9828d72916f42648878773211e445c02280ef223e47fc1d640ef8ee6423c88b82e5223a04ec0b2816f02fa422c8199119016a164c3a787990a6614144ba8319116e03ba8ffc773211e445c172911d09d6444c3a7804507ba440e18b935f25820a2284cc2d10596443a847c5632cfd3f767ee82869647051c2e98b22977f) (ReplayFast.packedGroup 6 0x4a24256943922e3070497e516598ca01845dd81a70d22084406b8a0c83a33a0c0e8914d1cd94546737807f27c250c28a6d23b1011452e7398fc71cdd43ce37786d683a33a0c59c8a5b18ca01845dd86df0d221c144df928912f626f445a84d504de074473282190496131486041d1901631940308bbb042211846c193bd033e39cc7e386ed2a0a39ba030c1d100c2426c74550c98de2572a52dca5b0c0a39ba0d6c25f0359074673687a503a13dde1c493b484a70754129955295cb13ec0cf943c94b7180cb11926d1ce5128e25182349013202474549e181ae3192489c19f26c920264408e888f4b3a244f0806180c21e9491d8e6c8f4b104c72f8e8288270184086c2551eed01860868e8300c224f459c4061821a3a0c35080610be20736375870c80c331944048e6d219239942308cf115ca043474186a1041601840e68deb25b239cc37280e3045243e446f8e7725561fbc11a810329de17aa0e6cc650416446407190f280c331944048e6d19e2082c030911901af03846ce406198ca202473690c91cca11846788ae5021a3a0c105886d152e296c06f80e101c6035c73986150c1639bc73b8523021258ccb2288df11da23c44a189910bb6556c3d286b30d5210c42178d8305c6063c4898919111e256c03c81cd0826018252dcdeb1b3a2024736838b027631948648e6508c233c4572810d1d061a8437f8a95153221043758a5b229639f409b8a4b08f2219c830835506a621dc80d867b263a04243d785ef1ced452e1c58c6508c2082c371913da76608a252dc84118ca082c54a8a9910f64fe43f78e7d1cee1b8c0848a5aa193319467888091cda043474186a104162a5454c884d21922ce4375870d0be2367407091191bd6270409b8e891cfa56ec7125119a18a4ab4ad35103918e569a52dcc651b3a58940708a5aa1f3082c07185f7294543ce38686e91ce5433e9308e72a1930434741893d84be3dda404c10d03a32cd4741410d99e204340e890988d5b0b6c89341d1a712432471294fd18ca082c54a8a990fa20744744868f10824d6473e869d026e2024a5c8e772c6e511c356893d16712026377881b10123c7c7ea493d8bf224f2864ce2518ca11943e18e64927b17d4737942d1ce514a62358e24821b33c474490c91cfa14a48678b39021a319436f820b1c4a1f0c49e8e6511da4aac23288b5137608a434680e31cde11cc73950cf9d12221c73690cf021b067c7128e890cf6319410580110f8611ec25b88751cca11949b6810d11be17c49558235020617b4b1b50cf8cd619fc74488871cda0974415882f152a2a6410380a110821bbc00883dd09be5902864ccf11d1219ec632820b110e39b4008847b096e21d486488ed137a08d46f381032c6e17c42f650c998ca4a149bf8e24a18b122ca81493d80221f0c49e486b89ba21ac05850c1910a3a2a84dc8831d113f7e090941c93c32204745493d9cca12dca6a8dea8a53221c73642158a1a2a547ef85291776304474189e119e208540de93d28a532a6454a8fdf1cfa1b8c28682090c2e069c34585291d06278467882170432194c732809b2116198484a45298d16069c37186c3152a2a6494f949d0d3e098c6788e6d038a426c9a080930a5224f42b7509b8dc6399457284612c8d278654a8fdf13c239f27efc50d08e650b4b0d49e193c206ac71249e193c22eec0e28fdf212b4a1c4714fdf8dbe08241138d9d08de38924f0c6330a1a426412e8e7d0d0a2a5454c8e252ce64d047328a1910263a22286c6d30d86185c28689e08137319436f82191cca1b4c1048fdf1cee425438285f10bea39cc84588df12aa026c84cce6d1cbf221c74449e181ea170a04dc6d31fbe39dc10c8e650daa2a5454c934504ae37ac8488e8b1cbe2784335867b0a1a026c2b7508ba116089a84ac2191cca31944dd89bd12aa22d46c18e6d268a48ec6f58e8b212312643ed883f10e5423e45a936d2117119c6ce50898b62229a835c5e10fed3f3e3a4964c8f2b086442684c508ad111e97c92d3255e1c7c223467d8cea19a433e866f2a360b4c2ac87949b4747348d4833321691e2614a8da30f113f2e10581092bc13f0e01d92309ebb506c0fc83fa9e9f038ca628a0c9e8f01ac1ad82a29e7b4aec3d892e105e11e863108fc70c4508863d082209e6b09d413984589caf0b3c1034e3b904a073c24986930212084c11cce8104712f5e70c838516d12d4eb188dea9613338467e83b119e127be4f78daf1a9e0e245a64ae589025602571c6ff2325299689182ff206d284e3aa95da93f7072487681a508d6234c46a89a5116a1ac43538226915b189c9ea88e9115924ae375935292534e54b2b8b1510ed245ea9493af2365233e0918a28916f03f43789236916721049c648af81e2218a44bc5230bf60424a78488b8cb257d446f43db8dc60f6a444c25127c9200e12a81ac8f1b11ac36f8802806f00dc3a385450c6a141cb0e878c83e7080c0f986808017559c201800a90030ca43ef47c78a461a5c45688a107891f0e25780108f2f0b1c7c54793904a4e723b9c4e700211c56108846729f51aee49d92428ab74bbca7490ec88e301c4153444dab7e4d9a11bc48509ba21ac11b427d88c609f221fd31d271110960d28ae287f323cc9ff43dda5062f121e7c6e72506558a1ddc24926ea093a1dcc2ef09560bc2173c839102d)))) (q (q (ReplayFast.packedGroup 6 0x125ca318e7708f637ac74589ff8fde271e594946692f3319437280611776235e9b38e24813b31940308bbb0f42035c59c8061177601fc7378c6500a6079c73282111ce60efc73e91ff19e2271c04e43bf834e1a2c53341e7877e035c0308bbb03ce33c40e289e112f2497446b4979967201845dd807f12f127860308bbb0d2a25e69308e6e91af035c6328b3900c22eec029890f1cfa1b9c34c820b038a53041188e770206041c305926d252e42ac6f543bf98ca2ce40308bbb03ce33c410581c51ce60efc737869500fe25e446b43cf81c61b9c34c93bd11c64a240f2819f079e56647d543bf83ce33c459c8e7318ca01845dd8053121e39f406b86e70d320efc3a6958d1ced1d3607194d3118229aa2a9c6e70d3256321dfc1e719e2271c59c80611776319403e8d450e9a02760308bbb167201f46a280751ce63194029890f1cfa035c2a980e304164d9446f94d31cee183c1df959f0a4a027407c86472059271e59c8c651ce601845dd820b038a040c11888ed116a1e849b241e781ae014c63280611776096c96681c103ce4ee473e41e7a3fe035e0298c6500c22eec59c8e830dbe1a4499889bd116a4a14b068e7d13c239cc4ff81e71c4a069491c8e65043212b44e38e6f1f8e11cc06b845b140f206c423923308a9271e99889bf251251aa0f3c9ff00c23a0c59c8e6d04de38940308bbb18ca4cc44e38967137e4a244de88b50d221b7c23581a52472088c73281e703c605240e0924509b927fe4f08e7300c22eec6328e83266226fc94489bb25562ce467881c5041653041188e77020649b41e28e6e93c301845dd8c651d064cc44de88b51672038c4f087a11c4d27860308bbb18ca3a0c99889bd116a2ce467889e11cca08448a693bd08c239b24f0c0611776319474186df0d224cc44de8b3901c6260445a89791e9e088c3df845b28d231940308bbb1d064cc44de86910dbe014c942960d0dde39f24bcc061177631943d0c1a51c49157e26094388a6b3f545728fb480a731940308bbb1672202c0298cf1038a082c3d0853500fe39bc2af8e830dbe4cc44dd89bd255622d4118813d1192089473e819f0d3631722afcb3900c22eec29a807f1cde01d43d0805319e2202c8678c65041601845dd80e30aa639f40d3868b141e232427d88df2b3e534c73b455398ca038c372820b00c22eec0e2927d07f613ec0cf943d26ca23b4472855f0462261473b81030b3215e493345358f4231940298cf1041601845dd81c510162ce44ff8e7d0a6a39cc37280e30aa649f41fd84fb033e50f49b288ed12f22354472855f046207944c28e7702061a542cc8a071cde15e4932455398ca14d473986e50f42014c6788061177607142a98e828a6b2ce40298cf10f4227fc73e8061177607144058c651f8e39bc34a8b5303ca067c1fd89e11d0625ec29a4b539672014c67887a113fe39f44058fc718ca082c0308bbb038a234c94492ab137e530411893311cee040c0838e83252e182c6f583fb0a5a50dc00249ff98ca082c0308bbb038a1b8c0d3868b03ca234c46a9289255622d494289bf298223249b293c5266239dc06a8e7309f63a0c2c189138dd2182c2e147a198ca014c678820b00c22eec0e2880b1672244c3d08e7d034e1a2c0f288d311aa4aac45a8231028223223d0cb39101617c43d093c11d05244e632820b00c22eec0e2807f02960514737823111da22d44648e7d0f423f1c7418e7312260fea464c6e3034e0892029c05322c9193e9c782228a5301845dd92fd18c9083e071822308b627fa029c0530206202c632806117762ce42948e830c9e04b46f587a12662083c4df89c71cda25ec94488c916a627840aa80e31ce51e8630286032295083e0308bbb0d2218cc6328a97266226f44df89c712f64a2446489e11ce6038c0aa8151070601ec03f80771a8a083c3a6c1a50181083e4c088b50dbe3d3ca1e93650e9a141c106820f29ed193e0308bbb1d06202c6328b391cee588c3d09331137e4a24327819f22a239cc7e39192a2a301845dd8c652662271c46489bd130226ec4c580e30af645ccad292e302a213ec2908e6f00ea1a6c2b7464f80c22eec6329623266226fc944897b137a26044dd898b1cee202c4f08e7322e64b8c27d8e6f0d36193a4f0c80b00c22eec7e386ed22a114a634c89e10a5248c473649e1901649f41fd819f09f61b9c34c80530206319459c89e1044623942af88c71cee04b48ff8e6d16a605542f8870ca463096c97849e193c22ce20e8c5fb2851014e4058b3903a2459474480531cca48c41fd819f0dce319459c884713c24f5c111523180c22eec0298e6507f6067c93e84fb11c6157c9448e771a3e078c0e0807500fe50e473784c5098249aa029d27d07f6014c373869918ca47fc736846111063a2cb29870d0b5e52d42f88e730c1e038ca278e76a3ff096ca0d5193a8d639ba06bc0d7044514a62948c64a2eb17c49e04a0780c22eec29085251cde1a54503455f91ca2614471897b00c22eec63291731ce63f1c737869500fe17ec2af51738dca038cad45165a2ca3a226cac6f70dc6189c10893d5107e36528b2d1651cf945c603f93d8a2cb204c71241d196723a0c0e88e7d22e62ce47418a5b22ca3994632806117761b7c3488705137e4a24137917125fd45ce52d8e7d22ca3994632806117761b7c3488705137e) (q (ReplayFast.packedGroup 6 0x44ba5b9c8ff115209e40428b538276014407e949f0b6242340a2912c84f3016484680c304f12d4689a830122f92ce67a083011eb52ca68b6830122552a4654890bc95cb0d549c44a97a25e0c048bb4a95952a0c5cb044a95a2620bf48ae4a6b8dfe38c2044c9d513b254bc454808894cf1da43c44a5b859e35ca50bcb5d01d22bea4f0c59302962d424dfc4eb13770b441d6492585fe0c5489348d791ae03840728c90862703f4461831291af2d7c0748afc806f20e401b48c386160bd481a42f985f2449a44ad03b05ee40d2189c0fd14c90c1e44a8313060e448a44ad13105f2450217dd037207e0bec81a480d8212082c070838b02aa230446193a5116a5762404c2590bc51f6612c894c8fab4e0426e47a388be53ea3d0c69f0c1e53bca4b476b931a23b4a0647659ad235c238ac7570a0e52ec2444617a6561b540f745e382424f9a2edc26f04d60754a1c453d8dc6069c24084610ec914a603f85fb02a113fe32986808473073c41484a10471085629185fb0bb5079644288831ca9037e4408e388177130438c409d890e124c748409b88da0df426e4093834e4f12030c061177631943d0805318ca024c74186eb013639b4131940125e2506c38989491d1239bc3418e7d0be2184c73986e31cee4f0c27e857b0a4626644cf892313164a8c4c287870bae57a493a8d45020601d406a83a10301026e0498e830dd6014c0308bbb18ca426c74594011cde026c67882592bf6506c4a484c51cfa39cc73293c324fe4f5204dd09b1d1601845dd8c65152a2a6404d847b091637ac74493f916e6389204dcc65041601845dd80931d061bac02994011cde1a544fe4093a132024c73e809b11be4aac04e8e65101201845dd923b00224fdc678409b80c22eec63286df0136024c73e809d8dde2a6454a943f1011024e0308bbb0d22319436f809311aa4a2445a9285137e54649e29331101602746788e271cbe164c736908f1ce62494732409d8126235494295191016014c72f8e6d04ae0274732923508ee12b45208219049622bc634409d98ca1b7c04988d5116a14f2049c0611776319436f80530126238c29481c1038a33c472f8e6d04ae4b3404dc8d71cc9024e0308bbb18ca24540498e7725fa1bf463286df00c22eec34893c509f6014c54a8a99038a33c4091809b1cde4f0c73986f10c1a160c2f585e9023e170c2e0877b0cde03d407987cd139a4b3c36b409b80a601845dd81c519e2048c33081c10d22026c12382572131024e63286df00c22eec3488915278a13eca8c880b0c4e1bcc029809d1cde024c05d8e8b01be39b429481c10cc207146788257268a4b346f58e65042220fc50b909081bf430405dc09d1cde2454a8c880b18ca1b7c0308bbb0d224f1427d8215137a22d44dd898b01261d4c06f8e730bea140c94d865f0386071ca3a85d70176079206fc84118ca1b7c54a8a990de2218443287cd0f96116c98e822726da084406f8cf0842b210463286df00c22eec54a8a99266217d473986f110c221943e687cb08b64c7443c847b2c8e33c491d9098812701845dd8c6500a61ad435985790af639cc3788617042a170c06a80f501e6367446488df2556250427f8e8b0dfe210436b86650cde18c42b780932a3913fe0308bbb18ca014c4428e6d246a3994a318cf1134237ac0f3c4990e29027663286df00c22eec48a951910164f0c2fc8e7326621bc44de88b5013a1ad41138d9d08da119c73692351cc902760308bbb18ca17e499889bd116a26ec4c585230dbe1a4448a93c509fe54643a985e317da027405d81e503864a6a05dc0b5017623220f2c62718ca014c09d806117762a5c44788bd03ca079c44a880d1d11079e36f86f30f461f544d4820b0221079634886f30fb21dac08881c51145027602c81c703c901de090811517324a0c0c04053967201dc2f8805327823a0c52d86050c06588c7378e730b061494285869b0dda15bc2e19283293d014e03b8b391cfa027474186031ce6588c2c18c6500c22eec029890f19e2069c4f08e6504324c640dd81e704de3cca4f0c06117761a2c0298c650dc6069c31d89a311d214f6108908a83cf211c98c8477095a58fa04ec06117761a2c0298c650dc6069c31d89a311d22ce44878cf100ee17c4375809d1d121c3473688830cd64f5474580dfa896399206bc6e32c19027637580770be2079a03bce891c4a2ce40308bbb13c201fc737807700f602747368c6501be39cc07180d7152e11ac0d294dd044639f446f88e311ca4f044c59289130a183c68f8e770cbe070c2bd91732b4a1d5c082853c93c30274736806117762ce463280df1ce6038c712846b133706944bcd3d10445037e04e8e6d01ae31940308bbb1672163c9308e6f12f239f434c8bfd1cee3a24712852300fe1a5423581a503c6235446c88b52546088c2a5854d26ee037c070874b091252ec2844979967201845dd80d724c239bc03f869500a6319437181a70e9b266cb06409d81ae31940308bbb167202744f0874d1cee4984737807f12f2096c7e58cf092f33194029806117762ce4a0d8e7d1d121b8cb06899f254602e49bb8d448e9b1ba430581e780a62ce40308bbb18ca4f043898e7d04b6243c678409d98ca079c732821101ae014c0308bbb167239cc07183bf1cfa02744bc88df11ca4aac463815123fe040c678874d27be) (ReplayFast.packedGroup 6 0x7ae12d8cc8837f2e742068b9b185e06fc0f58b9d1b9e0024696854d1102208c2a98d8b1046071434b81a51a3e22845048da90dd648d44058c671075154e0e286971b12369c6d881a5277e1e1c68f8dc311421bbc504938b246915360e28dcf0d2e2e749a580091a5a363c6db8dad034a4efc3c380831a3e371c46c88a10dde4a8c5049235101620ec32e854d0be24f045fd41bf985e373c34b8b9d081a4d2c0048d2d17f61354375940128ae2c640df807d1f96154c6df41eb973a4d2c6e78c2b03d630bc0e28213045e2dcc6c781a5277e28e468f8dc71b9a234c373855328024aaca58823096e71a5c109849b13fa06946c541eb9b9e30ac34b822f173a4d2c0f58db71b0a30a424d8b7283d730ac5ce934b1b9e00246968083185e071434b81eb11a6235495588b528c6363c9df8a3926ce371c6e686e528361a646de826317fa308a615cb9d081a2e6a5cec009167b0a046174b1da942137258dc2632ac90ffe10995e080130ffc004840b1b5e4d5c9ee48978dc6591a004cb1b082236bc9d683ff167a2c6c5ce8719082236bc58e93dd19923674a2488210ce2498c3e8845b0d421bac3869301108e36bc37d82ad090e073c0048c2b24c230bc58c8db31b7e082c44b4c2b985e2c646dc8dbf051f1b9487c4009839e36bc243845b0fde17843f285dd1af2002436b8209247a23bc955893b12ba0fcc26e828f063a273c69f90a4963b2cf458d83ff082236bc58e93dc973b2c6c59e8d9d173a374c6c78dad270a34746664b9d87fe2cf458d841108f22c7635086eb25e22c1c4f488410e1a07e4415887b10ce1eac3af881f0f9e16bc90049e588fa279258dcb3d07fe105c5d28ba30022506c9e0825b04c6332458e8dd31b3e2e746188b1b0942547c0d294ab04162dcc4768695116a36d49b286151b752c760308b9b2836096c66481cf04c61a6434b8c2b18662c740d2820b2732234c46a92ab116a53049b28dc117fa36f2615c697199212845b98c2e984736dc6198b1d1b8201fc7e54bbba5aa33949ea4b3d9b924e6c1ff801117f529b66cf88811b410ffe1ff80c10822102c5dd84e709ca2cf2530ca61110229b259ecb3d17f7373c6e488811ba12cf65cd92ed24762fec6e58dab167a28e46184bfba47601846648d1d1b512dce0d28cc909a7082c4fe44018dea1f1a0abc07f02ae0f121ffd39f07fe105c2008b7288271a4c74044019b5e0c6c23d86eb270a4c0426984131b1633246178b1908d6082c1c283f887ff4e7c6d78b73081e0ffc2008dcf11062e6c5fd92991ba211ec25f84cb271233249e085df0a4217c40e28c230c2a186c6dc8dbf2b5a2c62611c7d11b5236ccaa08dbe97f71a5c23d8bfb1b0e371c25f84cb1b4a33141098c2b13f92fee6d78bfb1b1e12fc2658d81197e14f46114bfb8d2e11ec409899d17f6333425e8dad143230ca5fdc4bf0996330c50c8bfa93a313744e88de698bb0f6c46f88b5126e25044af83ed08560c7426e46578cae4d1a615c1a9034a30aa2ecc3850fb617624fdc52313f52fb6372965496e735e45b98dcf18ba2fb46d74c5d8182102c25a84b7095631746cd8cc71a3a369a62ec8811b423334613cd1d1b592fb64438dc896e72eec6d793ad16e52eee05c84e728352dce26a8b73082e13246e84b73881e374423d84c308262dcc5dd8c27184634746184bbb839e491c477893b1b9e362c9778da896e733242668dd096a710cc1e44439886e10e42df4b51866601749578111117e242a097c12f02692ce66ff8e131653221c70c4a978b624ff252dc0512621278e3ae9460932f05dc2d880fc92e71a04202957c91ff1d9c3c589d325f20cd44e5472382ee0eb2390c69d1f69190e15c83bc8b770ff47b445a9809205bca4f43bd8ed215143a78dd5139500363df8a95061a0c0418c9123206a00347df816f14b5019603281f5014d0b9e159876900ba376a13cc0a901b3007c07b400d861a0c0489187bf152a13ac0068b29063240d413c82d1075a03640bb85412259036601c8751075a0e9409d815f02ee0b9c846912d056201b42c8910d258e0d444cb80d922650b9e09d815f02ee4234896805918c601b213cc7bf152e00345948545057e00e43a882790b1e14144b989e313b21e2c38f87c084f31efc54b800d1652151403a8301063240d4186912301fa05dc89685710b223b520c7c2d1083900363df8a9516720c341808319206a003401c912304f22a4427583bd16a2462c48089b511fa4c1c47b88dd07c60c0418c90351e861d443df8b39152a11e420f8847031e44945dd875d152e0b9c3908032831f063c8cd43bd80a23d0c3a8876308f2215442e841f177648dc89280ff07ae063c2c7828711ee240446e92fb0e460ef213cc7bf152a2ce41868301063240d4006827903c2448c7a1805109d611e40dd961b201e211c321936e801b014427a91231e860afc158800d225e44343ae84eb04e21ddc23c85a9251a584213cc301063240d40288039061a448c3a887bf16e642f45a985bb050e23fc4548279010916ee54a80511e862ce42d48b5107b24494275819508f206f4377884710c116a602893430c8e16ec2d481bd0326215436b4b7386020c6481a830d22463d0c3a887bf16722a545b983d707c6449489a84eb0ec621545ddc05108f2244421e931096e7014401c8b73050d003615f82b1001a))) (q (ReplayFast.packedGroup 6 0x148ca4585d706820cbc19d917e9b431a8412f92f09b3f0964aeb4d9d883e366e37f86eb10824e1458c44e389c600426c8c4df0021178e12b85e2984b30940044d8f838a563a6c6c8b52ba924864908a469b1713d400e802f036e48026c4c20b1a7734ec9cc4d7b908e35ea6c2c07f1f59360612a888c9aff1a743254d7b8e020864a724d7988ee211c27a801d0e7e00bc3968865036e480440f4d739d3235c64208b18837f095c0df4d698e02077ca494d458416388ca554d3f8d9a1b1c3404d379a6e0c2c17f91b49a6f418c17a905099e31ec46c94ccd87520a6c1d64ccb96d634a40848efa9887119cae84bb98d862ee23f1c84718851f8670b847f1d5d1c7e3f0871f0fc5332636f9238998f545c4334cc5abca088a621d35510cd28e622086d6941305d407e48298b6203e23e3c4e700a612d425c87c71886384a3e3c4b51c310676232925703564e0a029d46f00a612d47014053896a12e470d8a390c4e28240ce84b1096a1bdc0298b271052386459a86eb174e1c4c0e48cc51c0a182c3e38e08998b15246204a39a83612d47064a09895a12d46fa489981d20394577454984221a5427e80e3034e283a0cec4b50972386c50484b51c26095c4a48e4128364f2c37b819d096212d491886eb0d061c4c2f880611c3238247068e031c0a072441486270a4613f444c89a5250a25dc2a495b8833b067425a8ba69413067425a8ba7141212b425a84b9198a331c0e48df914723792663cdf52a023782662c4b51881310e4408e1a941312c4030419d895a12d425c819d1bf237dc4408b351be5067625884b5097206746f78ded166a22046f4419d896a33146f184b9096a06745048c42998b12d46628cc7166a377a663ccc5096a12e44408de4998b067425a84b9101e31140ce880f096a220459a8c3e833b12c425a84b9198a331c53c819c998f37bc4408dec833b12e425a84ad198a06746fc88811bed06766648411096a12c425c84ad04ae3314663862b0e021a74ab381d52af6137c27289d70dde332c6f28d370762119466682071faa4d34b30819c999b07ec78f8ff323b20ad48cb4ccb998a12d47964cc9897212d46628c451102310a663ce111102383a662c4b5166a384a504c80f14123872037c2570e0204847ef89a1268a0e7c52086cf042e19b433f806f0e621df417883729483095c0908fdf13420e7c1b68375042e4e820dfc219108e4b3425684770496115422b81bf1481330e26295fa99834a246114cbf8f6a4c72634c4c327f1319e42096048e4b035c04987530e4931960e49240986706a440981e8985f0d5c1d44c2d92fe1672615d37d139530a6027900d037125f60d2936519ca308a3a6c1a70dc61a4c4be93a710721d3211cc10904711ac674088a30d625302613c1a92731196e372820b0dee15ec2fb94db2982579c32d88ed10de269a611c69525bd0f1608485fb0a460714a2e83c497f71ba4aff4b9f8f56568491f4b9d904a2e74b00451f8dca038c105851f24792e760e78e8082af042c0ab4b9b841627e25b9c01b2c16558a58bc20b26da1c6c1194a758ad21892536d25508b1280e0e48a0294d3210c99e88cc94c31b7c1059483272124ae725898e924342549ea48af80763f3a44ed18f21520ccc8d9483789fa24823c9c3671ed115369f0920089af082c345964883d707249cb41bfa7f622ba004c92b17f62e740f581bf001234b46e7883729fa1f0c6bc84d71b3a36a4109939c89af2e7491d8cc883d707ac6174491854a3da441793888503236ca3941eb8f2600244958281113a06fc6968dc50c561bbc2a684df09d611dc008841914da1a7453081eb0e02075449a8a6929f255ec26b824d078e559c08a803109222c5c0318dcd1af20e0c24f8fe883d707ac6c48dcd1b4e53fc0e78cc694d31a7438081d504a653e4abd948494c3298453444919a5a559c6bd828d0922220424f8a75233112466d68d8f076212448cc454d925615345fd41eb83d636346e98ccb2ce236aa0f5c88103d6309c6c7454d80120a042a68b9b0d3a1bbc315889d037e34b437f884100221f0c43284b709ca206cab383c9116629540fd8a311b152c66015802f043e53923c9c00912560a040df8d2d16e61a2458c8d7f14da154c330879296332dcc344800912560a040df8d2d104a2e7c2a9923b16321e4a5b9c00912560a040df8d2d17f6372c3428d9f24762dcc3c94a6d94da366a5cfc8250aa653323c9c01124761f0c23d84b71af21e4c65f8ccb198220942a9479384161e4c6cf8d7f1b2211949ac479384160a343c98a7507da550ca554b73839e332a58ccd7f039e32fa504d3cd042211944a388e707b5153e04181a70a9d154e0d58552925722740df800914121354495841a941336bc0df8009166a106244ecc2f00120a043b98a09113a46046d7489d913a06fc004841904c230b2504c009050206fc20c826117f522763818bfa9077180ca5f454d801206fc0f0841883d73314a0d883a837f2e749a581bf0a9a07ac5fd483b999a2204663465d80fa4f6a0f5c6eb03d6515a2a6cc2f037e2e74206934b1b9e0024696854d173e363c6db8697034a1e1c0418bfb03d6506c6e3937f26a2154a2a6c1bf173a10349a58dcf0012208c2a68bfa8aa71b8c86e454d9a5a1bac5cd869703d6506c38985f127c6362c9d58db31b8a020c44e88131075) (q (ReplayFast.packedGroup 6 0x14476585bd178e52d21f7c36907dd0f4e3a88284878f1bb4b10424184820ab426f812b07a616541758a4101fa09cc17887290e621ce400e83c70de218fc39d43d389be165427582f10f6e1ec412089330e9a0f4c824830b00110f4e3a6830d07a524ce27582af2282002418c9036906b0c34004474da32a411418c8008825709cc49a859523860bac012812b17111cee40f94948c7f1bb4b10866b0cda1a7420484188b2b09cc00b802b019a2e221e3c273078e0bac17884b50e7224d41e643c7803e005c013802b15020f1a1f0d66705d6085c1254241a576165449a873b1a96599c066812d025604841a48f5705e2470c39887390f620f8468c80110e02102c05c88350c561bbc36b886100aa090429886810c7e1d32487c7511ae91d3602a8beb0b82402c07e80090e9a243c8b1887116d51d363a687c581ca038464743e18e76033417887b10b2a599c1a487c5126a34b4a0d87390e52207c6b68d631a7a204c1f0830d22f9243e8bd830d22851f1639d80cd05e21ca42ca9667025a04e47ab8273120e59ba3a6d065061a421239dc5950e02092c36186cf0daa085c31e82eb09d60dd22cac4e10f8e12d4b338b1512e10f8685f83d707c644dc487914487a71cec26a911f221e42ec1e99033223a4af43cf8751120223e497d891d0f8a0e442c78595057a0aec88b911b012e3ef21e9c73b0f8e0f4c85d893322260024185830d20664474063804f01ee4774af189a087a71f1c49a874d22260f4c1f091112242243e97b894d25891d363e389350e9a0f5c888474d88760f341e38739132a277239dc73b0e9a447c88a832d221d1d363a683250652459a3a6d13b067e450a39dc971063612b439d96670e7f1cfc88f832322191cfe194831d22651cee4b8831b221e450c19a966722451cb660a828d188d1b6688991390652457a32bd2e90cfe3faa269c4650762124c10981cf2caa134c3558656846b043c24582348a7712ac1cf84f0893f1bac1f9c713039a1a8413241399b822b6409c83f30f86127c56643f382720fc66ce8ad88273370409c8db30dd62adc59a8d78827304e46e0873b0e6a57f444687f5037319ac9c441399b821b649ca8a99148e0fc40dc848715b220940e78dc10db236ac5e58209247a23bc49d83f305164aac4ae801d00561c6426e83790272110421b9263001214ec69b836d02ba03da09cc3f115b206e46e086d91b562f2c104923d25562574243871909ba20940e788ef12760fcc37588470e761cb44338139085a19ac00487cf039a0e2c30c8a22827306e41178ac30e7600ac39a8025027229ec3fa810f065242e238cc46d00111b666d983f187e22ada24fc887156d0fc656c83f1110237043e18ade87e3370423b884703722b343758b3504c621946c58a2f148e288c405890f158d06e63a68aa9144a1c6454e8a2b149e2b6400e873f005e1cb45218a37158a06e40d383f11562127c4a684bd26d209bc0b38a87103e204c88284db21e1127e5218a2b146e2b140d384f90c5a4c6455d86971526542c46a88b514c611b490643f195b2289438c8a9d1456293c00e802f146e06e45218ac5034e2a8c54981c90432211c256847708aa0ebc91d8ad3104635ec36c84f90c5a4c6455d86971586542c9db88d311aa202c49b898107e2127c53b89a1143a17dc5244aa3946e2b1427c862d26322aec521801d0e7e00ac396894d04ae2a1c40f8a1d01f2204c0719030953b370c5274a538cfe512a38cca4f0e0207545298719153a1a849d8957a953b1c645278a53264e289456c8d9b15611c665278a53144a131438c8acc94a7293c512874d154a1a8412a888d0e9a2abc56c8a5311062a8a529c7010d42095452986c32bfd28965128a4e934b20940e489a494932b0c2bd80e3280e167251bc6ef1af5176e2ed8810944b2b644438ab715b222043a68a2524762aba512cad9110213e431693272476292451b9319037e35ec23b8ac1144a1bbc54e8ac89b97098c7204bcb8df613e431686eb1795372610582349b8f0024406c46d1019370e3758d7a9b831d345544dbf801a36ea6dec7db22cd36ee898911d06660c7484b815f228136d60e2820b29c535ce12d955c8e9b1d3456c4b1984c6506a490c26312911d36490841f15862c643a64d718dfe35c258cc68f1102291c56f86ff247653f49a58841149e29ec0308b1914c21bc42fa8abe8e9b24845618acd166a28bc523841f09ea00740178d8b0dd635cc0dc8ac715be517c527825b0e26515c2f895791572069c86390cb0a8a1d326b9c6eb0df635ca6b8d23b1ae136c637784f5003a00bc7464a539b6212e45294db193ba36d26d4d1cb061246da6ced2a71599366e4418ad29ad309440ea8dba92432b646d48ab71b3636dc523862d09ee1a7c4908d69145e2b8c6d84d698a7a220c5278adf106235a2490c06111062b7c6ce8a2f039224826cdcac71b522adc56c801d0d3613d4377864b005e06dc4418adf083e366c6db4dbb899a40526d4cda91b732adc6dbcad91b57221c5664da9956e36dcabc841f15722b646cd8a4704221184349801d005e28bc6c58ac703721b8c0d38dab0c724f646d48abf0a8215145118619221136de6d98ab69b6b0754abd4db395b236c64418ade9b5b09644a44dab8dca13f431c4da980fe4f6a6d3c6e528a1369631684f70d3a2b8a2ebc5f30af6) (ReplayFast.packedGroup 6 0x3ef41838b3508ee1bac40392f12462073413184e30be22ecc62a8e2d165a38f46708e5b0d2e084424d93df038a517c41188ed1d02393429a8e470c16390a403c80701823e02403c665060e11dc37586fb04c628a4403847710ae3cf44614a298dd6098c38989490cda199418384770df60de40b88f7d10ae3a2c98f958b01fe0304514801500324b9c10f9345054e3eb27bec477100f21844228f7c860f11dc37586fb10aa216c7da88070cca1a6451983071a3248dc02480f7124203fa403c6eb100d3ef634f9261280256bc9188b2d18aa390c723828f19c13ed642d885508ee1bac37d8f93146613b497894570e26199433683071a3228a4060879894531bec91b837901823e040b086192abe03fc36b80150032087c9a28a2905463eb652a8d3c9f033e045964f9389da506a7c0c3891a793dfe1bc814f028635627bec30d05ea0c2c89880b7207d065e010819729513dee3f6882f1aa906e60dc92f0837b506c0de4f798e664cca7bacb0b0c0635727b9cd6d002259b25c3c7270e622e1a50eca1d295d3dbe35193f29ecf179c2f487d1020649644394f4f81c23dda107c6031bce06ac4de88b5041d31d64268458930f34648dd82ff20d1239e07188e7130e50ec9de4c57a76625ba22ecc5708d6117463a4c5798ae11847174f43871a2da2270c4e100213d0617787bb05da087436b4e87a9fa1f0c1764995841628fa183c9951d0d0bee18382fa9e7f064c0de4f37a46e001a067c671019d3cb637795849e47077c26394869e3f49f499683fa9e2f49fc9e14ac9898a2b22099c0cd02650e5604283951fa13a363a582bf05093a2e3939186848b003481f82ff226101a6034824496532ca46ff4e898de2170a741c8670de203e25bcd1d705fe4212425c1390fea2de43f848499092212c5088b8699371a6464d462d8c5a1e6273ec27104e60dba73bd49f002a2e0a32ec1a50cb938467088fd297a306ac0d28bd09ce7005ca1a4e6f85fe36ba736c1a512f301fc4bc4e5f83f24d4a725c1a918f90a06249828124ad38e600c80aa8d1b1b7c3464e33820e2c72713c29b08113896716847f1bc1388eae38de08f1301743b483270f11384615f91a89c1f05746f54e0183aa09541244df9a80209924fec1a513f937be199833b23592fb62458bec9bd754ac0044de5922e00226edc94112b90a0614089469bab182c2c1944327e1374e1af96669ba30d6cb334dcf83fe02ba6e6c55d284d0a0e3cf82829b870af47c94dc1803e1fe2615c3fd06ca34024f8c77d06ce0aaa48cc7a713e21d9c48c895b0fb92a8e36695a293e30c8c79f49bfac3a1e2a47ec7692cb520663a582b30ed21e2a3aac3292bed18be4388cca8c5b1d742b745c187fa40421dec3bd0b82206471843bd93e23dd440c83bd0eaa202c31686cd0c5e19c435e887710f22a641aa8f7307b221846e083a5055a0b441438f7d11fa20e49838aa28b8318b433286bd0e1a1c440bf89f11eea20641de880b0d9a21846e089bf07520eb47be831b055a0b3c1618dcd0b812ac62a28ab093e30ef440586cd0d7a4f5a40cc3bd101618b436686bd09d621922e0cf171ece30acb4443bd877a3e04315875f2c590ef67c0862d0012199c7ba84eb08f2199c7ba862d1efe0c6479183bd09d6206407e862f0c56207c3b185c0903305cc7a045c18d961af42e081770d9a19c471889f107510ef62758665039a05dc4cb8f7b075a0ea415682cf05860c6c78b8f67077a0b447be463598aa069c726462d9ede370c3168f8110b620d47bf462d9ede0024185830d1e463dfc31a82ad057a0abc15d8f7d1ece3c5c1388777059a409c6bc862d07fa0dca31acdc3103218d42768f4090330f8c6cd8f368c6b37043aa8dc3050e23f4983862b1d963dec3178d9b1e6e18d440c8e330ffa3dcc54c84db1ef1373631583d907c63dcc79b963b081e06ea6e1cf7506120022316c62f0c5a1d64a654dc18c56011c01f8f7b1d963c8a6d9c7ab0fe936ae02c8143010d36762db8a089b37013cb324d79809218b431880c32bbd199e18b82fd1efd181e332866688a7141422986069aeb1dbc78094150fbd35c62e98f01121622fc0894d1986160c3417a9058999f1c9c39487f297d70b6c8294bcb86a613a40b383a8978f1a1c99f4b898416564a4f0c54113c12d4e24f826a89a3133cac884d085c71e9c19a8fd125ba0b8a591c44b249d2b4e8408319245929964618a6495930864a634ac58f7e54ca561c5450a0d226e33f889a938321344e04ac1865e2c8a55dc14f2ced0b7626282dc956300ecb2e4aaf808654ba29bc0470a6d2aa601a8ff6954b1a5ca85483b8f8635c236ec6dd10751c56023871481271a2c0494929906224a2036c74f00d92a8e1ec8e00953b0424a124a2b8eae28aa029c25b00a516ee1b385ba95330fd45a94a9380ea3f0a543c16121112a060ad957481af1a2c06b40db85aa036a427c2cb233d20b6427882c94f7333c09c4a779fae04e2531c0d32b551eee06987ba94934a2c09c467786b64c0c3988d9289e713cc33b49fd8d2e27f2521c69d296d165e370859694831a449cc482d905a51f24a5c833129528ae0238508942b285410a4a2583fe0b5a50ec71b277925c60cf8b1692df11b4ae849358092527a499c7e700111f2602480c702e203da3a6c4db265d1cee4b787c88a6f1d5c29b84888c7f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33e45b18d8f1a3607145b18ee91e0e126c7eb8d449b1f1bac9a58ef32b5e3b6c8058f0499f31bac58d8ef2958b3a945f48cf907fe1bac1208ee90dca3d645b18ac51b1e3c1a562c5f701c615ec37294fd206a237c4bf93bd0b3a116c5625035a55640d27acc2411dd215ec37a8cf907fe1b941318e4125e250448318f07107e346ca3188ed134e02e476d8f050aca358c3c38f58a0c7098c72082411dd200440dc847b1db61f44a45899311ea464468d505984b612d40969418a0a71f6c706473d8e6e1cf43fa4d8f907e363c68d4cf98416084467c50519f963bfa825d5070c41004e009874f12ea141a822c6d10da61152819ca3b00c13f0e2f78ddb8d7e280e368886487ff327477f83ff17d23f2c91d801129fa346c23d8e0d038a52ac477893b1e0a018495a80b91ac507ae0f594e914050ffe7e18efe8483163c6ed824117f63bfa120cbe9193a40cc1ff894916c649842c78ddb1db601fc0dd8241034a41147db405380a650621ffc3ff2066498476d43ff87fe40cc12d8d1a87ff412c2c183ff20661ba41318bfd16c619a4341929702062fa403f8ea9908e181c10495e087ff40cc9308edb2066096c13192612096182c2c18bfd0cd21a0c94b810320a22fa468d8b6300fe07141ff8ea91d4a3d9e109883f09363d9a754c8231e090ffe1ff8ea8a0a31bc4a7e94e1293e5222825d03304c62d8c12d8be91de60f1468d50498212148c2fd94a4942b42443ed810b1429411605c80aea067163c6ed8efea017018480a925b2a8d3fce111938f02b1376e7f98c9c8f47376c3d14ff78716315a7f9cff71fe51b0636086d10b853fde8058ff720663ba281acd1b29aa3832819c6df083e3f2c37894fd2476383400482db08ce346c8198b6318861c6ca6a5033802253f412e84df1762449a816c94124ad405603094731a35310e1088c42a0173fcc7e1900b1fed3f2e7e58f06a017402c030500da8e60b6cb3488eca0172fa451d8e4c9fef3a947f58ff39d8e221c7824d8788da11ac6c34ff18bde04e27f5cfcb0f863c1a7f4c0e100113f7e9ca8e309faf069472645c9809e17227e1cfc31f9722047824fc3a6963c1a7e0c1c5091652aa7dec0f3278d3df6b3587949edf33949b64e6381c2088a728c0e108de08a2529ca5325d1392e42680cf84321c04262944b019e498a71ac0a11edd35466a88317063241f26a8d087062a489a08ac4b102292f46221844114c61b5a5bac3cb07a1224ea958d2c8ecb2f447258b7483cb39443b240df9126079406f8e349a9b35346a84e51910e220c6b54e4f95c23ee2636cc6d06120c2c8414c6d98da47ba6d4c69d03f60f72697cda905fa34ba724c3e323c13776680901103010bee17d800891fb0c9c1cb88fc9bb3005400f80fe96df016c3b48b6e8f131d1c41c87889a83474419790a299e7016c2c98cf29a5f472c17a91e69a4b346417e83092245346689382f5227133be27b84f90bce04e2662c009122f245ca9483172405314e06388d1189b3d5c4334c159cc633bc67d84951a490936063824c978f2ebc3a04bc381de00225e0c47728d12efe3708bc6976f1a5cafc4bb597862f025d8d53b2cae219a5d7c6ef1086206c4324bad975a460c17a918e975b0c2417e917e83af403c0eb4a6594ca087a5d0c80b1431232610581c5212a23225c8c02923812dc637a857b042220fc4d44b2f88ce49e2578c46717352b860138a65803203fa462c3272305174631590f28b2b1ccc41994d087c30694269438983564dfc93f961281df3154077838917662cd472988811cb10e266c88e5a860f09240638152845706ac371822b26fd092e97c8fd08493003412582f5228103be0778ce103c22e8c9a584eb09be3f0c10884ed08b6092472d424d809203fa125c00d2261092641f9463093623b489d894305ea10c2120ce53283639320a9c153061a0c2c81f4153ac0640da077c4df1fae13b427583e104821baca2b94190242030405780ef16e231345788c1501060e247e040ef84821bac27584ed018248c4336824904121c4c2f883e1283204b4090810328ae1a647eb845b02a603bc7278ff11f7903be0608699037613b43759457060e02bc85f8fc1034e03ba0a9cbb5175a2b845d78b9101c20e240409377118a054a120cfd72476093491d8c531ca63f0c10883e109d63f5c276847708b61b7c2e889bd116a089c114819f0b2a092c12045d189da4cc45d193e70bc604b453288810ba129967248b2e8b2b13b406a8a6487c313ac7eb923b1f8613b423b845b0b2a2e841f08bbf05b63f2a5d0c45b08ee13b47e18fd709d617442cad23b17661bac918869928321c4c33681bb2cce0304124820917420b6c2ca8c591ca235040d3837b21b52e8637594571a5e2e846ee8dd9010630d437193da8b2b0b6c24c91b51a6e33140b08a84849b2ec47be8bb68497374438085950496093406082f10d9e1cc444d4ba19bba30d40d38ba0930f34644c34fd7966a48eca8945d1a476174472e4fcf85d6599c06882469c9317f47244fcb893244a27e1c4771c593efe37786509f7b1b8c0d393da9f6b1eac9374987930e0c64180904a9f5b00640544f81804e006407b4f7d91022ed2513c017144d3a0602581b6998b0c3417a91d494530c0487748c3a1c20c3486d4807a1a2216c866453581c25372271c1a50d2e3312183c6eb08b6) (ReplayFast.packedGroup 6 0x3ad45fc853d1a5502ee7768d830dc61bac72c81ab08d614a435080bb260207346938b690be2082c24783db11be238c9559633122a08cc32ccef90cb22ff430793c51c1a3bba294ce590356360c26a8bf509b2349c3ec8b6900122ca44458c2d01c201844728bd926d2231c77c810326f214a48474eed8c063c426fbc48d090637da3ecc7d9082d3b7e37a948e9cf31b0c95b4e0d89fa3b826f6c48d091e336267fc483091e33fa6eac20b042233fa6c1c60319eb13547184b8f971e4edc67a44d9834e1362672c0e319c9358e23c88669a370c6481d4a0b8c0202045054ce59e2e088a62ec4611a35205624684831be513ce6708b2d0416358a106c46b0dc613744af8961116a4a1494483db0446035c04992fd03c6083440a81c709e525be4b78008974306ac0d38bb296771b8c67e8ce10356360a594c1a725aa193e672888a82ab193c0aa44d989ae136410586e3044e238c9448f2093a31bc47dd49b18dd2375249ec60b282511c634082df08e1222e38c8e63001113ce03f84f28abf04b42af4705839226c21ddc21909820eea301ce5911161174382860304160f6c45a895f127a530c9ab8bd71c1924f672c8ba10c07405430193851a4d222e72c846b0e0a4054301908709aa4e5424f85f11116082c90483db1676237c955898b218a37b426192630fa21fbca388e789117180c80a90871a4d1c1680a893d0c07274462e8e5908d63c2c0d58705108213546938eb10c06222c40590908e0b2ca44e88e5908d631740d586851082405437184d51a4e3ac4904936d0902286403088df11c622d458b880b2b22262c48a89bd0cbe42443e893c50e0a3bbca3a84fb0be217fc77c8ee10a4a3fb262ece5913a2317270ac5850fe9317626a8d271fbe2e8690480609653274442090150dc6135472a8d23035611ac904820b1d0a0f6c46f88e3255624545948ead1116249c40586592ba6385411a8ef71dbe42447764b299caa27446919209272a3a124e8c9d118ba3c2c3428e59108213543018eb1174242424e8ce5903563c2c62e84d50bb63f5ca258671043221040f7846b16d201845eb8b29041e121477789d10de24d8cb214fd7a89620ac7e4884103de0d5c1b18b6900123bfc1c580e127d248cc7c0902498bb3c2c42081ef1cb240546b488891fae13540308eb116520ec462e50918de24f3a62ec21108d6317273dd24911be24dc4a08e7a9dbf4f0c9e290911dbd23ae2bd85f511d50e0670c83811ad9424627d86a30142184493d496f8416491c38d896ea11f3bbc9308ee0a11b491c24388f2a1171a1caee508784aa4f927afd2ab12ba3d7a36dc5f91dc1180e5b48eb11dde0844230860301c61b6a834cfcf224d248e29185f312453f5e7eb8e67090a37da7fbcff700113d0e7a18d6ca0c7096430b5051a0a2033a829c6e90c164fc2828cfc906ae3c0a80acff517ea405423d903589ae349a80ad3572651224e52a8892a01709bc30b4ff5a7da4ca27f5ceb100c22eec5fa4fd788fe11f46f64f059e0a562a7e5d0a91fea46ca7e4c4c524c53d7e04d8b389eb321f443d867f2d093c1e26683729e0b49b491f4f03a896131433f94389dff131410c84588a7717dc29d4ef38b4a16d436b4edb930e00226dac2ed1bc91cce3998db494231fbc09c8a109d4b0e1466b4df588fa37d273dc3ed063a10aa6fac4851be9222e10586e3044e222c47d4e4182fa1712706c47b09b937e662180089b8b13f483c4db58e721fd26c7c09b0011361e30c92d89a8b071410581a70dc642541134d1ba766492267ccbbb00c1264e37a86972a8e17ec29188d3131639ec4d247d588c2551c23e87d491eb0904086c9931d8e3c1467c88f51a3604346a24d1b9c1a346c763820b0d42073437585f126022d8c6b1cfe9223133e678282411d8e35144c988f519f2043468d4cf991ea3c141208ec7132633e46a2c8831e0d33e6763820b0dd6530c980806116c6121c6e28d8707160fe2616c38b0011232e78288cb1d8d2fa608582148abf07542af4be38422118411445db898a176a4c9c2410f4a3c144c988831e0e2b1642089ad83de105a4c9c7a517d23c1468d820b135a0184243899293fb37e4a2b49ad9e0a220c783820b26ae11ec4c9c9fd1c99033e10c88470dd61bec26289e9019e498c3358671105e2ff4a04497d825a2f8c93348f58f4a3c14465c8871dfd1e961208ec68e3b04b493643ff8b121ef2120c2411fd60ffa120c241166a3bfa0d7c8cb035d0ffe12083ff166a48ec82843ff87fe21b41208b3520a10ffe7528241166a0ffc68d8f071c1a3bfc9a587a5202a23bc49d80b91ac64ad478243ff848253f459a8fcb1e05090664e89ad07fe35cc1208be88a77038c372857b29a630b2120c3ff135a1bac3e182411dd214ec5b188f51a363c1c70681c5020e536432d88f11de6231cad7871d1db523d61208ee907fe26b429d8b63108e1bac23b886710ca1d7c3e184ab2b3a082468d8f07038a196c77995af1db625f4726453b8dd611dc3e182631c822c6c29d8ac51db63bcca458e0d132623d46da8d1a958b3c1c8298ef2935b3a941ff8ac504b61baca2b8edb17d226b45b1807f01721e640578fc92b7a3c124d6c2411dd23a6412d93cb1de615ec37a92310cda4d143fb82110dca3c1c41f905329163d7c4d6415191e2231c0a84ac59d4a2fa456283ff0482)) (q (ReplayFast.packedGroup 6 0x1354298878d16d2176477c478d88c23ac22ecc4870d321b9c38685f11e2215ec07186e51d622fd472c83fb0422120c41f8be311be31749ed898b1dbe050ca9345318dce4cdc34c8db1098e077c096897d299e49445b98c9b258a207440d87410fd259ec33d95c30811128e9ed81e30d52234c46a9289131622d44b09429044604fc26e43818a7a121c1c084d5283609943738487104e349c1058eef051e4ef477c88e52b5e231c770840f1e86282c6b6448d92be259445a88e728aa088a1eec1b328410e0624386e726021c6400594c307ba3c42005c0bb11ea002c2438699091a128c1c0451b911a361c13244a3890e361c28d43818e32002c246838109462ea466c8e1d1c0e378c9ab86e50ff9128e5fa84a31cb1146e24386eb09aa099438844a39dde2fb4693448d87024fb4788438180160e042468719090e1a646f684871a4e2fd410588ad1b0e2f5a246ce190e32121c34c83811b3e2f5c246848716d213744ae926117fa262c46e438180160e0438c83dd9dde349c5fa86e507f65a0a1c0c3dd090e002c34c813b17ae386424386eb0a7a0e041fdcbf5034a39621eec4870d321bac5b482590e210e062438eef17ea038c2ec8ef90e1a56bc2f88ee100fe3fca005c4870d32002c3c6847309464e1490086eb0e1a2ff42d08f11032f1a6431586eb0df64e54420883115c6564436b877b032e14c400f821e8017121c413848709aa1e349c284a3120e1bac1ee83810d323cb41fd92010c561bec38688eb0a36103c1d5800b0f46082c2458e328f4734ac65d8ae314aa1544a4c44a3890e1e349c286990f4611cc41384871822121c5fe8e191a4e3b849548ef90416128c3ed944504291e8e24393850f450f7634c840f2746097c1ee9392920f11ac22e93951cb923ae53f8cd91c3a29f47039395091e0a3c70548dd9dc21b6c77c47a3870237b424387a3104f36845b447a3890e45d470c8eef1a4e041c0718b888703103c1c0478d890e1a640fc92f08db71f6c5f446bb8dfa20ccb0a468d8af6209a32ac1a511b9026e10887a30135121e26a84871c6114f62358e5889a713dc27c8ff0890f02ec47a84d30d3a13542438db71d622b5442082111e16396436f878d167211fc29e8d270d1a564424787d11df223ac11a810f153a3bbc32a8b69285a1b6a346c8411d62135403084cf039e491c43c88ef10421aea29ec4871d62135405d88f509a61a7472c878d167211fc78586df08c2084442081ef00c214f40cf890717ae2da426e913d01c6259477789c308e61a34770453d876211fc2308e7b0a791e3678580bb11ea210409b86ef15aa36dc9fc89e50992349c03081cf248e1e34477819f12763f54921881b104228449c4448f9082564441881d90d3a04dc31593eb2972206c247490783aa094435248499092241a243c0bb11ea134c34e84d5109a2b3c6938db71fbe04dc0308487248e4aac4ae8ad51382363c59c4acf909a1bfc05d88f509a61a7431584c504323cd46db944b1f9204dc4f9c6ef197d134e26a8e3109a627cc56b84d517ea349c59c8eb108fe3f04955895d1b1d134e56b89f308ba134c36f8d271d6212045fa96551cb1134e05d88f515a22b3c5f88d231d5a39540d284d327f213247424ad789aa29067ef841693e7135471884d513e609bc30b841693e713547188f0b108227cc75881ef17ea40cc72c49f393e602ec47a86ef10821c043158219098a3c0c43d887902461ed441787f493e702ec47a84cd1b6e2b549fc49e5899a4fe24ebc80b07c925e63728d3a924f4a34536874087f3121c1fc48f3a2d20f648a448dd9ede2902456c8f327bd10be5f7842f1e19209e2f99428878f06d41e3481788a22cc422b47fd88f659523d4d50100c11db64a093cc8e4b59e4928465984aa506a301cee301c625e229ec47d09ba31744ae86ab205914a67598a3b1cb5136612c941a891f4244521442f80c2394ca808eaa85f7018475589e51ca50b8e2f48138851b09c4139836c841b387c6eb828d1a7102ee6c184d5041a0b8c6d0849f0be202ec5eb8eed1bda38646938b69020e082c7f4959285c72fd410684d91a4d08361718d830c064e1417d8f111fd60f9c05d8bd71bee3ac456b8bf516d2069c106842e85f7360c301938501760b8c5eb863309aa0ea47888e1917ea2da424681a71652018425e81bb21d10b8e6c193cb04b225241718d830c064e147888eb11df23bbc5fa857b1b290b8e6c18233843209644a493cb0df61bac42392f10e261994336860725fe275caaf8a6302c205ac97382fa817f118414740bb8176360c371848f017e1a849c281cd1baa17c47768cff1d62349c5b484611cb206ac1ed88df11c64aacb1989150cb2249a05fc0bb046602ec7f583e7091e1b8c31984c70a523ac456b8bf516d20844230883f0906069c34593d51b2a237c4a08955086202fc217820d084a19740dd838b1e8619849ec829b10e60b8c86b442f9b2a120c41f821108c24f5446f894108621ea44fc842f0ffa238c48a89550dc61a2c31c87530dee205c39289f3104e2374439968b0eda070c456452981763fac0ef84c7091e180c6c186e30c4e3ad45fc8b6d042211849ea89f911be202c29491711dc914a6375869f12fa49840e68efd1de217c42bd8edf2902369a247cd830dd64c0405d8d831fd62024119c23319fe40d45fa42338c06) (q (ReplayFast.packedGroup 6 0x13540909337046f1a643738d29149a210409b90911036284443b882f2496358a090c061027613546fa93371a522c242678cd7026a20147a890ac820b01ec42380130d321b9c315800b0242220c3868711260204dc2f8810500c24e5441681d915be396c56d8b6b1a523bc4235820b01c60e049de91190c3e239470d86bb130a1d0417485890fd21ef43df859b038f13ec0fc864a820b048400588830dce004c980807b020a2c145968a1f14462dac2358c69038e0022082c1210016220c34c86e70e1a17c4009930100f6041411b83f915162a242798c691bc10fe6090800b1106041411b820b08d60fe428f8385157e2af46348e04846f396c778846b0a3d0416005812111061a64373870d0be201ec6708a4f1a2a04142358cd71d4a0fea0e3c20b07f2491c1be88ed1b1a2c82090c69900f61b9c005812100c24e540e188830e1a2ff469485f11b8e3bea0e1c0131822078a090c6990026304403d800b11062ff438c81390012048408281c316d6287c63441c384160e2c1fc4105820a34a2090c0090e321a645fe8013182201ec26a83a902422c145938b6103830df411b41218d32211c373801318221bec52580090e321c44386862b0716038483081f91eba480442d85a11472261a082ca4d18d101ee32c80138dce135430189fd0dce180ca4e80130242362c7218a89165a1b94071807b1c5a193c230821113ca3894711913c80f7048441380138c061b9c26a89fd0dce180ca4e800b02421f540e08ff511060694005869708d614cc34c86e70c662b747788b6b1d661b94071821126ce10949ed88df11ca197c0e181c700f6262c4c2870d2b5e17c477d857b2b6a56a42ce8105002507063ea800b0dce180ca4e81211b161a6437d8e4b110608640d2800b0d2e11ac287862b15b63bc45b580e30446238c498928921da347c03081c10a4e12f44168927075e275c67347d58dce180ca4e800b08d604846c58ae717c228b437280e30faa20a45e493ed13ca084403095cd1bea44f23eac00b0dce392c41446038c06226c09086990dce13547218e3d0faa33841e08e5b1082223438682650c26391c4738e2d016223c44c8948b0fa256445d147d58c0638f444d800b02422dcc6c58699115a193c716888d27da279412c80611c461f5459648ad8c060484413c6e70016392c4418e5a8c0722b4235889b034a002c090860311062372301c603115a226c005869702421a64373870d0c2623ac420882700c256449ab87d108f657e468a8d131a2e33f4372844d889a522a475c4d511cd237600586971a523bc410589788c0722b444d81210d32002c26a8265111a180a456c69911ba226c005812116e622b4301c8830c0522b623581a500161a5c6c586e71c964fb44f28061104a43b46fa88d311aa24dc45a8c6504462d0c0718e9a8c0711ac0d28ef10c062daa44dcbb3078222b444d800b0d321b9c26a8b8b17ee2f6c10588410e1a17c43098be50a46239c5e48d1d00c220c4a6196392949239e9ca841691371a6426a8265111a226a456c699115a237612c92f0915b04845b98d8b0d321b9c315889b1082223438681370c3e3c7c40d94b910ee21ec33d931d047a08fc5004121a4c21a646c384d50d32048445641e387822daa090cd9f03c62cb446e81e31b3e2b9c34c8bfd27da367c6c584d5143e01844f28121104d23760058d9f03c6220c5b541e3a4c21a6426a813b115a4ca49f681e30c9f0f0472d41e3a65223749f681a511ce01fc32781e291cf0f0477148dda6524fb444d48ad84ca4bc2413c1c90016209434b90ed11a624dc9218e9f104e3a5244dc00b1053220c5fb48278dea27ea40ac07f01022e5a400c05110511ff65eb8ed089471dbc4004045808a128a3f0ccef17cd1e8e3a48ac280df12d4037429d8dc60a723c6c673113517de2fb94d28ea7213477f468d80723a3231cc15b1269024e371809280db00ec03645d9ab76002a29ec24118f90f1e34e83c68a63014454b451b910e002a1e7c58f079d022602180888a230ae447f44a38ea627da246c697134901be2f1806e890f20543f040bd817a2d42173c74b05cd12165348862853b1a2c31c421b8dfa432208ec21b2682047414e83748907174c1a08d74843b08742c392e488bb264434643fb890a05521e0c88300150e0693095af1de20a3c77d428d820656d205dc6991b0d002e05d800b11e909561c28154824f1334424400b890e4f042f8941b0d320a3409382550016018469383811dde14f428f4381890e2ff41c0428d890e506c093825f16d1055637280e3091a1372093c00b26510486067851a80ef04841468076801702ec47a8127090e1b9c34c800b07822024386933724c22ff49f685f11df22da40aa845d1d622fd41fd84831dc2084403f84a282ab121c00583c110121a640938b690dce1c342f8862b26d24c6461681030b421c64004864b01c2067c0aa44839e22120c75843c1824e121c373869909aa1c34a0d8d8717fa17c46938265104e0e066e38ef8831f3ef40c24127890e002c1c08809098e077c37386990c561bec26a870d266e17c46d88eef0a622f6410c9369108e20b430f8ef90dae040c0938f35026e03f438c80090a4e15ec531858d0f5e249c46b898707823c8c94180550a22063c0cf857304461484a5688de8a63121c005838127da3bbc37393371012) (ReplayFast.packedGroup 6 0x394c9fc8104835f11ac0098e52805f002c441802e824704e40918a7a817f3f9c09e90a8805f146c017807b046e02fc6b4801316cd02fe01782371082574c03d802f001208dc420838b01c235a4236831b0e02004c26a932503ba11e405f86330d3a1bbc12a903b20c207fc0fc82d105863eac7ea902920fa411c01c9661139641b448283d7035d077600980e103ba02fe05f88f4846f004c78641dd898208644268f350abe04e44f241d5900a0bea017c51b005d02f614a94150fb900be004807b019e00bc128861703aa2224128846d1f9e04ec11784d508f241a420a82ad05ea44e416182d12226456c4928769207602f40af9092805f033c004870100f6210411b802f00260a2c23684d5075211e489c81f90406439c0ee906101c22d9a0eec4d508f20ea4009828b08da46c412a91b311ea06ac5bf402fa72a4f940ff84c5043221040ee84d51e6a0ea47e4944b2cd620ac3a983cb005e1c947c094b9171a261a145c37d07162c9212ac0fd0dda292a11bc0cf108207bc992422989aa3f7a10ac6371256522a067c01319e902fe729800b08d6537203dc0130016221c5f740138e32004c37580cf260201ec5d94013802602fc6a288f4819f002c44180ce83c71b8c3728ee88243333c4d840cf80f62cb40678215017e08bc26a849f0be22104ac894c304160484004892901fa0ea41c580e1101a0c4c88c8f2504ca1c2c70485df15c504862f880bf0416182c00480e1101a446470440cf817e004c47a80610dc625ba05fc3c10dd602fc98080cf00f63382067c6eb017e52749e580cf024221040f78259129206e43e887130be2004c47a86e30dd6002c0308bbb17b62f945f0852309fa18dca3f925282431baca4e801311ea36b47788bf71dc613f414e40cf817e0964067884103de330c375949d04b2252400988f51792018474a87051d35033e7598233017f085405f80cf00f60482067c0cf03c64fb458241e383c6033c00988f519f22b9a0f1cb43019f033c0f194c30422118400988f50dc6018423e8ff683c7033c230801311ea078c9ab93ed08f63a942c58b8a83c7004c47a8cf90422118400988f50dc64a740308df518ae0022067c0cf27da33f2067c01311ea033c5e440bf80f6048405f41c7901654c205fc0bf108e1bac37d84d5042a130c7bd95fd085a21ec132866b0ce220ac3f78d7b043241447258f03039a1b5ca488f35249600242d28986819f2ca403040bf80f6048403d81e3017e08a406781c700c22ca45824229817e071c0308b2916d5085603d8e5a83c74e5472d41c79716033c5fb407b802601ec082c5d911e901ee1e086eb020a01ec9c281c6820b0414005801311ea4dfc4d188e910261a2450c8b3b1d6605569f68ba4820b0414009807b02aa34a49ca8ba482ab1bac26a8e4b0fb22daa082c8470dd6002c00988f526fe268c4b386890dc606ac409846b2a6a0ebc0dd807b09aa28fca6e820900120c2c13b831909ba11ec22a8459100e04141328d870cd619b430389e90f762e3c7138cbc820b002c00988f526fe268c4b3846b29ba002418588470d121b8c0d588132a6a0ebc51f820909ba11ec22c84d50fb259ac5b540bf802623d203dc00b002623d40d5937f134623a444540138016220c00986e702aa4c0403d810503c656bc9308e2d165a390c05f8e4683c71b9c009807b26022cb434c86e7002601ec386800b09aa0554980820b020a38b40f1821515162a2472d848f0c3d0856005869900f6055410581051c5a078c2308e430a3e01820f1cbfd1c7a396c7238841032f38ec824883100c1055603d801302434e14670407b8016220c00580130dce01ec980820b020a1a64315812102aa210438695af24c217c40cb8b4316c234740308ae31062530c29085772949065e34c86e70e1a17c4420820b08d60414009862b032e0184571883129864d5c290847b2a2a3b9c12a8e08832f11ac10a800a82ab048400986e700f64c04235838116d5048600580130dce01ec98081050d3218ac0aa88410e1a078c0cb82370016004c08286e72602078c0908b42832f210411786990c562ff45a18d1d032d078e34c86e70e1a210400993010c56078c114823795c656442ef861e8453078c23581050016018410acd1d0a3e3a6a0f1c841045e041400986990c562ff40f1819780c22b8c0cb94c307f1078e00588251a3a491c0e78e9f08263a520aac0130dce4c040aa81e2838708d4087845d11e105560e18ef1002608dc03d846b020a1a643738eb31dc612043008155071a103c6b741c380261b9c03d9301020a1a640e18eb31dc62ff400586930902082c117846b1df6332c2fd85232c8a1dac58e9633101a23c445a8943070a25dc4c8955b042a1acc3548581086208a448c8149274d08de005807b020a3acc090cd1d00c101ee09080130dce01ec0e3d3011609048637381212b5e004c0909261020a1a6437386591a2e345467e8d290dca038c4468be311ca26140e391728243002c235810500261a6437384d502422ff403d8a4f1a2a344c67e8d29149a1b940718841111a319c5f1848f1486237c47188b500c22c244058937136e257c23e83ed128a13741458cb906f22892090c13b0026135409086590c3e127a090c139020a004c34c862b09aa048403d8d29046e2104571819707f356443bd8e14824304e408280130dce)))) (q (q (ReplayFast.packedGroup 6 0x44a251c0851266128c0ae8fc4894702142a18ffd2002400c2bf8fd3126637943928fff0946229c7fd44a38a7e128a2bfc7510f3e0ca414183d300024bcc74e4543810a00244998de5061a14e63e490008a370ca474e4509801215f40248507861a400226dc329065e4272253c7670ede46a2243c1ff22b90fae1ac884e833721dc3bf82aa8113469431b91a2810b24cc0448085090e479c8f6819b2272057417dd0a92c4e11aa0cdc58f23d647b48f3879f07d624cc17d819b293e39dc028860923ca1504644419ba3d61e7c6f2835b0336463a17dd1ed23ce42a40a282fa890f121c38c8008890f37944998089010a0024283858f00720c34910814f090e03d460e82cb2356016c3aa83290b3a242c620921b115258a40438c970a6617e405993c11945121e0428009061a48840a78afa85f71964b1390ea810b021449980890b4a16d48f6858f23d61e7c1f582fb21521d44253918f090e3c02253c08512661ab46f28933011202142c791eb23da1e7c3a880c71f020b8487384a712024bec3e044a7ac0e462c1eb91ef23b20fdc97b44a5a51e21ec62242fba3d61e7c7c18f851bca24cc06381610d56463c0cd928f23621b5c59182fb043253821f5c7511abe243a042c089126616d42d285b10b1e021400483eb0e320c3432c92270116486a042c089126616d42d285b10b1e002438c83eb0109121e48289b90f81021600489330b62163c01c830d0cb2486c02c81430eae121c8d587551fba2414485896d11521424042863303c206a40dd9100890f24cc004830d0d66050c28d43eb8be224cc0b080090e323e346f28933018e00e41868f991f363e5c90d87570d5646ac3aa8487120a17344b685050a72150c73b8755121225641948103001224cc063835f033629743ce857f0fa6136c1789429083e263c25384a5039e0fac45146ab9ba2364c38b82192645146e1658aec811324cc6f2870b00120224677850723ce47ac8f691e90a8e00e43a88f0913aa27644b688a900da4794028857d02762dbc043864f00b2146c85445078a0e1c6228dc2731ba2364c4f3806b26821ee41fb83fd08a9141e01c830d2442489c0a785470e963c245b789d90c9e22a46d586591ba2279c1fb83fd0fc5022649986ab00121c6400489331bca0c349138089216e022c90d80510d6615f2045c5450a3502263a5830d007205842be804f00a2440490d85451e1227544ec808912da2abc454805b0a0e022c327863307160dfc33b835b017237fa38bc35b2b9d1c2e6f28933018e1c5c3b589330e2e1c2c004805b0e321d5448588a9061a48840a78039010e1e2e299854113c6486a3b5d1e723d603fc64780510b2247923a6c14f028642ca392c2cb03311c66186922c8e2f1c14355419b8ede0c6c1af8fd103362972382c8350e09121e0048de5061a48b43aa8329090e24343ce895b05de1c7c1af887114b91c2e60e80090596193a1c2cafb18820e14640470581fa1ace0ba915c8d5b05d489c46ab941244e232cd0a9061a42da327d18f061a46aa31bc48925ea1d3230bc57d1bc9180e00a82aa8c031eac1a585d9aa7616a64238f408b4326fc457459d8eae011c158805b0a82593c74e458b80b20514089458982de0e9c1d685a909ca0dda2c2c5470a2116061698777068a409a2bbc53f05cd157e1b5823f1501156e1b3884a8a6f2c8c6e9451f83fe09ba142c74b0ed220644e989d525f223e414a80010509146e01d874909e736ac5888f08899f1014340447d8ad211f2055c0650156155c2b38972898301240b890748947164429b448f8076318c03644878eaa5054251447facbe2c443c5447d82fa1892236c76128c111ae2e98c9688c32bec644807f16f51176024955688af37044f8410f8dd654ca085c10b19b6041c0878b4882172c0c683810b19a50fe62bd83f8886349f42d78716884b42fc18690cc8827002c76843fb91860bd451443f98df2269c476898d28ed0fb60058b0301c634121e0c00d22b90eee2c292bb077241121c6cd1b22b909e6024827887031a6437393c12836361c0ba817f035d0bee07b80c7018a115a14ec60d0b0657b49b1428b832a3ee2114ceb709fa3aea0eec00b01c203a45a341d5a1020bfc8e841af8fce54ac0ed92d0819f3b043ed8dfe8137069c672402f896a004e12d84f0801700bc00581c5002613540ee80cf108220c4004887908f613247af94aa8017146c01781e1002613540d7800b019e210404d84791a4213340f781d4813710b433f83bb1a41002e009800b11060a2c04d8ddf19aa37cc70b884103de08a46f4409b89aa0a2c23c8009035e00bc0f08013013621040ee892903de09a43568cfa813700241be800b110600bc00984d501be121c75781a518ba1aac04d428b805e078426a88e7019d026e23f809a846f457c19a9126846b2074aca422988fa00bc0e4800b0d2e156a0eed371005d063e1379112805f146c017411f8b06183408f818e820b058c1ba402f8016220c017407b9fce479c2a091e4805f06bc03d8105005e08dc20788311082537c03d801303ba23d42ec8e5283bb004c72980132b0e082c114957f24ee25749558e13046a3bd46d284d51596123a082c02f019e0a2c08281dc851701840099589211909460b9816f040d0776030800b00263aac68e8e52805f004c0178d20820b004c2618db71596) (q (ReplayFast.packedGroup 6 0x2596272801092c313bc462494f92c21c941c9894e92c32584392c7250016353a4b0c3930fc5257e1d6895d878200222d0c0fd0b1e18e4a4f87e3118601442d049598fc6253e28f88c4925724ac00449459bfa002c61f47b38efa28f4153801f272a1fe2259c77d07de3da415384b3106201c443c86d10f662d021a1c4e5068524f60b780492a1124d62778930923324647fe4931a2260ac47e2492b89de2a5227fc4ff129d249e8d682b1200504ce035813291d7160c6b248b99fb60cc47fc480d91d622e22d0c8dd101a15fc3a587690a8a168248dc2b12139246615891a692130c048e849079ffa3eac0a08fb2911708048d34343911648a485a8343242124067e9900120063ecc7fc88ff8f3e21c402e80bc8aff15fc90d48f191d6486445cc5471ff50cde19b88b891d714fc2a08ffe91bb201c91348c5a2260acc8ad461782e6185a19bc337213a0cc48514337867a0cdc8c148c3a0020c047ed48b9a15e468c19991c6915b125491048a7a38e0c0490941e583ca35323ecc7d9208d228e19d889b86722f2c11b488b857e400c7d983431ff11f8e3f18e10909f0acc91483412169210e41684e9071920d685b8319203520b6909831920ed20a615182a5003e474a413c7d9063248b41a090b6903311ac1a68b870551203607c91aa900f0c048e648058cf659ea3f1c2b30fc50f0627783c08fd30c0485147e39ffe0ac48d44237846e444a19cc7e3067246b419891d08fc7471c90a833523451f7e55186ff2a7e21f4335956686730cfc19c91828fbb0c6482347d9a1020d0480d47d5a4421aae18c907a86771aac8d6918306764272355c6ab1bde0cd485c46aba3a20d04851457f8602472224ac301239508069118341216503e61809182800308043758867108e000424a874d01f229243ec8c73108232ac3558bb91bca24cc063836306c21f542bf91e281f3000424a82010dd6219c420884717721d346f289330e16031c1b1836123c603e43ec8cab18e61f542bfc49b0afe303a3ecc84329ea47ea07cc01d14ee03e23eac049076e0b5cae047c986c221223e0c31b06ba463c159805d14cd1ef6335842c8f730ac47f340bf817e41823b5c14521511c5e1eb90e6892b080437588671082211c41e80010fa231cc65583231952208c59a8b7b092a307438b802f181e126ca6488728e2f31043fb838316362bea24ac201064632a43758867108232ac411884718e620f400087d10ed6102c0178061181e125438b476b84021bac43388470e160002100c3231952419c91d87c32696303c63980611a3a31520f8c20103e21a023a8cc7f0ea2221c4428cac8ea332944418ca68e9b09cc6f24725983e305c4438c1a8b2345748ab859122b11c5e7f294728e1737943db8db4815b007c00b80ac8d5b0abc15e91a88d5749843fb8ccf0c164f044d84659a34e16448d24637892a128467e44ff8e0213fa30bc3c1001115fe329824e8aab24a42e543218642428c18e909c86430c844624543829e052483d42cd859a3f12284c74d1ffa051c7d940db81b6424a05ec76f0179136e1e28c0e894f24f43348bfc894b1bc4a9944a3a1020ca4823446b899254fa1f5c0cd0e2d0c8e1918c8087a74e247184393916638c21c3c3871f5604fc7d943878286052480d43239952221c4418ca3021e32aa17dcb6716d222045b542cd829e4562141c23f04d9036e0a18fc48087350419183212171000600082ad05060b340218393070e463c15991e901b60bec8f392d915f6328c30285fd1912182464b42fb8ad20bec0574393859a0a0c0018932870f0b34033893300920a0c00082ad014e0bee0ff913880870b341418933000624cc02182cd850647b400082ad1bca24cc0638fe705620afc8c791e907d606648f190a910e20d0c1c382cd094a44e4b14817508d6479a166c001050647b46f28fe70562463c15f91e907d6478c43882ad1f0a1ddc3c681991f0624cc06382cd05f603da1c3c2831fce0a0c8f68de500020ac48c782bf23d20fac8f18871055a06648548933070e44e40ba91e71956174c4e38c96870f0a0c8f68de500020ac48c782bf23d20fac8f18871055a3e143bb878d03323e0c49980c7059a03e417dc01520e21014a9f855515fe020464642cda15247b48f381450ba62dac4e38b60850700040048283055e193a141c00100120a0c1c38719055a24cc6f280dd059a0af41869226859b24cc0b682cd0eee409c1ac8a5d09e254fc4388ed28507000400482bb0a0d02ae033804902e202aa04bc2bd05763ffa042c2bb055e3f4a000c085000247b47f382830726479c04b82fa872724cc3e48de4850724cc0248de50afa000e0b691388003002438c80850a860004001830d2442025cb13846b0cb1025e31c89328007141c0044001810a379449980010a12141c0b6830d22b900062a189330002128c001922d244642e404b816d22bd025e0a38b0b16ba164490e809724522c4c16491ac8007150c00084a3050604ec6478c1d0146322416482d509b6129c1c9891f123622444d9800323563a9c85b400389b61e7c00185f30fbd0a0e49980438092185a001c75109b6469c859805d050612241e992170086025c00144a3965624ca001d21f234e43f4533934310724892000c543010a3ff4800900309463ecc19781470ba60e4c48f891b257e22e41e980010006) (ReplayFast.packedGroup 6 0x3fa075c77d008f03aca794007984a001c4f1804684a7103480840f990621242023c0031256011a044c6f1198d011e01a83a9199a0eb414f89da800f000c07c80070efa0d4402383a102ee0a9c6ec877d054e12cc47587f6808f000c0038351070d001e30b8003000e03e4138800901fa242402388c323b6019c162893d0c720e9c30484d30fd20d3412988190111011e0048807008e0e1e16183a6808f0024484879f01fa163c18d834d069e229c023827f132e27ac2bf92c7115d036606c8fc4841f0d4416183aa81f3000c16180f8831f4c2471840f98c2e0eb206cc2bf22b5022631788a6800f00241e08006808f24243f484952c4e05148754035802a0362003c003058e0e4a001c0351266001c1078863235646a43a28089031e00d48c780010016000c1568de501f2193c06393390276028ca07967d008d083e2478089806a000c16b8007031e00d4000800b00063f4c8d5918f055a3794282864f121e050c0a788f9222642748d3891d09ce2a1c1c88089063627648d6418f806a24cc1078007235600d4000800b000638c4420886310ce1bc43778ebb11ea55448d28659045205c4052818e808f011c8d2420f800e3f4c01a80010016000c1568e311082219c37786f111ea141409d820e800f00d4003893284031bbc5e040bf870e02fa003c447000e03e601a897d1bc9001e01a800700924fd46f24007800600d416b8507088e00d400180f91bca25f40ba84f10182102c6f280c715c2001c1dc873907961c1410040f98a0e04ec22380350006379405c8411081603044be8de5018e000400582ad00122b8480780ff01f2140c028805b0a02112c38c8329072e1d52283c447006a261c6f245038e561d6c5ba45019bca1edc3b8801d0e9a2f1a247c2d50005112e8f591e723ca01ec2474447888e00d44994447806a00040058e311082218c43386f10dde5544223844b02e205b42c88eba889700d400182d7088e00d40008e311082219c37788f50de2218caa886bf00060ab4470844b2499128e190895e8897202c000813b01aa002c4b78ebb0d0a112c2f881750c223b04a5385010a06457489c830d281d112e06a942b089605742c8444b8d0a14cc09d94171d8217d471f94a71ffa016c1868d76888f38c442088670de200d400086ef11ea083e005896f1d761c2c1078e36867b128c1cb8fab0eaa4202191c13f212508863b591e684031c5c8ec40db81b644e207cc5071fcd00d601a91ab00121f74001820100120e8401a91ab130e03e2100c035235608043ee8008840300d45008035222609bc0fc8e3106464354420886700161bbc71b81ab1d8d00d6223800304420024100803502ce0e3201ac0030442111c100839d074204ec4fe895f00120ab46a88827067a1edc1ea8a51105a005c068844b059e1d2c0048f2b0f7616b47cc907f20023d0401a8b6f0a66151c2a292210a32486a2d6c0090db20c643a580091e561eec7948f4100722dbc29985470a8a1aac83c85198b5a174428c4201873a0e844af816f02be05dc0b9818d04023f1444e9092888f088430b8c248443088422389871349111e110844712030d241d44447888e0ea246ec4130645111e223870b0012237483f80e1064523760018221068e0d2c18d844713fa0ab446e8745059e1c2c00182ad1202016c4e98a6704d63d648f948dda16a017446e4447844227f400182ad031a4a541d4804906360d241a3890100b6111c91388dda4521cec9084221844230922d0c5a10662413c0a591ca8b43483c0a59076894b0ccc827422193fa08842d08008844327f40018221216e25748e7922706660174223c74b094a257a110c92b13fa000c156822100b6111c3a283a9094b0ab418d8a6701fa12948f9444791ba473422390b484430ab450f8769059e230c7ed82211f65287e1678ffe94170d045334a0182e6444a4fec2d1000527ee0b3915c93ef05fc8ae49e382e645724ecc7710bc24a424ebcb1f00162bba223c44711ee243a4eac4891ff5274e81d813d2125271e4e3907b027a42ca4e3c14b028a406a4e1d0b30666472a4afcc41001637fa44ec145113a0c6c1a083a902e6457a44ec89d07360e84593489d96720e74385cafb00162d3236cc3191f550c86190889c8007257c00186d90002002c6a7966f136e1f0c38549b79a9e1d3eb3784b71ee51b660018d6712be00040058d4f1ada59bc7b9868f2c3253f491d953308f601846998cb90dde1bc40e78a61162e23d47ba86d9034e09745ca4505a31e46ac32785048e771e7c438833f0179141601c8d968007257c001918f0d5a000c8d589b712be1e64ab685630cb246948d5874f0f3214cc32780470e7614124dfc2b323d126e60b6915c800726dc4af82af126637940638049000603da4dbc95f136e0216042918e936f257c3dcc0850f7126ce4d3906701c60bea4d8c5ef0c4526964d28008934f3bbc77588811de1257e004895f129d0cf619f833d15a6352c41a495f92be2696277838c8ecb1d945d5499180162dea4c7c17f1261253e4a7839312f21c924c6c00b1d7525e63f188c582f223124afc95f031a25e44c6815f02ee05cc0b7839f0f7617ac4988d331ace3584445897d0bea35724c6c95f12f2261e07e897d8de22f046294979875a05cc0b789310e4925ce6a7800b1839257e30b895e92df3b344b3c00b1945))) (q (ReplayFast.packedGroup 6 0x21419c804519de18ac3d8827300121f3c52b81ed1e4e03a4423833a8437000400787b111a247748dc87cf09e20dd42d5815d2632099a075ce3100021d6400787b104e603c414984d30de20f0407585a3067a0e841cd918d176207b442380d10436188c3c792e51ed63e841a08f3081d703ac17d84ef03050f06000800f1c6247741cd833d926a59ba19cc339067a479c2a18ffc867b052c0a68fe686770c6c185833b0a2604742dc433ba31e47b47f391e70b3a479219cd0610a863eaa11bc7b123720ee406680be840b1bc45018e88826303848334045a0c20cf48234023a44a43f402291f8801f0814011823706760f0400783390261003e0078023040a37ac11b80b927121bbca3c866b173203fa1e0c4e7261104be0ae812e86731cfc1e0408da01e2b845ba4023804608146f5800f0002106c718816102ba056c37f8aa310824e2416b8b8d2b2219ac33f867b2aee15bc2de80511222219420b9343011904be68c8008804708dc1028deb0002008c19d84570b5616dc09883210672030c25c812e826300046f585b719de4e243e587cd14f24c72011c23715461bfc1028deb0002106c061930910824e2433d84570f961f342df961f0046090c098436f8cd65a1a19dc4b706dd0b3614182cd227108de11b8e31040a0cec8c642379c62081411b836e88af081422b433b86720f04273873e846f00242738d18840b003c10283a1073a1562102c237040a0cec004930909d313a42594237846e1562102c23700020ea419d8205018603f42d585b7247604ba102c23700020ea419d85690b6e4c2400782ad040915a611b800107520cec00782ad02024c24102c4e904090cee11b833b1136463219dc237067646322acc8a3167108de11b83532612003c1cd8e308a330ef417f8f2886e30b3c0754101a096146435f86d1020108168af9113224e08148ac423786ee003c004839b1c62133411b83708a331f3c3d7904a86e309ac2594305969a2da44438b66846f0e6c71884d300024e24415882f00cb0c1492580fc801f01941b88deb0a32003c11b8d32801f01943a7800e8a330dc40328b0b1bd6000400480fd1bd616dc6978d670c0a38843048d568a133e0c17a83bc86e301940078371073e228c699437186e2003c004850789de12ca282d07d0a070bfc8e645019556471a23ec74f074d0dc6000837107bf16dc3fd437180ca0e9c007837109de45621b8cd671eea2c2c71086052c6a355a102c7a70906424a032c47d1bd602141ef847d1bd6021402481f5001e0004032837103ea0214826872f05ca55b42808775040a35e47978f831f3e17b45604371a0de13041b8450185ca1e642b5951a88fb11f4007800909de24c40b784b3924a40ea23ec00f08fa258224ad56d23ed11f6000800f08fa22cc49a956d0f320024a3681d51962182417d84951e1a21c427784e522a912562fe8f151df5123e5b28bf488fb003c2c4893487bf05b41ef437186e20dbc25a906f01863444098856b0ab21824b43445781fa37aa007c725001e0e4c0fa441b86420dc459c42378642057411b43c1a31e46cc19a91ec840b479c15791a683eb1ab44df918e810b1ee4042400f8e4a003c1d6816702ca24c2007c33b16720004392800f1e624274797891b05663ecc85a879905ca38c42b5951b08d607d420d400f840a003c4bc420592b2003e102800e84031d6433e8200840b25bc0058885116632aa007c00f0fc623144ac420188fa15a42d189b0801f0eb4007892723a205bc7379080801f00041d680d50012003c1008df1131d080648c816f196103563ac96292b064622044d1ad056648a2007c5d31d81001e03381f5081a0814abe400386b2115a000c0071266379406380d50112000400580030402003c05c840b10820f0424787c30ff1123e6f2884107821bfc49980c72a5a21dc43d95610efe12e41558021043e17421e0c35d096e21ea007c271092a0f0425b846b06b626dc278887d10f6003c269816d02ea19ac3bf90130c5a025a100c0071bca24cc06a808900060bcc123848f01721bbc1008bb0848f59bc1c8809702da13c41ac85c081ab001c4998de51c6200040058ecd0112000c46e886317722104347880b10ce1afc37886ef2aa223d41db800b1d76210420380d51d9a063c1e9959106b219ac33d877f00c237fc155806b00ce17bc76085f5294e29841148d0d0ade05d41234089800e02244994495878254b4b0c89ec87830d743d940898112001c00183b71bc90bce3be835d052d010e0218fca8113001c6f28987000e38c404480031bca031c17983d310821dfc3018e8281130f040018089000e3794247c29f04e20d6c26980b90dde218c433881d13990f060018007031e0d646f24089800602243be83c1006a0a9a1e0c0030112001c1ae8de48113001c0018de50782123c04484950896094e033825327dd1256a9691b08113123c0038de5000609c43bb81991f16134c0448f8e891f0f040038de500060d6427893090722111c225c0972cdd111e0ff94e6812f025c7f382bf23d10f060038de50006063c1ac83fd10510e5e11f83ea844314241108fe6870f274c7e240eb938e241a003c0070586000a003c003000e0d14075838687231ddc57a43878006001c1a2867700120e944149619070e20d45698f1910850e1e0018007068a0e944e280c712fa) (q (ReplayFast.packedGroup 6 0x5b40ad812912bd028e00780450122041c3f7809905ae028c0b6833922b10ee61b684c3099a1324133c96f00c206c40dbc00b110e32a20d8ced11a1a3a4468e8e36820f000404885b7027e011400781070c42327c3f78187a3ba099a083c001001e02442db81711f5e0b5a048cdeb001e352c0488187027e02241824091830e02440228841027e1bfc000800f0f5606c464f8305017e29d40838305017e216428f81b720c239143fe426786422ce20c3c001001e1eac02286ff108202440d88deb04ce04fc91f8d4b162a2e340c38f7d1d250ce65568edd1dd617cc77a42678122011442086ff0002003c3d582670fea1dc40d892b305ad0bb647a8c9c84cf02440228001001e1fac2f086112b160b5c04f813f16720c840228929082d06c66f586f1001203ac7a04091827e011400780010fde06c418282670c420242133c7ed0fde1eac3e6826710960b8e1398dea84cf0d846f541b1801e01143f787ed027e00043d5826705c637ac1398363109653d43af81b100110b8e266836b030e3a4c0c24267801e01143f687ef00021eac6f5827306c2212c3e692b3171907c64e191a6827f01144b2813e82f73e0410f413f808a000400787ab1d0e00243b98d1882530c848ee8186820f4c54432409980023ebc00740919bd60d8c044408d89660022022c001027e38c40838045011a003c73f8fb50fee17943d587f30e6a1cdc3bc83390122056c16b40918186104405c862b05ae018c02480a90d3613fa046c045020e003c1b18deb1c62041c022800f06d613c40ae8001027e02e420880fd0b7a16dc04682e305ad02363d587710fe2562c2f2869b1d4501160838e31027e003c00080b90c561bbc0228e7f231a0cf4190405f87e21d02022ce31020e003c02f8deb06c213c4139831b027e07c405c86ef0c56104409484d5055a00040048f27151e023409d8091013205ec0829067008a06c40748853134e3cf49a085b90616463c85491e70aee4792046c6ef0c561eac17d8089011a168c10d8853108e3f1c10082f084370bb479e408da47e143c312405f9c6204fc08380b90dde1044094800f0002002404685bd0b560b8c02f84f106c23462046c0b9175e0304208840b247e1d7c04641f182520b5409f4129820e04fc007800105ae2e343d587711e0a1fc2083c00f027e38c41cd800100121fdc8c683a105f61eac3f9877b1d16041c83580f10b061bc43bc87370e6a39fc10d80630c72170c28c804d096607c406580a90b72158469f812904cd086e007813f1c620e6c00080090fee46341d082fb0f561fcc3bd8e8b020e41ac0788f7909de139420580c12226086c2d088b88437030c7c082e1079628c2083c5830de249b42f485b7073639fc19d80e10742086c1dc860107aa29447978201264e041c60743b989d20cda19dd0471e52406c30084a48673352c6f54323a43e3ff42a2921685db33b436b41f585fe3f6a09fc00f00024dacb3781f52cde38c49b5896081a7122490c4089811204fc0694045a0c2411c022907c83632a3ca9581b118da0c2c41c87470f8242a2171c04901ee08047398472840b104404680c0836307d41028a8e820b13dc27c82e281130c8c80d403d82da3462007c00f00021ec401e8089020a54b452b84b705d9041601e8001001e4c2408280cd06be07b2082c03d0112000400781b1055a134c3d88273271220ac417931d0012492c5c694f50ebe09340828a8e836302240c5c39303ea1c92082c1b1107231b2069d0a90282479a044c03d0002003c044952d13be4c22044c001001e09cc3d8803d01e2134c0448aa30dfe4c244ef8347109a59441d28b3903da3d04335867b263a1bc49398761059e15cc30e888b155a25ba044c759087d00f67188089007a000400787b100120cec16b8411081602e45d786ef01a6033403181050772167c278884719da48d422a875f140e0f2c3e784731f59034e05c86ef175e18ac20887b106723c9c19e837509ce12ac0c580d2867b1ec42ec433b807a02240fa966e867347748dc837483632a3c3a1875f18da06c4185918f23da42a402e8a0a864741840a3907a840b06c46364131828e424a044c131001e0004078803d1c620e841cf966f231a022442784e5213a3c648d141318002003c718820507361ec4a76800901e20bec8c681310fb1086e2778386840b0e9c718803d09aa25844db4201803e254a0dbc3232271034e060840b01a506c683090470f12406a069c4f10772005c01383cb036e0f42022c8fd203500f602282d500021d6400787b10f9e1bc401e80451c6206c4100810501a612543cc42018002003c01e80451c6206c4004966f05f604c410d41b1818e012408280f6807b38c40228001001e1ec416982930de206c401e839f02fa1eec2e185630f3100f60078001008a0b4c07887b10526080471881b10f32158c36282051d121b2c2c3803d077504fe0a6813f216504163d883b903da0414278423796460dd210dd061055e411a0c5c8531e7905a67e1861c81d73e0c1858f28808b00043ac800f1c6203ac042966f01721044315821b008a0214b378411017218ac10d86ef0002003c3d880090f9e3c9c2d1818b046e139c0b48a5706ea16a211bc4f10a6e06020c5c001001e1ec417d823709e2295c6768bcc808b0214b3780b909aa1d6419c82fb0316139c8338185019a) (ReplayFast.packedGroup 6 0x36400080a3007a0e7c0078351069a4c240bb8173004603548ac915f0842424a01ec023001e041c01e80f9020e0004011800f0f561df481380e7012e1c9404c8f72820f008c01e805f8dfe003ca7e8841080e017c551846b27121c941c9866b012e019cabe405f908253f400780010f560d9c02f887929ea1c9441890a1012d00f600480230146003c1c88e312cde091c01e809681cf1df417240a38146008c00780e7020e4c241a680f8823f0e7c07c41179da6002c655410780460024b3782772a25039e0518023001e041c07380f981f24e22083c0a3001e039c98483591bd5039e71880a30046003c07381070fbe58642738ddc820f039c0518023001e59bc8c68391008b025c80883fd008a42a415e90b481cf028c2698023001e09c400080e7096e586442487270eb23dcc1548067012d039e05184d30046003c138800101ce1bc43e680091bd60d6427880eb1e4e09748338105020e0a844e6924b10ca3cf45d7880b12a2090410489f8820f097420c4105891e2fba073c02301ce53d40048a8f2cde269c83380e9057a4182073cdeb25a20002051c00f0efa00043d5802301460d443f983511ed220c42dd89e881a71df43d583510fe64d2c7b440a3801e008c6f580478efa0d7402340998efa1e4c1b393348047003c161802281230bfc851408d83ea3eaa01dd2bf13aa1a34069403780761e8a011c023006e003c000884127124c24ac8877f011a02441ac8f070986099a048cb390556010c00f81ec811b00040078023006e4e243bf827109a620ac925800910825644a9694fd2a760aac00a801f01fe54aa02fc77d04e21fbc2ad4037801e008c01b805f0aaa003c16480010f561df4011803700be1fd442082711bd636e40468879106220ac155924b1bb1023600782711b7237ac1fe89f10042047c6ec405f9082003c3be80010f5609c43f7835d06ce212c43c876129ea1f34335867b0012301c16485730c3a04a46974037801e1df400087ab004609c4a7e801126961fd443a89f1004a02e45d786ef29721d7caa640238002003c0118a7b006e017c8ee80432319017e7188001001e008c53d8037231a0b240c084e7008a42a485c832d215d011602291ed1e32478a022c32f0656485201bc2710f561df46678f790e81008e7188045006e002400080230f621f2c3d787ad06e612d42558f710a12017c69785eb0672139ca05405f82ea05c405c86ef0ba2045c5324023801e0a7c022829b04e20004011805f0592139c0c4405f8b6e1f3c466875f040901160048001008a1ec4a954045806e134c007829f04e2000416480b9030a2ebc377805f2496076c3af850f0cd205a201bc00f053e00043d5827106ce0bcc6f58e31004713c420880b902ea2ebc37781052496017c807953c801f003c09f894f001e04fc0c5400f827e003c0488023006e057c61740378002003c022813f0122008c01b8841020a02340b78098811b00040078045027e02440118037020a2104046809987521fb41aa887910560192046c001001e0244011818d073a05cc046858f0b7a028c083408d8002003c022813f006e063491f8faf0ec22ce46d1812903e100de0bb85b70c421fbc1d44023812204fc04c83a90122000401180f102ce0232011c099012204fc1d48091059e00dc08280910146026402288410dfe000400787ab01ce09cc1ea8a510f76005c06885d100461bc43e6821d2912181c3bd85748047011442080990122039c3dd86ff001e0f5406885d114a23df400b8037030604ec05182ad027e000491f8b9f1aa61d7c2f4867b04d221e40f081f9088a0f4409881290046485a098d21f235241f487f8fff243233cc91540e7813204fc59c80370122028c02286ff001e00046d181f102521d8491f86f10676002409d82ad12de04bc4438c8101ce07d43a582ff0a8e2dbc8c1412f9da2002c65441298ae2203475b8ee1110e3b7201bc045001e000404c803701222e7c378817f0dfe04a47a686008253028c048817d02fe003c0008099006e2e7c2c785af020f424c8ad912722263f148ab8333156100de048817f02fa183402280a300120004048800f247e21043af88650dde1d8415684b307aa289c8ad91131f8a455c8b090c30ed200da051c2d1012102660488045108204fc00780010fde0e741ab8355060a21e4335867b05a20dc431086230b5e0b3c2b94091808a04fc000800f012202643b887eb0fda47744af832105ae056cb0b40998122000405191dd01320b5c31c8128813302643788091008a1bfc42080010012003c3d5813f0146477428492370b7e041c3fa8131025e562c59c8305139e463c8d9833123c621d4034824327d62e4c35182cc8263000400787ab0fea49b4ac540a3812204c416b8639014504c6048809900020114420800f0b7a041c051836b10f2562c335867b1d45028e04c80450002003c09f87cd07721fbc09c82730f91026600080910132477405182d7165604a609f84a28147000400787ab01321fd404880a3027e011442081070252562c59c800123ba1794098818706de21e20c3c5e5018621d403482832636080c7658ea28263444c89c831d224d04a604c813f0122061c00040998146024404c82d71656024416b8c6f020e04fc022836d060a13340948a2504d904a68ac81312271028e000813f0122041c051809905ae))))) (q (q (q (ReplayFast.packedGroup 6 0x2ff4096820b00161c342f8870b1da63adc76086930472018408f897726ee055e2078d4e8263001c5fd8131190104fe29186930df2073c41286b1286504c637480070d422ff499b8bfb2602498402a88410e16303c6448c970262018441893952092084c63941318d2604245ce4121932a2eaa003c007026204844a4826301f104c65bd8121800e04844a48263025d04860038619278204c4003894904c611e400386192782361c341866d0cd619944a4825904c61ba4930800902421e946258c0318ee06a440986f9038a07a4411882518b50486423845b027e4e54216944908f610dc9b1812102ae26746308c3d038232520abcc47186a07046284121aab2032c5ff80d518020484604413f88b604fc0ab88831941055e0ab8813110631620abc1c50df2220c6468c592be607a44ce8c2719d611ec24588d5188a24bc13b83e518420ebc713413f9106304a098c8f51292098c12c845b1a8a04b60058d0c825313244244121904a1bd4619411f9ce221c4b19410796f603e60058bd2800f001c07c86e90c1613b43894007800e041c5fa4101801214d40774007820203e43749261020e11dc27680090e26506c07781bb034a2da407090210b6e09e45488fb72362001c586839b0849041e08080f908b613b4004941b01de090413b853501722c2a029c25b00a504065bd8ca901f2498462a84ed00124bc4a0d866b04823224aa58c970dea06a44098cab104607a40e48061081609dc60e40f98dd2498437d80f9094e182c2c18bfd0e264f045a986650cd219ac94b823f047604b44f49423024103e607c800b17a61c2c93080f9020201fc005845b1b5e38dc070899a8203002c75b40f999022dec07c926115f6322426d8c9681f32dec57d80f9025e49849e08c890be21a6402f93ed108204dc09c8a45192e018409381c9070a055c4af40f996f62bec07c812f00fe017c9f68c97193a018437a85230c4e123446993a881f3498464440e79046285206dc1c9104a100206cc35307510356684800b1815034e581800b15d5032e681800b1809029e1058cf681470f5c1f1915281331ca45de40979a96204203dc7db17c901a62618c7480bf002c02ac883195500ee37088368047051c0a68fa4801f052c80c4007800e01f40408bdc800f2d5c0418ae8800720546ad4001801e000c000800702ca0d3c16283a6800f008c007800300020d3c4fa800707de0eac07c816701b20792011c0030002003c1a789f5000e0fbc07c805f2cdd001e00082c3001d0006007800700060fbc02a80f90002008c7188d0100d600ec0b180cb04a6139c1fb8deb19ba281202ac023001e000c00383ef06ca063c1ad803b02c6111c6f54023801e001c00183ef004603e40358f8b0895008e0078003000e0fbc1b2818f000e003c01194fd2cde0e4404b40238046003c001800707de340407c966f231a0bec1c1840d1fce01f40824023801e000c003803b02ba008a01dcc2b09e1008e0078003000e00046f5835b033228147a3809709523dca003c00f0592001c007800300d6015401d956b004638c442081ef0131008e0078007000601ac02a803b2ad6102c155877f0f021cd405c862b018210443808b83018600048ee82712476463417d8023175e1bbcb0f807b0c4a179c3688ddb014613c403484ad05be592c3208a30814704142738fd9102e419c03f842f1dc22204771407ba6361a6c5cc8652807700ec7188007001e000c035884100f60266116819a80f720c4af7403b800601540ae81610276001c00091dd055a003c03584d50596102c05c82ab0c661e0431f8d190076247c1cc807b0e2a479202ac003000237ac678800e808b23c4191404380163222011c7ab25d5001e007800306ca0da40c78007001e0a7c001836906b6000405c8deb175e2a146778064800f003c001836506d2063c1b2835b1c1e13c2001c00f0006010c162800700460e9a021c00f0006019c0038043204e3e2c3be80f92cde01148c64043801e0b24001c0070046000c1d38023000e000c007839100aa026402180971ed259bc9a58724813302fc1c384ef0755015618282fb26961242001c00f0586000400180230086015418280db1b3a0882021c00700024774011804301322c9a02ac0070002000c011800f0f561df43fa87f3269600444f88f8f0b6e23aa001c00f0586001c0118001017e2c9c18282fb0f86000ca9d80428007003c01180bf060a0bec9a587c30022000c6f54007800e003c02a8023007b0b0c1d6400780aa00f4011839b0146029c007893d23b61a8c00080fd0b7a16dc2b6866f0cea001a053c00f00aa00241a28506814701541cd803d004611f402fc4ef01b1015602a80d300be38c2044c403099d015626a80d3007a008c00789b7012e019c02a93ef0146001c6e18f8280ab003c000803d01a61354a7e89b700460bec04b8067011203540518deb06b213c40fb81ff015e5a34053810500aa1bc42d180090b3e03ac423821a80ab412c35f80551366419c61c824081ab0d746f540d3801e0b24011800101a638c41828221017e16dc31087ef0201034e011800129fa0bec1108a85017d028e7ca82bd1f0900f6000803d001e1ddc1724099844216dc080403d8596003a011c001001e008c051803d02de026495283a501a6047cb37834323190266051803d02e605bc011839f0e4a) (q (ReplayFast.packedGroup 6 0x14344d34203910212646de8ef880ef095c25a934500ee268204bc657012e1e520cdc5f3033505ee062817a81570b2405541f785660a120f3c83f03cd07d61ae855483e3001c1c0408b8582022a017c007005d07a615b8788822b207408a40d584820352099c35b0265056e0ad845c83c719e43c641db8b7a11b20d8c007160d061e00383ce823b39f408e418585722dba0abc85114d904b6a95859f0fcd04a675988811d6104862338000822b14547df40adacce0bac8d880ad0301034e685800b1819032e0058c0e814f095c08a409b84ea09cc3a98aa080ef1b0c336807680bf04a4b15813880ab04944ff40078136017c02a8007014e098c58c82410dd611dc59a94fd09c200240dc8b1b173e06ec0778b1503560fea053c0550136001c37d86eb108211dc27684e100121c440dc86650c7a0c4a04dc6eb00be0154420800b000e116c04d93852602029c06580d301f306c403040d3800e026c02f805508b61bac98086a1039a048406980f88243026c02f9385025903e6003898d00bd032e31586a1039a17c4375930100161bec41894c326ae5644571847b0fa214842ef877b0c3e042c3fa85510f6a4804104819f01961b9411388df2556262c6e493871a0d032e5a38d052a2a3ae2053c00b11ea029c1058413147e38da053c00b1a1e0fb40c2409b8dd6017c02a800708b6026ca0080a72782506c3098259082e2104005939526ae564423d87d10242055c37280f92caa33dc065844d1a0d055e0058bcf1d7a2edc6824121801638da053c6eb280223d40908157269e105c0c3939526ae11ec0ed8813001623ec50c80a683b7002c66f88971755048683184168137017c0058055000e116c0ed8265283657ec47a847b0136055c44b812083b72b1402a40d384164e5438580d300c24ef430f88df032e4aac9c8895e81a71a84105800b0e160a3c9de8ec111be56bc3d092710a4a4aac35e87ef02062b8c4af8dc9093a018204dc0d3001634141328b850136032c34f888c83334b54030416184160f6c38d8dc882af002c6878d4517a9017e02a80071082017c0ab826316321baca7e81b916362e7c4308a330fea1c9ca9241579902058402a805f000e055c3759301082d055e37594012602418ca618c55181e323c6398b7b1912310410981c502ae070c9e08613192d058602a805f0dd64c04473415796f604bc9dd8c9c80bf002402f819909da506c0b08afc80bf017c00380fd00aa21040cc8e99280a076c07794fd02ae24e4072889915d62bcc16d827c82af2cd4276941b0376135429e815716f5076e02a87c303331c2c640805f01ca001c02a84790dd6392c24f85f1272a116c0cc81db03c630dc26e8963220631020f1c0e50986065c93187d12b36325a0edc05508f2001c3758e4b181d0706240886a833713f43438523042906661c58afa832f130c730418b9c7a540474a417180163b4a0b4c00b1c6e2f4c3d48e9080771a1c01d4165920a3c02080c9890b35017e0038c8e80ab001c22d805502ca05a402f8dcb04c62c6412081e30c4e0404375847728222c6c00485f101de03a40d5818b09fa4f0c4cf89a3130a23a493a81712c25062e7728ed91d2e1bdc2bd8211107e57ac35c4171842237549e58ea08203001c0b28eee80bf05a402f81011f262d8a080c00702ca017c5af816900aa116c3758477166a13b4a2b8b4500122ba40808b5682d304bc0b2c055000e1bac0b2847709da5044004941b28ae17c4077824103c64dfc4cf898502d203a41c486b5042256dc2cc416984ee02e46ae41658dd60154005800702e24c040b488f52836096475d86e50016116c5e98d0d0d2e059471b416982e201540058007131a3b4c37186270dd65004980800b000e2f4c1148093133238dc9df8d0d279608cc0b441878c66002c0d3876482e3017c3854101842204020b2c1a51b11040627e81a7012649fc4b440559952015402f80070dd62cd427692f128223154004945728361a0c2f8824115f62c6c4098c8f1912325c5bd84fd0af6529c0d483190b2d015602a8c8080bf017c7c9805f166a017c08081610482001c09d81bb09da03f400480ef11ae06ac8104161966a001c648813b0dd613b4a088c5501fa30c41208b7d0376515c46b81a9191601fc27e8fa71b9a40aa080c05f166a017c09d800708b6040423b86eb09da50440dd80fd00120904a2b85f101de0394370815716f64dfc115899f0d6a08444c28bb50b31055e0778813035240c4275885b285d040602f800708b63ba408080071dd2017c3758c5509da0024a2b881316ee324c64381a90dee208c0f481c918be102c13b8c1880bf04bc02f8ed300be0584350845b270a0734640816502e2343410593bd143a239446386a1039a17c46d78eb700c23d3c0ab416580be05920c2ccdf29ba03520b8c60f1a1a0a3c760416182c211e20b4ce9116e23b020b2c0071d750586097813117a604c4003845b0dd636bc75d80e519021a5c71b81a51336138c111807f1a1a237c4718eb713164a24ad790ed1a3e3b04030865f051a4da2098c05f025d001e098800717f604ba098c0070d422ff4374870d0be22fec98092610262002c0b08165041621043858eb71d8205a40849395027e01820b4c70b1d6e3b040cb8e9082cb04c400580070dd24cdc5fd8d0c82c304c493086e9000e4c045fd93370d42) (ReplayFast.packedGroup 6 0x1a7412683a1011e559c37f822c811f0024077818b041a04e46238c351892023c53982db01a108360048703053e0484106429f8012443417e9112849b087434e802705420a0c208800901de3dc4315818b0e06559c5d6820d0242023a10ec28302c23152068c4e52309023e3968c34804f0a84050808f0506062c00480ef004e315416281608143211cb2b402783da54ec01380d1108e139422a92f7090a0f2a047c2a105060024077825d011e02843f394d7030102860ce91b0811f007400480ef054209cc20887bb0142023c3cc821d151e0adc06391dd049a211c1778f8d0de20a7c43442a1a9fa08b4141cda11ca504e6381825281f709ac122401d95b203ec27a801d0d32506c90081f91b6103ee00e8db9159a2204377883b15bd00ae49080f6804b1bacad7401d804a2afc378801d0056291c0058ab702c220ec5668a7701ee0a0a012c58f054204e427a801d005600945668ac70dd656bc55c84fd148e002c55b800916362cd407d80e9144602a46c28a2e85431c0c6dc8161148d0a0e09c84f509f2244a12fc5b725b108d655981e58016291208ac40d081e07941d6811483cb1034377869d0c564c04718883315c61dec9c441b588de118c2348c6a822b0764315869d106606d4340877b081a045400383d2836b103408a800714d5045641981d90d3a18ac206840f022a0b7c150877707fa0fdc36386c908aa33441418ec91f460af46964115881e103434e86ef022a06d40f28dfb1eda07ec2b1864a83cb103420781150dfe1bec0f241b58dfe1bec0f287991ed9045608a8933022a1bbc0da884718a633120dac11501be18ac34e81d910661a0429787370e6a1cc4377923700620f741788cc4822b037c206840f0c561a740ec85272a3620cc340852f036a1cdc39a86ef10a604540ed923726c2192a08ac0df081a103c315869d03b2149ca8d88330d0214bc0da88530dde08d408a8da9112508d639b87350d3a1bbc31582350c9616e49a08f3d2a562cf211ac1f903f64d4c52a8724836b1c9c377864d0e4206cc0fc81fb265a295469681b508621c920dac7370e6a1f9c7de8296822b1a7431581d90d76298c41987370e6a149c34086d7178a14bc068936081bf0b0437781d9081e103434e8b9929f20f1c06f800904be0eb40d740df803600741e381b5022a19341608235081a037a11ac81b0dde21044188877046a52e45cf886685831034160847881bf1d4410d80de858b1bbc43342c1800e3f7a0c5c40d0315081618b8315203d07ae18b8315207d062e9a5870303160814833418b80121c0c0c5800101de4d2c83381050caa029a0c5c18b26961c0c0f5418b83161c0c9a59066831711dc9a5870303150ae6639846318a90ade60391b1151d0aae184831722810aa681b830920750a7e31586ed01ea571214bc7e7252a245a146c92514b212ca001c003161d0256a2c809480f701ec5d342478dd65044a2b861e83d7419ca8981eb048d0a16371937f03564a02101c20317dd0a0e7c48f8708e109f60538d2084f332d4659879b124632da136cbe117b61e1c8b542678cc6325a12bc8811a3a396a129d23b20cd04a60948eaa848f11947554013800e12c4009423f84c613c2111c5e90bd614ac14b421dacc63962010c0211c71058610e822302c108760b0819d8f8608b20b0c2410d0a026c0b08841280a0674008847b19fa08747328e2d039e204c481421d802211ec42094051c5e399c0d581cf042a2c5a0cec16110825014120809b043a018411f9473092653f447688ef116a250c49d819d1cb2378495a84111a7908fe670880f1a4d08760b08841280a09045d08061043a51cc0e7849311de2c5c94484651cb22a945d9421d8136338451d8b8a82c304a4120821102c2396c2328a3f1e21058610e82110c4e1b7c379883f0936220472c81eb035649240b08b1711be22d4081866112aa26a44de88730af2379c3e885cf0be217ac77c421d8136029e8f88d288137087410280a70e02002c0b8809b047e0864262884d048e18ac34e9309289604dc51b89f2848f094c102800b11ea3b4471b937f134623a41238dae84a705c4053823f040a1c0c444830482e3094c102817084a7081400588811da108fe10e8205047d091e0d5822684870dfc6ff423f80163a4210ec703040a107c23c82890001081691d80a708221c0cb37822d04ee00220f5c2430459048e2378e2c814f08fc0f58703014e048c1378247043a294c1024247847e1c0c0538123201508fe38181231c610876091810683d7002c71b8123a4761c0c09184770317000410a822c8247080c0c581a5043a029c0f58123044e0022091c69111c64a2409141eba0662d0a0c5c0a70406087459680610182396c34886df1a7a01f495886dd03d618142fe8e431bc2062c38e8e46843b08b4381821d045a080c053870305f608fc000824388ca04a211fc6df0e06116c27689dd04121974205966e824303bc0904233a4a20f32116c7032a25089e2378e6284471c0c10ec4770437000410ac46f0011080e91d848e814f029c42082031359081600590331d21080e91d80a78e06029c71841bf801638dc091d0ed00c1029e24780a7037e018429480a7091e06fc03088811cb228ec09440a784ae1c0c25885e3129a233c4ee81230fee123c8c681290406396c56d8efb1992029c2fc85f51dc6))) (q (ReplayFast.packedGroup 6 0x3e0a0b7c16f12ad094e13b8100849b167c626423fa4c21f3a118c42907ae0fea116d221061a479a0c3c2ab22ba0c3489c415387ae054c18c8186812b1edc01d401d803a0252032c01d00c9087e00e829c824f0074093411d803a047210dc01d13c9083600e884883cf00744e0411b803a4d02074c01d2971023e00e89cc80f7007498e406f803a492a01dc01d0e8100c600e80308027098c003802700260e7c1d0806f1b96023c03d803b01d23b5c6b080830f323be43c38fff02fa504201dc0090076119c58c8241004e004c1cf806f011e01ec0d38dcb0dc60e840748ed71df63be46b08e9f0f0e1bac41192351016046a074c03b163209040138013073e01bc047807b034e372c1d080e90fb63b8c6b78f110f0e24844918ef081d3380c70c8d330f0e24844918e0480f701ec5fb408f9b96004c1cf806f0fee00ec1d0879900122c64131800728222484ab9817702fa45e48b78fcd208215140748ed480df098c4d5403b84c626ac4908dcb1956004c1cf8b19048231046548c89191e087c64b4013802600ec58c80b91842002413b8c588077004c58c80b9183a372c009821b04c62c6405c8799227e004c10d8b19017209043138263004e00241bd8c4119522decaaa8c8900de208c0418c0f038a50442f8861304cd004e58c80b90482098c003802700124bc4a088921047e1a7c3cc85f12ae611ec009808f09ae00ec1bd87c71a2634543cd854e8077001c11f847b16320904013826312424bc434f80b90f32504430995730026023c26b80090076079c68a95c91ae601bc15b41e78482069c00480e9041a02b6237810080773bbc7708ef901d2020c01d408f84da2fd2009c007047e11ec58c826325e21a7c49094110c2602e4120802700122e540d384d704f235cc03780130f8e02b40478d5d1ade355c9e189991282262c0f385d71a8d087e3ed819a841b439c6149060804f10441068c1d004e08b4381820d0136087cb37422d841a2cd40138c1b2cde48ec10fd34b00c253f43e1821f195e34d468e8d30843f004423d87c31a92002423783b105b610ac4a388db28e632e20e7c7d5062e073a10ec16f1c81086e156947b195108360048277004d023e808808e83d7002461283d50fcd07969868ecc83af0c5482d41cf862a42120dec1eb0719054e8ef830b20e501de5e1847700ed05461eb914e826f39a4a1740efa1c60bfc818407780ee03bc00484eb09da092203bc13702a2054c27684eb01de00248d7801d018e02dc8d884eb257603f457081bd043e01bc03b80b8837b1744519415389d6054a0a8c4ed09d603bc0a8800882a703bc00484ed02a5061e186905e826f0024077827709d613b400481370dde21840a8c3071ead04de26f800701723dca077c007001211dc42b885f01de05443d895e325761f3c303813709be02e40c3415182a210440b0415182a2058600480ef000e137c0c3415182c2054442d885f08ee001c00484eb09be02e4205801103ae305469b4161800e094c0b0840b08ee054491d8007085d05860b0800901de001c258818784ee3dca0b0c47702a2001c755800902a2058491d80ef000e01840c382771ad5061e003950117dd05860038ca282a3137c008815102b3001c83341518316018442d815108ee23340c583c909da002407784df013605840048011030e0ec451d81592a46067c3268b8a830f026c759863711e5056604d82110762584ca9188df0eda34a20a8c00702a23bac0c5806082a3323c00480ef10b611dc003845b1dd63a6c0b0809b147634545f081cf092625c432641398f8a285a07bc007160100b682e91bc805720c413882750996077c204402983ca2acc0158007001209cc00d802904ea13ac26f8011005a3c3c18f80f7231a09cc1388138805b00ac26f801108ee0024077800702a22b2c0c5802c82a30ec4553402d953e220454d402b805a0404272800904e654ac48b95690056086c522402d805a09cc13a8451154d00b6080800904e609d4231815102b200b46718301238a55a4000802b803600a4015402d82b204040048463005a006c21384ef07ae00040de90fa82b30404004846304e600b400d8275237e0f5c86f84ef037a00020a8c00904e6006c014952b01ee00240808463047e000209ccd43024a0db2080c13902a22ecc0808ce10242394c003800904b6506c6b98e2d18aa06ec31a8467218505460808ce102424e1472941018272034472d81211ca63154105820d1766071410e8b2d045a1b9c0808e3d2b5e4984723865b1c85040611681211ca608c40cf920109f631549e085f10d321b9c004820b041a2ecc10e8b2d01c2071400385330d2a01fc0a88e4717fa390c07e8187035e0de418b810102b1054608481512a8908c60908e53045a1a6462a820b041a2ecc10e8b2d04624d94721926117fa38f41e28e46846307140908e5311be238c95592890462530461181031c8e49c471e422d98aa0024105820d1766087459680e11192393210ecc55001204847298b1904c6372c7268635129238f43458e4309fa03a4507420d82422cd472940d18242394c0688e37166a034471b934b1745067639383b4824304e40ce8e2d00121c0c0908c54833b03440ce8e36827338dc068c00b18a9009e141819d004d023e1518ddd00d6376448b85b70311009e01382a10506062c12e821d0c56) (q (ReplayFast.packedGroup 6 0x1c520410d910e04ba023d5b11062011c63a4109836e001c4b3404783b210242078046820f31240058e2882073dfc6ac813d20c9039e747800b18e1038e0ab8f4081bf1edc17740d181a22e2c06d8bf7020e3a6410140d181b62fdc06880df00c226445e980090f8653f40088bc9174e11ec23183b12019037e06d8bf72696041a06dc86d014f029c06d802f0e06419a053c009015a036c01787030002036c017812102e2062c030870308ee029c094828104ae20fc78840db8262045c76888810125033e79e8376812700bc03fc263012601fc08b810d190208bc09d8007093e17c40678ebb0c163b0408f88df1332036c07b8863108e16bc748800924fa310c37180c081b704ec117849f0c163b0408492611d6e17c43758235000e036c060941b175e039c132812f02ca04fc4338061022a01ba06dc80b19021b8c343863b03560402067c13b00fe08bc24f85f10dd6045c0868c810416001c07186e501b6202c06f80c10c4e040c3df8867107a0fe4760860f019e3ada081c0e30be214ec52f95b31d81037e1178c810416202c081813b093e1bac11a800701ce059443387bf01be14ecacb4165908e023c08a80f881bf08bc640820b1016040c375858f26a604ec24f86a101c617c43df81f90c96558c27d80df0b360184a75897e820704ec0838265077e040a06dc13b045e127c640820b000e03dc43188470f7e3a4429d8ec10c1e3adc06d810704ca1524081d41b0181036e0978c8101c63d7411380c0819f52cc080407f822e04346408d0d00fe3fa40038c810dd64e1408380db034e1b8c11280cf11c5036e319820904223a44423886510ce202c3af80d7134622840cc84bd0785033e640812f122a4dfc080407f81821b9c99b8107278218ac6408117025e033c75d86150c163adc760807f01b61aa42bc93191d2237e4471897b2512066a06dc6e7266e4f042f881070c2a3adc3058ec101b6148c03f813b02ca066c4bb898b0db607442ea8dff020621c426381688337148c34b93c10be2152c27d854c82d3077c37386991902001c37d9369049e3a4436a82170512002412a824d0a0105960ef85231902234c46c894113164a8c36d81d10baa4ddc6ff81030fa221c44378973098e4da414d824f1d220ddc104828905b1036e291807f0d2e2ad403095471326072406d88d311b21abc314893713164a8c2ea9377274e21c43eb87d30f0a59644d78164819f039c3739337020e04bc34b8007175e4f042f886990c56320411a819b1d6e183c760857b0dca038c99b80070df604040d281af02d206fc423821911aa1b5c4c080ce835f077c29341a5800e1bec01d808f10ce00243df92e708de08246d3419b9902038c3739337020e01fc08082151335039e0038983103a49f2067c5790da24f22049c02f04c6039c3858117021a024c68684d90181024e31386f7021a3204686825927965a044a48ec11d6e08a475d8523025e4e140cd8107019e024c4048999091a0182086c883025d039e08b870b01ce030409786eb11064c046408bd3277e0402073c1f1001103060868c9c815f2ee40e38e78805f098c009c22b005e004c05780e701821bac07e8007001204e481d80e70202069481481af037508ae01780ad0011039e1308009015a03f409c80072075030600980af01fa002409c802f000e2fdc5738be10182090437580e71716096c6b9945717922f6cab984671b89039e5f080090416039c5f2802517b62e8484540c197c22b9c00486e728364f0412d85f11716039c5f295af17b6030495594af00c2102c1298b948183082c37280091182237c7bb8e5101822e52073c5f70a760a3c08488c106224de2057c02f00262fec93080af17ee2b9c5ed8bf50d26039c34c93c117fa48c42f88be51716082c11c811f00c225dc20593771729039e0178bfb11ea002400980af15ce03845fa80e717ca182ca08825b1716082c113c2850201039e0178009015a004c5fd80af15ce49845ed85fb005e1b8c00480e117ee039c5e48d731716082c08f935a81cf00bc004801317f602bc57380e117ea08441158100815f49840178009015e039c08081c501c20694237822709c6238c6608ee081cf002401780af01c249845fd8101034a11bc11388e3122a039c34c92311cda344a073c009020211bc00388f503764dfc861825b1a4d02be017801300122dac5b480af160a096c6b9941b168623d41088467147e0402057cb69104649845aa86930012071408081a508de4efc68f8d890482234c35386992a9e2ff45b04053834a0402017c01315f632ac0038ca9166a091c930846104da096c9188d732836504463980e718821f1c029802f069202e42b2947b015e3f8480484231ffd09b69308c89166a11845bd86970dd6208c57d8c0f038a0f1464b8bfd0c16160c33485e91ece040c7548c72848f2cd45bd8013048e303c0e28009027203f41368c8f166a2dec3758ca9000e09c40d7c69909de06ba138c4d50f4a4eec080426d991e1bac26a80072836515c3d28c892ae640f2123c01301fa002409c8c8f0dd61354003825b1ae6506ca2b824718e61e94644957320b213f46208bb117d5099e1708d9b144e1bb491b426380120404651846f000225bc26f896f00120404651846f0022000423b81610822102c21740e78c16185464b80e7191109761de82f505fa) (ReplayFast.packedGroup 6 0x1fe381807e836b1a6400386fb108207c412a83a91bd506ae0d583e307ae46820d5d0d907b2434a051c101000e028a0cfc85f25cd065e05b8a511265065610683a88327095c84f8303215106460c88193061e0c0c891419385f244e20c8c895206d06360d588f4831307e49b94047883a011c20a41819eca0f647a541718c5658b20b0c1011902154c47a4159a8121ccc315881e82a3065421993e910f1038e33880e2822b132c08a412ba6d208ca08ac1df02e104161688414805b00b41ec8f0e81f72de418c908506024152069c479108e04ac082811508f2001c07d85db01a60ea2095c11508f2001c42e9395025603ec2ed81b50ea6131472580d30b8e59e497b412b88f24e5408a86ff108e04040038f8104064bdc3a9826b022e054454841158dfe11e44238101022a4e5476d8f8104064bdc118412987ae10a208ac479108e3b6c082c64901f9034e1ab835301734c240534077819a030c76d405f8ebe0832010c6ff009e210405c807700120e7402f8021068e0d2c984405f801200a402788590ebe017c0698e5f082d00866128021116e0b82073c75f041a01ec5724077908201da05cc841009e574c20b81fd03f24bc400480d30c8a02e2069c8410052219c3af800103ce041a05cc8590de2393c4994077aba61052027c04f08ea217442d8101000e045406980e70012137c27684eb02c202e4208840b0c8e01dc082812900c20ec41f0842904fa04ac95d85c881cf047c069c1150016013c42a8101000e116c014880b033e53f4ae9815901ce3b3c73583b1101e0f9447a892d043624dca9c80d282b3002c04d80f8822b001c0ac94fd00d30434640404f8326289c08a81f90322216c42e8bc1000e06046cd804f0516393c1708f3f031201a4718418990b621745e08855000e10d40c4818d031d06265358ef30312352c0c7418190b621745e08009000e00a47ef8e31082a1bfc0cb81e7085a1d6c3b18671150606ec1ce81811db60d6c16b41bb800e58bc5e882448367079c718419390b621745e08029103a079c08f411590b621745e081148323216c42e8bc110aa00a40fd8e81037606440ca881d1036064c20b82e9129600ea0c9c193036612ec22c4283a3620284071c43508761104071428181fa0f7c0b98712845b28cc40f87cf127d07661398cc4820708b4184810281b7498c43c80d78f5601ea041c28101ae076457b93850105035e0ec869901b62d3c06b8d8101a1035e06b93ed1665035e0f083e7082d020e5b1830501a206c440580d713324aac9db8b3329864e549f68b1f167e125c581407d83ba0a0a001c00301062d6403e8bde851f219c144c8471ead0a16461831705fa3f8a041c00301060342141caf701ca31e20abc27305d2055a140c0db169d09d6219847884db001c13686e904ea16dca994279a44e2ac490d427584da1ba40eb92d90e2619ac33686a102e609941d484cd10fa21e4617968484db1fec07e81732821075e08781d70dd21dcc38985b70dd21c44335941b017254444a4800713d253f45d883a31bd5099e5fd80fc84af406480d82f7202d05ee096825d02f616fa075c267062a03aa060c00b0181043e003810e8183343406884d70181058e3db87ab198904860b1901c805f21b4017400d84ae04046cd847902423ccc21d83e3001a3d8c42d8f5a84af095c13a8f4d077a0c241368f4484eb0bf47a6426d81fa16dc3158ecb0b1e1b3c36686cb0d7a4774063834b06360d144ab8f131eaa3d4c7b0859d1e75099e13a80ea83af099c13681d709de13b46f5427586123c92138d04307b240e2136c26d03af1ec474380a683ab075c0ea426d80ee0024133828c83af0bf40eb426784c2099c004807709ce46e4692426789ca098600880a684b70df45a642579eb60c5c7a64253a25a0bf48ac40238ce619bc318802280e719a43368072849f429c18b87e8849b22b418b82fd23ad0246048824c8473141417e8238849b405c17e901a848f1ebc9878dda846b001c375823484831eec59187bb2cae4b841754239862a415a102c205106908d60508866808f12fc0234027804e5192086c4d5021900ae015925e812b09cc04a422b804e1a9208ec39d02390666930944c804701cc01840218cce0ef41808f98801f49a401087e0800b003c002819900463ec2081c31723e9003e081800e844f08ac186822684573fbc1849000844f0c5c7f3421984320c2c154421985520c5489c421780b60ecc3aa42119906026c76740239efe008a104c8791c6106d610c8478812b1dc404a4097898a025a083c1b5020e119c22f8c4a836f06dc79b420384ce03f20eccb4b01362bda0e8d66b1c61071e2218f56837f218432481b78dde393a084c45b021203440608c81173634320d7c53f00821d242c98452834f01ecb2841a5882a105c0fd82d6833744941ec91348333051c0a08fa882070514081400f9ab2053c00740a384d6028a0b7c16f21ca0f64878416f87ae39220b4c16f02d1028e051920721a101ae0358bf2821b0434131418b8b664b6a0b8c831081105be1f183d7240905a687a83d9220905960b2920b07ae442a0b2c3d907c643da0abc07b1aa904fe00382632a423aea098c00702120792090cf3307ae3d2208bc4eb022d047e0038e30822f00240038479108e00340c680c7086a05bc08b948d10fe38c208bc479022b)))) (q (q (ReplayFast.packedGroup 6 0x960038053109a1a8484386eb01ee0734a99875f00de2a1400380f70dd654cc3af8171000e07342f886eb2a66002c37f806b067a00945fe81b500fa091c47a86d71d6e02bc75d406f800e130caf881e680d7001c00583a9021604d419e82570326038412d89d680a7001c42686ff00a601ac11782650dd603dc24f95fd25e206e4afd95330ebe1994120923f075216dc0c8406b800e014c005884d272a03dc7be880b04ca2e14674941b03924ee406a4053800e002c13780971a1a034413181c504160c1407086df0d22014c112941f141a238c0a28d7c80d3001c135821880af001c06380c51ee209742df4055800e3dc42e8402f84d6013a001c26701fa075c3819261005e000a027c0071a49011e04d8c3a805b001c1358186804f001c0de4021800e000200ec863000f029c004801d0042009c01683fb1b22015c0808007021100b66c8804710621054013805700420074080800708b60b0c069839d11962ce4086802d19020ebc0c686e3025e1a24a9b4047804e36444208021000e27a443b804726f60d541d48b3904ea00b600e80550396007408083d7009e0c64180802c80ab00740b981171b75011e003810d1b22009c02b8021003a040408283fa805b007408083d72045009e023885f10b63644010801d0052040423c9395082e01a4415882f00de392c02a93090866028c0138d9d02fe00b202acd9108f200a4034882b105e01bc9ca8417082a015c003810d190223d4080818d008e216c01086ff003a48fc7d787611506189430e80270fde36740bf8055087a00b2034cd9108f24e5420b841500ae001c0868c8111ea04040c6804710b6210401086ff003a27a443b944b085a10cc21b80a3013e01542db818b005a05fca2d405590b604045cf85dd025e508c4098f38808f364423c8d91008e20c40038029021a20bc415806f10be216c02b8021003a0404725805526123ebc03483cb15c232040c6812f01de204c47a4069a612001c0868d911062105c20a867b004200740808c7502ca028c369813f004e17a40b3812080ab217c0148047105e20ac0378e4b000e04346c88831082e105433d86710cfe19ac42d80210dfe040443a8a99098610dc0b280a3033e04fc013807b0bda1d640b3806b1449011e42d80571b22210401080290202001c4f48877021a01543f580b9272a512c21980470146105c803818d11ea03a403787590ec238d409788130452441a02acd91108221dc4f4885b00420404003810d00d2015420a80b9289610b421980a31b66059404f88e10ef64b2c0f240b99b2211e202acd91081e0152034cd91082e4e5423c40579b222104010802902021bbc02b864d10c23f5432884172a7a19ac34d959113d20fd480380e9247e04c42d7816480af3644010801d10b6015c335867f1062105420b80691cae02e40bf80d2817300846c8885b00ae19ac33f8831082e01a4071801d10822074014807b0172105416782d1000e03ec08680de81c7007412880d281bf17c40fe81e481731f941ff40699b22015c37780210cd6192c42d862b10821bfc00e81011db60fec23c8a5b087a04a202bcd910052207440d884110ee284407489e910b61bbc31580210dfe007423c9395086e105c0ac8d7f0ef6296c0f982448043364442086ff005211e402b8d9b036e00840df84390f9a036a010c85b00ae11e49ca841703f20074124800700422ce4420847910b61bfc1019395082e07e400e8415058636fa02bc479272a105c0fc801d00ae216c1224057908211e40a89395082e07e400e810104e20bfc0cd40558202001c13b8724809f438417f902e808f001c034403b80ce1e5a00ec009003a011c01d84eb017100ee00e804f008e10d41a592630075013e023885d0076110c21a86ff01c621e201dc03b023d011e23c803b89d60076053801d009e037c0148047086a4e54a2492630b9620bc41587b700761d6c0d2401d809e216c00e810100aa015a084c10d020b0634640405782a604da02ac0df00ad013e06f804e803b037c00e804f817211e200ec105003a28cc02794ec803b0074023c0df08f1007606381c701be001c21a801d0ce2082200ec105086a037c51994ed000e29ac42e8441018e071c52d86d700aa169408c801d1016001c7188fdf289219ac33f8109040e08ac4ab401d886a037c220843b018e00a4003826b04d203d40b6801d1c624c240238c67076e0b5a08cc0df000e074202ac00701fa163402a8e30820b18ac06f8007103a217453582830052001c0d9847881bf137c13040b9800e3f7c0828009086a001c20a84170172037c0d285cb031d037e0038e31087610d4984966b03ea028c04f82d6817310d406f8161069602e206fc44308760404003845b0c9a05a432480df014659ac3a88cf503ba3b14a6e821081bf10d41ce80a72612512401380df0cf620bc0bf8119252105a621a885f014e4c2437f94490ce218020b0c443087607e40b087b110be07b400b81692cca3d020b4c181020105863dd8443088210d4003838f0ba2289c06f818e820b04143c184350052001c0b4811f2892079c41087592ca604340b0812e82d3105416580a70f76110c220843b086a040400386ff2612174406f8a2702d205bc0d58325167107f6335949a83f716c4028857c83e34c64132407f802601fa0ddc0070dd60a3a009c1d70025) (q (ReplayFast.packedGroup 6 0x42dc01e91eb006240040a182bb0072003c66280c7007603440fd921b0eae01348d58fdd05c2001c01d910103522d8c9008000809b001c01e91eb216e00c4800800f007633140fd921b0116489c0a182bb05962c2a025c0070d1a12249138531243500c6003800f007a331406391eb216e1f4401d80312442051c2e98b612c4e4ce2018c0310592001c01882ad001e012401e91eb216e00ec8d5805d0a36241447c8297000e47ac244921b0a6216c42ae967d244e07a49174031800e003c024803d198a031c8f590b7007600c48d5805d055e146c48288f900961224400921a8097001c01e803b052d00c6003800f009200f466280c703b200ec7cc8f9d00ce54249f780310ace155c0e9957d15c6029a01fc0ab235500f6003803d003a400201ec007001e42dc01d806b075a03f4156858f007a0b444cb9227243622bc4b592f91e0201c201ec007216e1f4401d92212c4e05142e98b4900162be2009c5d30b15003e00390b720fe24cc612800f002600f4800806b000e04f401d803f2c7a46ac1a089d6807f001c02c813d016a00ec18d834523560ac4780890b115222fc554811103c208bc132915c807b001c499801305a655b2009c007184a24cc01d922700260ab4159803f2355004e00380132436489c83f8c25126600ec01e90010a8a597c45292f900d63c048d58345075100fe1a2806b075500f60038933003b00ec00ac06b228d004e0039227126600ec00990010aba0b3c6e7915c8027001c499803b057e005445292f91e0246ac161801307590056003803b20fe04f451082bf00b21d2c4998aa9002a44048ae84ef003a00f48d5401d807e02d47808fdd120a06844e44015800e0afc83f813d00b200fc04385330d6e0072007c00704e642dc83f87d1244205042e980152002012c91381af2436013401d82cf001e2d82025c007002a400401d90b720fe48840a08a210ba609cc01f80b50fa20b4c2c091ab00ba0d0408988bd11764b1c44788b100de486c2e2859316b628ac076800f0346012c880406f81462a3200ac007216e48842e9907f028202d43e8806f244e005400390b720fe48840a0803b243617144f0859324d22d6a00ac00724423e647ce875d00e60ab415891ab068a1ddc8ce8f8b03c6101400a80a3252602ca039c007216e034c95091aa80df1d2c3b382bf0a8e11fa01dc00700e6400406f806b00de0e9401d8071858646aa01dc0070076489c0399001027601bc04f817f2442020c83f85470e9600fc0c2403b800e01bc7cc8f9d015e038c393803b23560b1c15282a700e202243cc869f000100ee003806f017242dc041907f007e02bc07187430eba486c01d9001056202542a08593189e597a01dc00701d200ec91640e9800e02e403780af01c60b4c0ce800124e21e6201dc007015e038c3ae921b010641fc037817d2442164c01d91ab043a02e485b83411c0902be003806f015e037e00380b9216e020c612806f068a46ac1a5922d20fe02d409d82b101bd038e0038083184a01bc95091ab01c60ab4074922d0ee207ac948950f0f2103a600380b9216e020c83f80b500de04ec06f40e3800e01bc0578007017242dc03792a12356020c83f80b502760ac4985922d01bf0254069c05d068235c2039c00700e601ba057c073200102564fb92208107001c4f1806f800e01bc05c90b723d60254916832f00fb01ac4af406f80fa01bc165800700fa020c91082ad1266331404a922d017242dc8d5837509061e7405b84c3014d01be003807d00de400401c82ad1266025491691eb017242dc913874b09e6151c359922080df001c037407d800e24cc04a922d23d602e485b807d244e0af404192210ba63584ac185ed0bd6589c6ab86690d7e35742a385ff2002098c0b6870e8107001c057407d800e24cc04a807d010640043598007245a02e485b92210ba63584ac1962701a6355a03ec007126647ac15d807c81ab002c64b4095800e02548d58cc5076e24ca04ac00722ba001c04a893281a7001c3c54095800e47ac0b69001056a034c05c90b7064e33140b1819717020d8490980d50eb602543ff842d014d0356003816d200202e485b805d245e03548fe83e907b20a449be8a1281ab001c9178101000e0f8c0c4910081a7001c8ae8007244e034c800816d1265034e00391eb22ba24cc00380b9216e0c9c0ba92210a8e0b9a060c2b500b60ca41ca40b9800e02e404f815d126502e600389fa815f1acc49940a3800e4f04000409f800e457204bc2c92355020e00389b880fb26e4800407382f24572037c9b9126501ae003801380260002012c0070c561bfca99833d0369003600383790dd654cc01281cd150a0b8c446884101ee1d7c00689ef00d60994207800b01f101ae0058083024e090a012c00b0d321a843d28025108203dc405800b1d222cbc0684025800e19ac37f884d001a00943de887700d61c1c0ae816d01ee54cc3af923f0cd2199407a92970b7e1cf46d9811b0efa01ca035c84d0cd621dc0068053800e252437580f7262a54ca012c00706f2003442686ff05c61bac07b953326023df43af81e701b60094075833c804b11ec0da80c0801b0094029884d0dfe01ac07e86f100de09ac00688b7146a255ca46842d075200bc8ee802c80df001c7c085db15924fa416e406b800e3df4003802504d60c1407080ad2075) (ReplayFast.packedGroup 6 0x5c600083f282df1afc36880a282db00940534155a4c2010a097c10d014e017e0d8805f021d049e000812e804b04349c28155000206c4087875f0dd600a40938025001100be000802f18f505a60008e908087010c0008eb6808b130c08781b10ebe01120b2c00112e5058e03780490a8202b205bc117016e022a0adc00103ca002c6448c970bf2098a086c10d02b5058622f8eb082bf0004768415b820200840008215190100061308001014d036e00880fc8003075c2578000808b213406d4007800e0112048c0070121056600381d482a7001c3f140eb800e03aa0a8c0070459051e00382848287001c1024141800e0882046c007011904fe0038226826f001c1264135800e091a098c00718a5040e0038102825b001c0e7412b800e0b8a094c0070259048e0038502817f001c05f4121800e354208fc00718d904660038924822f001c4994115800e093a088c0071e4d042e0038f2a8213001c6584105800e286a07cc0071bd503be003904681d3001c79440e3800e41f206fc0072105034e00388648187001c83b40c1800e41e205cc007216102ce0038ffa815f001c8e440ad800e4792055c0072349028e0038866813f001c8f6409b800e400a04bc0072101025600391ac8117001c6624089800e3e0a042c00723c5020e0038f9080fb001c78d407b800e3c7203bc0071ff101d60038ffe80e7001c8024071800e463a037c00723cd01ae00391a680cf001c83d4063800e3eaa02bc0071ff9014e003909c809f001c7e9404d800e3f12025c00720c101260038fe6808f001c85a403f800e406a01ec007230500e6003904e806b001c7d94001800e000401a8c730246002201ac00700020024231846718a900c642080a6805f002c04d8ebe8023029c017801109ca00bc0048773009d00be0038009006237ac66285b7006a00bc01c81ad082d00be003803d006233146f585b70012127c0174035807a00c401a80071bd60024662884100ae1bfc9ca817a806b001c0188cc50f9a37ac2db8841001200d49ca94c3036200ec9e08d87020e057440f8669007d00d60049395000e00d201ec007001200c412e8cc50dfe21046f585bf0f2a041c3e580290f9a01ec2db86f1007a1c4c010403d847a27a2018c009006200e60038001021a02b46404031806200a408781b10f96039c1d48c11082d00c600380090062530c01c803d02e630943e6804704d24e540d880bb1b0e041c40f86690091011e0038031007a05cc61287cb001205fc65894c3074a0b4411c816705860b3c42082590f2a132ca2981df022a49440838595066e04ac024808d0fea2514334854727e6011a01ec031007a00ee420803a807b001c00494c3074a0b0c16782d1007200c442086ff00521bc401e80f301ea05dc0af802304a62a542df85bd2c3615c402581e5043e00d2025c0070ae2002c0808a3108d20fd40228337187500f601e8008809321040b3803f800e20c40f7887909a2000494b8732807b001c146403b80a606e201cd4c3081e0e9201ac107000100c642095d3075100b63a582b326b900763cf801c8057001c042401d865202f2001c03b00d61c2c00380030001003e0038d4b1989000e003800322ba1c240039533014d000e0038021001e47ac910814d20fe051c85b814f200245740038b2b0186000c916803b014e007454087ef1b3100760038003245a157c024803b047638040cc400f80d6003a00ac0071849003e003800f000648b401d8c2506960ea2007c03b137600ec07e8007002a400400791ab000648b401d858f075230bc18d90b704f205142d89220801f01ac0038003245a00ec1074003800e003c001801d055a00ac8008063005a24cc612806b069200c2016c007055a3e647ce84c1244e0acc01f402b800e0afc15d82b1005500760038003003a33144998539000e012c8d5809f001e007403b8933198a47ac001803b1f323e7401c8755007a241484482e111f2486c880918b0eae48bc14383d723fa00d4016823b14123e04779844f258900b60038933007639d4035802d0c162822025c007003a47ac007803b198a027c1cb9213065a0d6c03e403d800e007449991eb00061d549be804a803b007401d806b075100c601d83aa803b001c18d801d2002003c1a791ab1fa2000c1a48c2500d624344ad91cf0f4e0d4c909827f244e0b4439140158076451a001c0070076000c8008015000e003c0019001126600c404b8007001e000c80091eb126600f4913804900760ca4026944d0a660a5c0fb404d800e121a018c007006100f600382d50063121c0ad402ba3d6489c4fa91aa8007001c01591eb2442003c018803d0692000c83f814b000e27d48d5803b22ba2f2c909806b067e275a001c007005647ac01880070076000a01ec00700763094001c2d1075a000c0004031800e00ac8f59221001e00ec913874b00d60eb401891cf0b0a01c2018c06b00762402015c00700ea488400787d100760de40a782bb198a00ac9138b0b15760b5c1ad81330f76525a015c007001e0de4662803b006246ac1f58dd113ce00ac0534031800e0de449982bb2442053c01c82170a66150490d875d00a2028c28e400f800e003c01e80312002013400391eb244242dc2e981430fa200ec5b0962701f9013600390b7007a47ac0189001028600e403381e1018201348d54067800e))) (q (ReplayFast.packedGroup 6 0x62418d818d0016038c00e802112d5007600180010016003c54980c1016204ec0c681890636038c00e80df0ebe22bc01b858f0c6601e44298022803b0ab43ab801d050e23dc010d2f913960b0c077401d855a0b0c0778e2b120a24344b689b5006e204c01640038016003c5498001000600540208021000e04b4036854112ea22ac015804f00a2050c02c801d009a021a027c34913ea062c0c480ef055a04ec02d808680570c640014021801600040108027002a02c40c4813d0692050a010c02b0041007600a800306360d141a580ef003a0ac41d98fd0805703a4015810b002a0004027861b00aa1bac05080991e8101561ce8798809f00540018001031a062415680648057003c0018041002a002c00081210a8a010c01582bf0042186c032818880570484005800f000601042a28043002a0004040802a809b0ab40c5402b83120d1401540418632030201ac13d016100ae0c48349063602c4015813d0c86014a017c0b1031204f41a480b8805702c40c4813d0692011a009c541166e004a005c08d000200ac005800d85a20632005c00100aa03c401a802b0f6201cc1a2804f00ba01f403d80790c02026c3b7834700ee0c6c149858f0eb2018c05a800f0166010409d9629009a1b0402b81831e7a174c0ab8113117a22ec44888b1053203b4005800d0942018412c802e809b0134000402b8002003c003807100aa0004007800700560e740bf803280e701ec03e8079067900ce01089492ade028407b402b855a01d402a800101e200d43d8827303120c6c1a283470696013c03b809b0ed200ac48689b512b621c4019816d0e3e01cc2e680e7199501c60c6804d82fe0132037c02503190156037800280570c6c1a48e2b0069003e007800300560154037c31900c50156015800f002a0154010802b000200940c682ad001e000c11a806586360d141a3834b069203bc061809711fe00fa02ac02b00020094058800f027a01540a1834903110156007802b002901460a2814b007d00ae01280290b62014400792950162051c09b8145293e0452014c02501f9009e0bf8026803b0c6404b400f804a0004053884100aa029c436800103120c6c0c682ad016200ac0078761005200440468091247e1f3c09c801d00b205643ce87af209602f406b834d01dd01560c780d910f500ae3b0800104e600ac0c48347032a029a015c02b0ec20004968850b0b4e16bc03c80f10c56015419e86fb0dfe019202ac001068a0e7402a4065867a088c0ad808280571d84000802b0a3a145c00b80110f620bbc1a582f102ae029a02ac1650f32054a01ec03d05fe03ba015c761010a16bcab48e8b011e01e4011c15101a500760a2813d00cd003e2de81db1d16233403c806f00c9000600e800f000201442de87611d962e4407f93f5018a0324745808f00a900060108089000e1bec000800f003a01e403887371d161dc43bb80f501e616ac008802b23ba23441448165004605741af92b9023a181a011c023046d01c603880898e06000400e81750076024a038c007001e073434f958a8003008400e807101fa00040b18154800302c41c581770002029a038c00f150a0072007c01d001e009404580c701fa16d404582890145003e01280b1000600740a08089020603f4a4f808b027e0144007814f015a027c304806d026639dc4b5802b00e20c6c12540898086040c01280890162053c09f40898162050400e944102c50216a018020803b009400e40818c36008203cc6eb004101bea00802080971864010401d816202fc00e80210e0603e43d880cd1a96535c1788c850125012638181b10125007605880bf1db6352c00180e10092022402580210df6185482986e9008604cc040807900de00741af8240803b02140a48097018621c400e4085813e1cec04240e1816202fc0708edb019a06ec01040e1816202fc07c87b119e200ac0b28b8d0f9d0226044814901d101260248063071603840bb40d180421c0c136809280df013c038814901dd012e068810100de052c0254101829e052403340d18092015c0a68062819700d41588052800f15c40038042817703e408880eb067902c60128192813b0d8c1ab80f880c305e40058c08804b043405380290dd6049c012930101ae11ec05d80a70052035c04e84c9032212fc375940100864c040688025019606c4405806102f6002c63982130162070c47680d5250a184c5df93c105d9035e08781b10ebe27a406b9308817703440658177176e040204ec6eb26020612030c0a7021a0094065810502d2018404e81271822034405d82ed133a04020b4c105014e043401280cb182203440b982ed0362530c004880b032205a4005837d18e60ae40e0416982ee2bc40b4417381760432065c0cb02e50416086810501760bb2082c0a7109a04340148633008a043c0d881050f9605f440f8733034d05f62c18619109a1ba43898d870cca19a43358607043e4a5c43c844901ea059c07c40d581aa05f20bdcc8f00160602006cc99001605ea000c001001901a60008068832f00040f8419580020652083c001020d036600080d88327000438541918002257a0c7c001185d0276000809c831b00041d6418b80020e920c4c0010751061e0008264830b000420b418180023aea0bec0011d8105ee0008ec282f300046834177800232020b9c0011a19) (q (ReplayFast.packedGroup 5 0x14051808b018e0a22002c001004a001c002813101b500160868001004a001c07e85b70b56097c3898171100619940cb40018006045c07c87b1000a1f3c3af811f00021d64538800701a620e4423800c800b000c08b80f9022203ac003800500623cf2002c003022e00142d18007017603ac09580252632002c0344005821a1c0c0018007022e02ec07c80b1000a1f3406681291a96055c049400d82c2057a001c00d001e000c00980110ff604da009c003001e0052001c00f0022000a005c045014d000e007800d000e04341408109000601fc0c4817f0075000eab4800b00060632005c39d00dd000e007800b001a001c1ce80fd0212188430f9457014e035c02284cd0006061a007c00f068e09cc0974003814a000a005c00b001f00940c4400b821a004c00780190036005c37e80070016029c0b688410fde01145518a6e801f004c006801d001e009407e802101f6189408780a68043004c00e800f004a03f400681090c4a55a405387ef00be06c49c480d9100a039a007c01d0026003401081250c22543c00780ff01f5008600e8013001a03f4084860f02190076009800b06920d1c1a2834b04e61bf400385ef0cde14b400e803100421b5a00ec013003a1fec139834906960d1c01380132a0e1c0c06b80928043046c06740138026182c0864013821a1c0c010400d8be200340218025016218142fd801303120354010c0930fde073444f81b8803b0d2c1a485ea8027003402180b10c0a098a007c525000e49a42f4923f0da21d7c069400d821a17c4a01400b826a05ba003c6eb0219000e083800180060344000400380420074006800b001e000400180b1031a0624017813d01ca0b44161831b00a62ac402340038026000c0108001000e05fc0b2839d0065001e009800f0002001c16881648027000c01087b1003a0034005800f1526000415682b104f606340c5831b068a0d2c0a980cb0156025414980b50b1e012c009806a80430034005801d006a024200ec00d0006002c007800101e2007418d834f004205ac058818d01ca0bfc01e80af15620b44091402180060004078800d001604240a580b0803b000c00080f1001a06240b38118801b003c000801d007e00344fa834f000e05ac0c4400d8006000400e803f01e200e400780c10eae002c077800d000e038c0b58545031e144404b400d801603bc158805b0006000400e803f01e200e400780c11526008404b876f066a0a5448588a9001a04ec0b580870a82019a010c759247e02740c7877113a236ca00ec00f0182002c00080b10276063400e80430a8a0b44071401d800202c409d818d0a660b4400080b10276) (ReplayFast.packedGroup 2 0x240008003000e028c4228847016d000608680250002002c00287b105e2005c00f800d015208fc3af8048801b001c0128001001600143d882f1001a07fc388400d8d3e1a841004005800a000c07c400b800e001400180bb0256002c08640058002009406e8011005100060008003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40985 : (runProg 6 (evenMask 217) (s40985,get4 s40985 0) p40985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6241 := (m.poolC false [15, 20] [40] 0 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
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
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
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
  intro h16 h18 h56 h64 h78 h82 h86 h90 h92 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u17 := (R u49 (R u18 (R u1 Z840 1) 18) 49)
  have good : Claims4 f s40985 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u113 Z2928 113),Z6852,(R u1 Z3 1)⟩,⟨Z609,Z3860,Z7707,Z609⟩,⟨(R u92 Z1393 92),(R Z5061 u78 78),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2062,Z5550,Z2062,Z2062⟩⟩,⟨⟨Z160,(R u64 Z3270 64),Z7006,Z160⟩,⟨(R u18 (R Z904 u17 17) 18),(R Z4422 u90 90),(R u18 (R Z904 u17 17) 18),(R u18 (R Z904 u17 17) 18)⟩,⟨Z1575,(R (R (R Z5153 u56 56) u78 78) u120 120),Z1575,Z1575⟩,⟨(R u107 Z2241 107),Z5697,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3496,Z7261,(R (R Z299 u78 78) u86 86)⟩,⟨(R u18 Z1102 18),(R Z4769 u86 86),(R u18 Z1102 18),(R u18 Z1102 18)⟩,⟨Z1748,Z5267,Z1748,Z1748⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5854 u124 124),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z400,Z3672,Z7490,Z400⟩,⟨Z1206,Z4925,Z1206,Z1206⟩,⟨(R u45 Z1905 45),(R (R Z5432 u86 86) u90 90),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2617 113),Z6442,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2999,(R Z6901 u16 16),(R u65 Z25 65)⟩,⟨Z688,(R (R Z4035 u56 56) u120 120),Z7783,Z688⟩,⟨Z1467,(R Z5087 u78 78),Z1467,Z1467⟩,⟨(R Z2099 u120 120),(R Z5590 u90 90),(R Z2099 u120 120),(R Z2099 u120 120)⟩⟩,⟨⟨Z185,Z3339,Z7096,Z185⟩,⟨Z980,Z4514,Z980,Z980⟩,⟨Z1591,(R Z5182 u78 78),Z1591,Z1591⟩,⟨(R u107 Z2275 107),(R Z5735 u124 124),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z334,Z3553,(R Z7318 u16 16),Z334⟩,⟨Z1151,Z4818,Z1151,Z1151⟩,⟨Z1784,(R (R Z5303 u56 56) u120 120),Z1784,Z1784⟩,⟨(R u49 Z2496 49),Z6008,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z462,Z3713,Z7520,Z462⟩,⟨Z1244,(R Z4966 u90 90),Z1244,Z1244⟩,⟨Z1970,(R Z5453 u86 86),Z1970,Z1970⟩,⟨(R u49 Z2688 49),Z6592,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u126 (R u109 Z3134 109) 126),(R Z6929 u16 16),(R u1 Z42 1)⟩,⟨Z761,(R Z4170 u78 78),Z761,Z761⟩,⟨Z1500,(R (R (R Z5111 u56 56) u78 78) u120 120),Z1500,Z1500⟩,⟨Z2197,(R Z5624 u90 90),Z2197,Z2197⟩⟩,⟨⟨Z218,Z3392,(R Z7177 u16 16),Z218⟩,⟨Z1008,Z4648,Z1008,Z1008⟩,⟨Z1612,(R Z5210 u86 86),Z1612,Z1612⟩,⟨(R u109 Z2316 109),(R (R Z5770 u56 56) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z357,Z3589,(R Z7339 u16 16),Z357⟩,⟨Z1167,Z4851,Z1167,Z1167⟩,⟨Z1850,(R Z5351 u90 90),Z1850,Z1850⟩,⟨(R u113 Z2521 113),(R Z6242 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z512,Z3761,Z7580,Z512⟩,⟨Z1292,Z5003,Z1292,Z1292⟩,⟨Z1990,(R Z5493 u86 86),Z1990,Z1990⟩,⟨(R (R Z2755 u56 56) u62 62),(R Z6767 u16 16),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨Z113,(R (R u126 Z3205 126) u128 128),Z6973,Z113⟩,⟨Z822,(R Z4350 u86 86),Z822,Z822⟩,⟨Z1522,(R Z5132 u78 78),Z1522,Z1522⟩,⟨(R u43 Z2224 43),Z5657,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z261,Z3452,Z7223,Z261⟩,⟨(R Z1064 u17 17),(R Z4738 u90 90),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1653,(R (R (R Z5243 u56 56) u90 90) u120 120),Z1653,Z1653⟩,⟨(R u45 Z2334 45),(R (R (R Z5811 u56 56) u120 120) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z383,Z3616,(R Z7368 u16 16),Z383⟩,⟨Z1189,(R (R Z4885 u56 56) u120 120),Z1189,Z1189⟩,⟨Z1878,(R (R Z5399 u56 56) u120 120),Z1878,Z1878⟩,⟨(R u113 Z2554 113),(R Z6282 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z565,Z3813,Z7641,Z565⟩,⟨Z1326,(R (R Z5032 u56 56) u120 120),Z1326,Z1326⟩,⟨Z2032,(R (R (R Z5517 u56 56) u90 90) u120 120),Z2032,Z2032⟩,⟨(R Z2811 u56 56),Z6813,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2942,Z6858,(R u1 Z8 1)⟩,⟨Z618,Z3864,Z7718,Z618⟩,⟨Z1412,(R Z5066 u78 78),Z1412,Z1412⟩,⟨Z2076,(R (R Z5568 u56 56) u120 120),Z2076,Z2076⟩⟩,⟨⟨Z165,Z3317,(R Z7037 u16 16),Z165⟩,⟨(R u18 (R Z908 u17 17) 18),(R (R (R Z4454 u56 56) u90 90) u120 120),(R u18 (R Z908 u17 17) 18),(R u18 (R Z908 u17 17) 18)⟩,⟨Z1579,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1579,Z1579⟩,⟨(R u43 Z2245 43),(R (R (R Z5702 u56 56) u120 120) u124 124),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z309,Z3503,Z7278,Z309⟩,⟨(R u18 Z1106 18),Z4793,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨Z1756,Z5271,Z1756,Z1756⟩,⟨Z2476,(R Z5861 u124 124),Z2476,Z2476⟩⟩,⟨⟨Z404,Z3679,Z7497,Z404⟩,⟨Z1213,Z4932,Z1213,Z1213⟩,⟨(R u109 Z1930 109),(R (R Z5438 u86 86) u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2650 u56 56),Z6464,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u43 Z3018 43),Z6908,(R u65 Z29 65)⟩,⟨(R Z695 u16 16),Z4066,Z7788,(R Z695 u16 16)⟩,⟨Z1480,(R (R Z5093 u78 78) u86 86),Z1480,Z1480⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5598 u90 90),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩⟩,⟨⟨Z189,Z3357,Z7109,Z189⟩,⟨Z986,(R (R Z4540 u56 56) u120 120),Z986,Z986⟩,⟨Z1599,(R (R (R (R Z5187 u56 56) u78 78) u120 120) u124 124),Z1599,Z1599⟩,⟨(R u45 Z2299 45),Z5742,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z341,Z3560,(R Z7324 u16 16),Z341⟩,⟨Z1155,(R Z4826 u90 90),Z1155,Z1155⟩,⟨(R u107 Z1819 107),(R (R Z5309 u56 56) u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2507 113),Z6066,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z475,Z3719,Z7534,Z475⟩,⟨(R (R Z1251 u86 86) u120 120),(R Z4976 u124 124),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨Z1976,(R (R (R Z5460 u56 56) u86 86) u120 120),Z1976,Z1976⟩,⟨(R u49 Z2700 49),Z6719,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u109 Z3143 109),Z6955,(R u65 Z62 65)⟩,⟨Z773,(R Z4188 u78 78),Z773,Z773⟩,⟨Z1506,(R (R Z5116 u78 78) u90 90),Z1506,Z1506⟩,⟨Z2202,(R (R Z5635 u90 90) u124 124),Z2202,Z2202⟩⟩,⟨⟨(R u65 Z227 65),Z3399,(R Z7182 u16 16),(R u65 Z227 65)⟩,⟨(R u92 Z1023 92),Z4692,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1616,(R (R (R Z5218 u56 56) u86 86) u120 120),Z1616,Z1616⟩,⟨(R u109 Z2321 109),(R Z5776 u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z365,Z3596,(R Z7345 u16 16),Z365⟩,⟨Z1177,Z4861,Z1177,Z1177⟩,⟨Z1858,(R (R Z5369 u56 56) u120 120),Z1858,Z1858⟩,⟨(R u49 Z2525 49),(R Z6250 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3765,Z7598,(R u43 Z522 43)⟩,⟨(R Z1302 u90 90),(R (R Z5008 u56 56) u120 120),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z1994,(R (R (R Z5499 u56 56) u86 86) u120 120),Z1994,Z1994⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z6774 u16 16),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u126 Z3209 126),Z6978,(R u65 Z125 65)⟩,⟨(R Z826 u78 78),(R (R Z4358 u86 86) u124 124),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1530,(R Z5137 u78 78),Z1530,Z1530⟩,⟨(R u107 Z2228 107),Z5662,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z267,Z3458,Z7230,Z267⟩,⟨Z1083,(R Z4748 u124 124),Z1083,Z1083⟩,⟨Z1659,Z5248,Z1659,Z1659⟩,⟨(R u109 Z2357 109),(R (R Z5824 u56 56) u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z388,Z3620,(R Z7375 u16 16),Z388⟩,⟨Z1193,(R (R (R Z4898 u56 56) u120 120) u124 124),Z1193,Z1193⟩,⟨Z1882,(R Z5409 u124 124),Z1882,Z1882⟩,⟨(R u49 Z2579 49),Z6356,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z589 u28 28),Z3820,Z7655,(R Z589 u28 28)⟩,⟨Z1371,(R (R Z5043 u56 56) u120 120),Z1371,Z1371⟩,⟨Z2044,Z5527,Z2044,Z2044⟩,⟨Z2829,Z6821,Z2829,Z2829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2960,Z6870,(R u1 Z16 1)⟩,⟨(R u45 Z628 45),Z3880,Z7771,(R u45 Z628 45)⟩,⟨(R u92 Z1456 92),(R (R Z5070 u78 78) u124 124),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨Z2082,Z5576,Z2082,Z2082⟩⟩,⟨⟨Z173,Z3322,(R Z7057 u16 16),Z173⟩,⟨(R Z957 u17 17),(R Z4468 u90 90),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1583,(R (R Z5169 u78 78) u124 124),Z1583,Z1583⟩,⟨(R u43 Z2249 43),(R (R Z5713 u56 56) u120 120),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z321,Z3519,(R Z7309 u16 16),Z321⟩,⟨Z1110,(R Z4801 u86 86),Z1110,Z1110⟩,⟨Z1772,Z5276,Z1772,Z1772⟩,⟨(R Z2484 u128 128),(R (R (R Z5870 u56 56) u120 120) u124 124),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z3684,Z7504,(R u65 Z434 65)⟩,⟨(R Z1223 u56 56),(R Z4939 u90 90),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1955,(R Z5443 u86 86),Z1955,Z1955⟩,⟨(R (R Z2675 u120 120) u124 124),Z6580,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u107 Z3044 107),Z6915,(R u65 Z34 65)⟩,⟨(R Z746 u16 16),(R Z4110 u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1490,(R (R (R Z5099 u78 78) u86 86) u124 124),Z1490,Z1490⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5607 u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z193,Z3373,Z7138,Z193⟩,⟨(R u18 Z992 18),Z4572,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1604,(R Z5195 u90 90),Z1604,Z1604⟩,⟨(R u45 Z2308 45),(R (R (R Z5747 u56 56) u120 120) u124 124),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z348,Z3566,(R Z7328 u16 16),Z348⟩,⟨Z1159,(R Z4837 u90 90),Z1159,Z1159⟩,⟨Z1833,Z5329,Z1833,Z1833⟩,⟨(R u113 Z2511 113),Z6136,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z484,Z3735,Z7567,Z484⟩,⟨Z1255,(R Z4986 u90 90),Z1255,Z1255⟩,⟨Z1982,(R Z5476 u86 86),Z1982,Z1982⟩,⟨(R u113 Z2714 113),Z6736,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u109 Z3151 109),Z6963,(R u65 Z68 65)⟩,⟨Z808,(R Z4262 u90 90),Z808,Z808⟩,⟨Z1513,(R (R Z5120 u78 78) u90 90),Z1513,Z1513⟩,⟨Z2206,(R Z5642 u90 90),Z2206,Z2206⟩⟩,⟨⟨(R u65 Z237 65),Z3418,(R Z7186 u16 16),(R u65 Z237 65)⟩,⟨(R u92 Z1033 92),(R Z4700 u124 124),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1622,Z5224,Z1622,Z1622⟩,⟨(R u109 Z2325 109),(R (R (R Z5783 u56 56) u120 120) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z375 u16 16),Z3602,(R Z7350 u16 16),(R Z375 u16 16)⟩,⟨Z1181,Z4868,Z1181,Z1181⟩,⟨Z1864,(R Z5379 u124 124),Z1864,Z1864⟩,⟨(R u49 (R u18 Z2529 18) 49),(R Z6261 u16 16),(R u49 (R u18 Z2529 18) 49),(R u49 (R u18 Z2529 18) 49)⟩⟩,⟨⟨(R u43 Z532 43),Z3774,Z7602,(R u43 Z532 43)⟩,⟨(R u18 Z1312 18),Z5015,(R u18 Z1312 18),(R u18 Z1312 18)⟩,⟨Z2003,(R (R (R Z5505 u56 56) u86 86) u120 120),Z2003,Z2003⟩,⟨Z2787,Z6794,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u64 Z3220 64),Z6987,(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4374,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1540,(R Z5143 u78 78),Z1540,Z1540⟩,⟨(R u107 Z2233 107),(R Z5677 u124 124),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z272,Z3464,Z7236,Z272⟩,⟨(R Z1093 u86 86),(R (R Z4755 u78 78) u90 90),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R Z1675 u128 128),(R (R Z5254 u56 56) u120 120),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z5834 u56 56) u120 120),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z392,Z3637,(R Z7381 u16 16),Z392⟩,⟨Z1197,(R (R Z4908 u78 78) u90 90),Z1197,Z1197⟩,⟨Z1886,(R Z5416 u124 124),Z1886,Z1886⟩,⟨(R u113 Z2602 113),Z6404,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z596,Z3830,Z7663,Z596⟩,⟨(R Z1383 u28 28),(R Z5048 u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2049,Z5532,Z2049,Z2049⟩,⟨(R Z2834 u120 120),Z6826,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2971 u62 62),Z6889,(R u65 Z21 65)⟩,⟨(R u109 Z660 109),Z3886,Z7777,(R u109 Z660 109)⟩,⟨(R (R u92 (R Z1463 u90 90) 92) u124 124),(R Z5080 u78 78),(R (R u92 (R Z1463 u90 90) 92) u124 124),(R (R u92 (R Z1463 u90 90) 92) u124 124)⟩,⟨Z2090,(R (R (R Z5581 u56 56) u120 120) u124 124),Z2090,Z2090⟩⟩,⟨⟨Z179,Z3327,(R Z7065 u16 16),Z179⟩,⟨(R Z962 u17 17),(R (R Z4500 u56 56) u120 120),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1587,(R Z5177 u78 78),Z1587,Z1587⟩,⟨(R u107 Z2269 107),Z5724,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z330,Z3525,(R Z7314 u16 16),Z330⟩,⟨(R u18 Z1114 18),(R (R (R Z4809 u56 56) u86 86) u120 120),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨Z1779,Z5298,Z1779,Z1779⟩,⟨(R u49 Z2491 49),Z5984,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3707,Z7514,(R u65 Z446 65)⟩,⟨(R Z1227 u56 56),(R Z4961 u86 86),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1965,(R Z5448 u86 86),Z1965,Z1965⟩,⟨(R (R Z2679 u120 120) u124 124),Z6586,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R u64 Z3063 64),(R Z6921 u16 16),(R u18 (R u1 Z38 1) 18)⟩,⟨Z750,(R (R Z4130 u78 78) u86 86),Z750,Z750⟩,⟨Z1496,(R Z5104 u78 78),Z1496,Z1496⟩,⟨Z2177,(R (R Z5614 u90 90) u124 124),Z2177,Z2177⟩⟩,⟨⟨(R u1 Z201 1),Z3382,Z7142,(R u1 Z201 1)⟩,⟨Z999,(R (R Z4608 u56 56) u120 120),Z999,Z999⟩,⟨Z1608,(R (R Z5204 u56 56) u120 120),Z1608,Z1608⟩,⟨(R u45 Z2312 45),Z5761,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z352,Z3574,(R Z7334 u16 16),Z352⟩,⟨Z1163,(R (R Z4845 u56 56) u120 120),Z1163,Z1163⟩,⟨Z1841,(R Z5341 u90 90),Z1841,Z1841⟩,⟨(R u113 Z2515 113),Z6226,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3756,Z7573,(R Z507 u78 78)⟩,⟨(R Z1276 u17 17),Z4997,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z1986,(R (R (R Z5484 u56 56) u86 86) u120 120),Z1986,Z1986⟩,⟨(R u113 Z2725 113),Z6752,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u126 Z3201 126),Z6967,(R u1 Z89 1)⟩,⟨Z812,(R Z4322 u86 86),Z812,Z812⟩,⟨Z1518,(R (R Z5126 u78 78) u90 90),Z1518,Z1518⟩,⟨(R u43 Z2214 43),(R (R (R (R Z5647 u56 56) u90 90) u120 120) u124 124),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z255,Z3436,Z7213,Z255⟩,⟨Z1042,(R (R (R Z4712 u56 56) u120 120) u124 124),Z1042,Z1042⟩,⟨(R u64 Z1629 64),(R Z5232 u124 124),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2329,(R Z5799 u124 124),Z2329,Z2329⟩⟩,⟨⟨(R Z379 u16 16),Z3610,(R Z7364 u16 16),(R Z379 u16 16)⟩,⟨Z1185,Z4875,Z1185,Z1185⟩,⟨Z1873,(R Z5387 u124 124),Z1873,Z1873⟩,⟨(R u113 Z2549 113),(R Z6273 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3799,Z7634,(R u107 Z548 107)⟩,⟨(R u18 Z1316 18),Z5024,(R u18 Z1316 18),(R u18 Z1316 18)⟩,⟨Z2020,(R Z5512 u90 90),Z2020,Z2020⟩,⟨Z2806,Z6806,Z2806,Z2806⟩⟩⟩,⟨⟨⟨Z148,(R Z3260 u128 128),Z7002,Z148⟩,⟨(R u18 Z895 18),(R (R Z4406 u56 56) u120 120),(R u18 Z895 18),(R u18 Z895 18)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u90 90),(R Z5149 u78 78),(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R (R Z1566 u78 78) u86 86) u90 90)⟩,⟨(R u107 Z2237 107),(R Z5690 u124 124),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨(R Z295 u78 78),Z3489,Z7246,(R Z295 u78 78)⟩,⟨Z1098,(R Z4761 u78 78),Z1098,Z1098⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5262,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z5847 u56 56) u120 120) u124 124),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z396,Z3653,(R Z7389 u16 16),Z396⟩,⟨Z1201,(R Z4916 u78 78),Z1201,Z1201⟩,⟨Z1890,(R (R (R Z5427 u56 56) u86 86) u120 120),Z1890,Z1890⟩,⟨(R u113 Z2612 113),Z6418,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u92 Z603 92),Z3849,Z7699,(R u92 Z603 92)⟩,⟨(R u92 Z1389 92),(R Z5055 u124 124),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2054,Z5541,Z2054,Z2054⟩,⟨(R Z2838 u120 120),Z6848,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u113 Z2930 113),Z6853,(R u1 Z4 1)⟩,⟨(R u92 Z610 92),Z3861,Z7708,(R u92 Z610 92)⟩,⟨(R u92 Z1394 92),(R Z5063 u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2064,(R (R Z5555 u56 56) u120 120),Z2064,Z2064⟩⟩,⟨⟨Z161,(R u64 Z3271 64),Z7007,Z161⟩,⟨(R u18 (R Z905 u17 17) 18),(R Z4424 u90 90),(R u18 (R Z905 u17 17) 18),(R u18 (R Z905 u17 17) 18)⟩,⟨Z1576,(R (R Z5154 u78 78) u124 124),Z1576,Z1576⟩,⟨Z2242,(R (R Z5698 u56 56) u120 120),Z2242,Z2242⟩⟩,⟨⟨Z300,Z3498,Z7263,Z300⟩,⟨Z1103,Z4774,Z1103,Z1103⟩,⟨Z1749,Z5268,Z1749,Z1749⟩,⟨Z2435,Z5856,Z2435,Z2435⟩⟩,⟨⟨Z401,Z3674,Z7492,Z401⟩,⟨Z1207,Z4926,Z1207,Z1207⟩,⟨(R u109 Z1918 109),(R (R Z5433 u86 86) u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2628,Z6458,Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u43 Z3005 43),Z6904,(R u65 Z26 65)⟩,⟨(R Z692 u16 16),(R (R Z4036 u56 56) u120 120),Z7784,(R Z692 u16 16)⟩,⟨Z1468,(R (R (R Z5089 u78 78) u86 86) u90 90),Z1468,Z1468⟩,⟨(R Z2100 u120 120),(R Z5593 u90 90),(R Z2100 u120 120),(R Z2100 u120 120)⟩⟩,⟨⟨Z186,Z3345,Z7098,Z186⟩,⟨Z983,Z4516,Z983,Z983⟩,⟨Z1592,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1592,Z1592⟩,⟨(R u107 Z2277 107),Z5738,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z335,Z3555,(R Z7320 u16 16),Z335⟩,⟨Z1152,Z4819,Z1152,Z1152⟩,⟨(R u43 Z1789 43),(R Z5304 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2499 49),Z6050,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z466,Z3715,Z7531,Z466⟩,⟨(R Z1248 u86 86),Z4967,(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨Z1972,(R Z5456 u86 86),Z1972,Z1972⟩,⟨(R u49 Z2692 49),Z6612,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R u126 (R u109 Z3137 109) 126),(R Z6930 u16 16),(R u18 (R u1 Z43 1) 18)⟩,⟨Z764,(R Z4172 u78 78),Z764,Z764⟩,⟨Z1501,(R (R Z5112 u78 78) u124 124),Z1501,Z1501⟩,⟨Z2199,(R (R (R Z5628 u56 56) u90 90) u120 120),Z2199,Z2199⟩⟩,⟨⟨(R u65 Z221 65),Z3393,(R Z7179 u16 16),(R u65 Z221 65)⟩,⟨(R u92 Z1020 92),(R (R Z4660 u56 56) u120 120),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1613,(R Z5211 u86 86),Z1613,Z1613⟩,⟨(R u109 Z2317 109),Z5773,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z359,Z3591,(R Z7340 u16 16),Z359⟩,⟨Z1168,(R (R Z4855 u56 56) u120 120),Z1168,Z1168⟩,⟨Z1852,Z5358,Z1852,Z1852⟩,⟨Z2522,(R Z6244 u16 16),Z2522,Z2522⟩⟩,⟨⟨(R u43 Z516 43),Z3762,Z7583,(R u43 Z516 43)⟩,⟨Z1293,Z5004,Z1293,Z1293⟩,⟨Z1991,(R Z5494 u86 86),Z1991,Z1991⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z6768 u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R u126 Z3206 126) u128 128),Z6974,(R u65 Z115 65)⟩,⟨Z823,(R Z4352 u86 86),Z823,Z823⟩,⟨Z1524,(R Z5133 u78 78),Z1524,Z1524⟩,⟨(R u43 Z2225 43),Z5658,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z262,Z3454,Z7225,Z262⟩,⟨(R Z1065 u17 17),Z4742,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1654,(R (R Z5244 u90 90) u124 124),Z1654,Z1654⟩,⟨(R u45 Z2336 45),(R (R Z5813 u56 56) u120 120),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z384,Z3617,(R Z7371 u16 16),Z384⟩,⟨Z1190,(R (R Z4890 u56 56) u120 120),Z1190,Z1190⟩,⟨Z1879,(R (R Z5404 u56 56) u120 120),Z1879,Z1879⟩,⟨(R u113 Z2556 113),(R Z6286 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z3816,Z7652,(R (R Z586 u16 16) u28 28)⟩,⟨(R u18 Z1327 18),(R Z5033 u124 124),(R u18 Z1327 18),(R u18 Z1327 18)⟩,⟨Z2038,(R (R Z5518 u90 90) u124 124),Z2038,Z2038⟩,⟨(R Z2812 u56 56),Z6814,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2946,Z6860,(R u1 Z9 1)⟩,⟨(R u45 Z622 45),Z3866,Z7721,(R u45 Z622 45)⟩,⟨(R u92 Z1444 92),(R Z5067 u78 78),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2077,(R Z5569 u124 124),Z2077,Z2077⟩⟩,⟨⟨Z166,Z3318,(R Z7054 u16 16),Z166⟩,⟨Z936,(R (R (R Z4456 u56 56) u90 90) u120 120),Z936,Z936⟩,⟨Z1580,(R (R Z5162 u78 78) u124 124),Z1580,Z1580⟩,⟨(R u43 Z2246 43),(R (R Z5704 u56 56) u120 120),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z310,Z3505,Z7281,Z310⟩,⟨(R u18 Z1107 18),(R (R Z4795 u56 56) u120 120),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨Z1768,Z5272,Z1768,Z1768⟩,⟨Z2479,(R (R (R Z5863 u56 56) u120 120) u124 124),Z2479,Z2479⟩⟩,⟨⟨Z405,Z3680,Z7499,Z405⟩,⟨Z1215,(R (R Z4933 u56 56) u120 120),Z1215,Z1215⟩,⟨(R u109 Z1931 109),(R (R (R (R Z5439 u56 56) u86 86) u90 90) u120 120),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2651 u56 56),Z6476,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u107 Z3037 107),Z6910,(R u65 Z30 65)⟩,⟨Z696,Z4104,Z7789,Z696⟩,⟨Z1487,(R (R Z5096 u78 78) u86 86),Z1487,Z1487⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5603 u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z190,Z3359,Z7112,Z190⟩,⟨Z988,(R Z4542 u124 124),Z988,Z988⟩,⟨Z1600,(R (R (R Z5189 u56 56) u78 78) u120 120),Z1600,Z1600⟩,⟨(R u45 Z2300 45),(R (R Z5743 u56 56) u120 120),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z343,Z3561,(R Z7325 u16 16),Z343⟩,⟨Z1156,(R Z4830 u90 90),Z1156,Z1156⟩,⟨(R u107 Z1827 107),(R Z5311 u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2508 113),Z6068,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z478,Z3721,Z7535,Z478⟩,⟨(R Z1252 u120 120),(R Z4981 u90 90),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1979,(R (R Z5461 u86 86) u124 124),Z1979,Z1979⟩,⟨(R u113 Z2708 113),Z6722,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u109 Z3145 109),Z6959,(R u65 Z63 65)⟩,⟨Z774,(R Z4194 u86 86),Z774,Z774⟩,⟨Z1507,(R (R Z5117 u78 78) u90 90),Z1507,Z1507⟩,⟨Z2203,(R Z5637 u90 90),Z2203,Z2203⟩⟩,⟨⟨(R u65 Z231 65),Z3413,(R Z7183 u16 16),(R u65 Z231 65)⟩,⟨(R u92 Z1024 92),(R (R Z4694 u56 56) u120 120),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1617,(R (R Z5219 u86 86) u124 124),Z1617,Z1617⟩,⟨(R u109 Z2322 109),Z5778,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z366,Z3598,(R Z7346 u16 16),Z366⟩,⟨Z1178,Z4863,Z1178,Z1178⟩,⟨Z1859,(R Z5370 u124 124),Z1859,Z1859⟩,⟨(R u49 (R u18 Z2526 18) 49),(R Z6252 u16 16),(R u49 (R u18 Z2526 18) 49),(R u49 (R u18 Z2526 18) 49)⟩⟩,⟨⟨(R u43 Z528 43),Z3767,Z7599,(R u43 Z528 43)⟩,⟨(R Z1304 u90 90),(R Z5009 u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z1995,(R (R Z5500 u86 86) u124 124),Z1995,Z1995⟩,⟨(R u126 Z2768 126),(R Z6775 u16 16),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R u126 Z3210 126) u128 128),Z6980,(R u65 Z126 65)⟩,⟨(R Z827 u78 78),(R (R Z4360 u86 86) u124 124),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1531,(R Z5138 u78 78),Z1531,Z1531⟩,⟨(R u107 Z2229 107),Z5667,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z268,Z3460,Z7232,Z268⟩,⟨(R Z1089 u86 86),(R Z4751 u78 78),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨(R u92 Z1662 92),Z5249,(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z5828 u56 56) u120 120),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z389,Z3632,(R Z7378 u16 16),Z389⟩,⟨Z1194,(R (R Z4900 u56 56) u120 120),Z1194,Z1194⟩,⟨Z1883,Z5411,Z1883,Z1883⟩,⟨(R u49 Z2586 49),Z6368,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z3821,Z7656,(R (R Z590 u16 16) u28 28)⟩,⟨Z1378,(R Z5044 u124 124),Z1378,Z1378⟩,⟨Z2046,(R (R Z5528 u56 56) u120 120),Z2046,Z2046⟩,⟨Z2830,Z6823,Z2830,Z2830⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z2962,Z6871,(R (R u1 Z18 1) u17 17)⟩,⟨(R u45 Z634 45),Z3881,Z7772,(R u45 Z634 45)⟩,⟨(R u92 (R Z1460 u90 90) 92),(R Z5072 u78 78),(R u92 (R Z1460 u90 90) 92),(R u92 (R Z1460 u90 90) 92)⟩,⟨Z2084,(R (R Z5577 u56 56) u120 120),Z2084,Z2084⟩⟩,⟨⟨Z174,Z3323,(R Z7059 u16 16),Z174⟩,⟨(R Z958 u17 17),Z4496,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1584,(R Z5171 u78 78),Z1584,Z1584⟩,⟨(R u43 Z2250 43),Z5716,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z323,Z3521,(R Z7311 u16 16),Z323⟩,⟨Z1111,(R Z4802 u86 86),Z1111,Z1111⟩,⟨Z1775,(R (R Z5281 u56 56) u120 120),Z1775,Z1775⟩,⟨(R Z2485 u128 128),(R Z5966 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u65 Z437 65),Z3688,Z7507,(R u65 Z437 65)⟩,⟨(R Z1224 u56 56),Z4946,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1956,(R Z5445 u86 86),Z1956,Z1956⟩,⟨(R (R Z2676 u120 120) u124 124),Z6582,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Z35,(R u107 Z3045 107),(R Z6918 u16 16),Z35⟩,⟨(R Z747 u16 16),(R Z4111 u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1493,(R (R Z5101 u78 78) u86 86),Z1493,Z1493⟩,⟨Z2155,(R Z5611 u90 90),Z2155,Z2155⟩⟩,⟨⟨Z194,Z3375,Z7139,Z194⟩,⟨(R u18 Z993 18),(R (R Z4574 u56 56) u120 120),(R u18 Z993 18),(R u18 Z993 18)⟩,⟨Z1605,Z5199,Z1605,Z1605⟩,⟨(R u45 Z2309 45),(R (R Z5749 u56 56) u120 120),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z349,Z3569,(R Z7329 u16 16),Z349⟩,⟨Z1160,Z4839,Z1160,Z1160⟩,⟨Z1837,(R (R Z5336 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u113 Z2512 113),(R Z6170 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z489,Z3738,Z7569,Z489⟩,⟨Z1260,(R (R (R Z4987 u56 56) u90 90) u120 120),Z1260,Z1260⟩,⟨Z1983,(R (R (R Z5477 u56 56) u86 86) u120 120),Z1983,Z1983⟩,⟨(R u113 Z2718 113),Z6739,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u126 Z3189 126),Z6964,(R u65 Z70 65)⟩,⟨Z809,(R Z4264 u90 90),Z809,Z809⟩,⟨Z1514,(R (R Z5122 u78 78) u90 90),Z1514,Z1514⟩,⟨(R u43 Z2211 43),(R (R (R Z5643 u56 56) u90 90) u120 120),(R u43 Z2211 43),(R u43 Z2211 43)⟩⟩,⟨⟨(R u65 Z239 65),Z3432,Z7204,(R u65 Z239 65)⟩,⟨Z1034,Z4708,Z1034,Z1034⟩,⟨Z1623,Z5225,Z1623,Z1623⟩,⟨(R u109 Z2326 109),(R (R Z5785 u56 56) u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z376,Z3606,(R Z7351 u16 16),Z376⟩,⟨Z1182,Z4870,Z1182,Z1182⟩,⟨Z1866,Z5381,Z1866,Z1866⟩,⟨(R u49 Z2530 49),(R Z6266 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3793,Z7603,(R u107 Z542 107)⟩,⟨Z1313,(R (R Z5017 u56 56) u120 120),Z1313,Z1313⟩,⟨Z2006,(R (R Z5507 u86 86) u124 124),Z2006,Z2006⟩,⟨Z2801,Z6797,Z2801,Z2801⟩⟩⟩,⟨⟨⟨Z139,Z3237,Z6988,Z139⟩,⟨(R u113 (R u65 Z875 65) 113),Z4378,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1541 u62 62),(R (R (R Z5144 u56 56) u78 78) u120 120),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u107 Z2234 107),(R (R Z5683 u56 56) u120 120),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z277,Z3465,Z7239,Z277⟩,⟨Z1094,(R Z4756 u78 78),Z1094,Z1094⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5255 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5839 u56 56) u120 120),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z393,Z3639,(R Z7384 u16 16),Z393⟩,⟨Z1198,(R Z4909 u78 78),Z1198,Z1198⟩,⟨Z1887,(R (R Z5418 u86 86) u90 90),Z1887,Z1887⟩,⟨(R u113 Z2603 113),Z6406,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u92 Z597 92),Z3842,Z7673,(R u92 Z597 92)⟩,⟨(R Z1385 u28 28),Z5050,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2050,Z5537,Z2050,Z2050⟩,⟨(R Z2835 u120 120),Z6830,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 Z2978 126),Z6892,(R u65 Z22 65)⟩,⟨(R u109 Z663 109),(R Z4000 u90 90),Z7778,(R u109 Z663 109)⟩,⟨(R (R u92 Z1464 92) u124 124),(R Z5083 u78 78),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨Z2093,(R (R Z5583 u56 56) u120 120),Z2093,Z2093⟩⟩,⟨⟨Z180,Z3328,(R Z7066 u16 16),Z180⟩,⟨Z967,(R Z4502 u124 124),Z967,Z967⟩,⟨Z1588,(R Z5178 u78 78),Z1588,Z1588⟩,⟨(R u107 Z2270 107),(R (R Z5728 u56 56) u120 120),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z331,Z3545,(R Z7315 u16 16),Z331⟩,⟨Z1148,(R (R Z4810 u86 86) u124 124),Z1148,Z1148⟩,⟨Z1780,(R (R Z5299 u56 56) u120 120),Z1780,Z1780⟩,⟨(R u49 Z2492 49),Z5994,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3708,Z7516,(R u65 Z449 65)⟩,⟨Z1232,(R (R (R Z4962 u56 56) u86 86) u120 120),Z1232,Z1232⟩,⟨Z1966,(R Z5449 u86 86),Z1966,Z1966⟩,⟨(R (R Z2680 u120 120) u124 124),Z6587,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3076 u28 28),(R Z6923 u16 16),(R u1 Z39 1)⟩,⟨Z752,(R (R Z4132 u78 78) u86 86),Z752,Z752⟩,⟨Z1497,(R Z5106 u78 78),Z1497,Z1497⟩,⟨Z2178,(R Z5616 u90 90),Z2178,Z2178⟩⟩,⟨⟨(R u1 Z205 1),Z3384,(R Z7174 u16 16),(R u1 Z205 1)⟩,⟨(R u18 Z1001 18),Z4632,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1609,(R Z5205 u124 124),Z1609,Z1609⟩,⟨(R u109 Z2313 109),(R (R Z5764 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z353,Z3575,(R Z7335 u16 16),Z353⟩,⟨Z1164,(R Z4846 u124 124),Z1164,Z1164⟩,⟨Z1844,(R Z5342 u90 90),Z1844,Z1844⟩,⟨(R u113 Z2516 113),(R Z6238 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z3758,Z7574,(R (R Z508 u78 78) u90 90)⟩,⟨(R Z1278 u17 17),(R (R Z4998 u56 56) u120 120),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z1987,(R (R Z5485 u86 86) u124 124),Z1987,Z1987⟩,⟨(R u113 Z2726 113),Z6758,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u126 Z3202 126),Z6968,(R u1 Z91 1)⟩,⟨Z813,(R Z4326 u86 86),Z813,Z813⟩,⟨Z1519,(R Z5128 u78 78),Z1519,Z1519⟩,⟨(R u43 Z2216 43),(R (R (R Z5649 u56 56) u90 90) u120 120),(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z256,Z3437,Z7215,Z256⟩,⟨Z1044,(R (R Z4718 u56 56) u120 120),Z1044,Z1044⟩,⟨(R u64 Z1634 64),Z5234,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u45 Z2330 45),(R (R Z5803 u56 56) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z380,Z3613,(R Z7365 u16 16),Z380⟩,⟨Z1186,Z4876,Z1186,Z1186⟩,⟨Z1875,Z5389,Z1875,Z1875⟩,⟨(R u113 Z2550 113),(R Z6278 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3800,Z7635,(R u107 Z551 107)⟩,⟨Z1317,(R (R Z5025 u56 56) u120 120),Z1317,Z1317⟩,⟨Z2021,(R Z5513 u90 90),Z2021,Z2021⟩,⟨Z2807,Z6809,Z2807,Z2807⟩⟩⟩,⟨⟨⟨Z152,(R Z3261 u128 128),Z7003,Z152⟩,⟨(R u18 Z896 18),(R (R Z4408 u56 56) u120 120),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1572,(R Z5150 u78 78),Z1572,Z1572⟩,⟨(R u107 Z2238 107),Z5693,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R Z296 u86 86),Z3491,Z7257,(R Z296 u86 86)⟩,⟨Z1099,(R (R (R Z4764 u56 56) u78 78) u120 120),Z1099,Z1099⟩,⟨Z1731,Z5263,Z1731,Z1731⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5849 u56 56) u120 120),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z397,Z3654,(R Z7392 u16 16),Z397⟩,⟨Z1202,(R (R (R Z4917 u56 56) u78 78) u120 120),Z1202,Z1202⟩,⟨(R u45 Z1892 45),(R (R Z5428 u86 86) u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2613 113),Z6422,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u92 Z605 92),Z3854,Z7700,(R u92 Z605 92)⟩,⟨(R u92 Z1390 92),(R (R Z5058 u78 78) u86 86),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2056,Z5544,Z2056,Z2056⟩,⟨Z2893,Z6849,Z2893,Z2893⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u113 Z2934 113),Z6854,(R u1 Z5 1)⟩,⟨(R u92 Z611 92),Z3862,Z7710,(R u92 Z611 92)⟩,⟨(R u92 Z1395 92),(R Z5064 u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2067,(R (R Z5562 u56 56) u120 120),Z2067,Z2067⟩⟩,⟨⟨Z162,(R u64 Z3274 64),Z7023,Z162⟩,⟨(R u18 (R Z906 u17 17) 18),(R Z4428 u90 90),(R u18 (R Z906 u17 17) 18),(R u18 (R Z906 u17 17) 18)⟩,⟨Z1577,(R Z5156 u78 78),Z1577,Z1577⟩,⟨(R u43 Z2243 43),(R Z5699 u124 124),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z304,Z3500,Z7270,Z304⟩,⟨Z1104,(R (R Z4780 u56 56) u120 120),Z1104,Z1104⟩,⟨Z1754,Z5269,Z1754,Z1754⟩,⟨(R Z2457 u16 16),(R (R (R Z5857 u56 56) u120 120) u124 124),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z402,Z3675,Z7493,Z402⟩,⟨Z1209,Z4927,Z1209,Z1209⟩,⟨(R u109 Z1924 109),(R (R Z5434 u86 86) u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2642,Z6460,Z2642,Z2642⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u43 Z3009 43),Z6905,(R u65 Z27 65)⟩,⟨(R Z693 u16 16),Z4048,Z7785,(R Z693 u16 16)⟩,⟨Z1471,(R (R Z5090 u78 78) u86 86),Z1471,Z1471⟩,⟨(R Z2101 u120 120),(R (R (R Z5594 u56 56) u90 90) u120 120),(R Z2101 u120 120),(R Z2101 u120 120)⟩⟩,⟨⟨Z187,Z3351,Z7099,Z187⟩,⟨Z984,Z4536,Z984,Z984⟩,⟨Z1594,(R (R Z5184 u78 78) u124 124),Z1594,Z1594⟩,⟨(R u45 Z2297 45),(R (R Z5739 u56 56) u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z336,Z3557,(R Z7321 u16 16),Z336⟩,⟨Z1153,Z4821,Z1153,Z1153⟩,⟨(R u107 Z1815 107),Z5306,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 (R Z2505 u17 17) 49),Z6054,(R u49 (R Z2505 u17 17) 49),(R u49 (R Z2505 u17 17) 49)⟩⟩,⟨⟨Z471,Z3716,Z7532,Z471⟩,⟨(R (R Z1249 u86 86) u120 120),Z4968,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z1973,(R Z5458 u86 86),Z1973,Z1973⟩,⟨(R u49 Z2693 49),Z6713,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u126 (R u109 Z3139 109) 126),Z6947,(R u1 Z44 1)⟩,⟨Z767,(R (R (R Z4174 u56 56) u78 78) u120 120),Z767,Z767⟩,⟨Z1503,(R Z5114 u78 78),Z1503,Z1503⟩,⟨Z2200,(R (R Z5629 u90 90) u124 124),Z2200,Z2200⟩⟩,⟨⟨(R u65 Z225 65),Z3394,(R Z7180 u16 16),(R u65 Z225 65)⟩,⟨Z1021,Z4676,Z1021,Z1021⟩,⟨Z1614,(R Z5216 u86 86),Z1614,Z1614⟩,⟨(R u109 Z2319 109),Z5774,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z360,Z3593,(R Z7341 u16 16),Z360⟩,⟨Z1175,(R Z4856 u124 124),Z1175,Z1175⟩,⟨Z1853,(R (R Z5359 u56 56) u120 120),Z1853,Z1853⟩,⟨(R u49 Z2523 49),(R Z6246 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3763,Z7584,(R u43 Z519 43)⟩,⟨Z1299,Z5006,Z1299,Z1299⟩,⟨Z1992,(R (R (R Z5495 u56 56) u86 86) u120 120),Z1992,Z1992⟩,⟨(R Z2757 u56 56),(R Z6770 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R u126 Z3207 126) u128 128),Z6976,(R u65 Z116 65)⟩,⟨(R Z824 u78 78),(R (R (R Z4354 u56 56) u86 86) u120 120),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1525,(R (R (R Z5134 u56 56) u78 78) u120 120),Z1525,Z1525⟩,⟨(R u107 Z2226 107),(R (R Z5659 u56 56) u120 120),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z263,Z3455,Z7227,Z263⟩,⟨(R Z1067 u17 17),Z4745,(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨(R u92 Z1656 92),(R Z5246 u90 90),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u45 Z2338 45),(R Z5815 u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z385,Z3618,(R Z7373 u16 16),Z385⟩,⟨Z1191,Z4893,Z1191,Z1191⟩,⟨Z1880,(R Z5405 u124 124),Z1880,Z1880⟩,⟨Z2575,(R Z6288 u16 16),Z2575,Z2575⟩⟩,⟨⟨(R Z587 u16 16),Z3817,Z7653,(R Z587 u16 16)⟩,⟨(R Z1330 u28 28),(R (R Z5038 u56 56) u120 120),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2041,(R Z5520 u90 90),Z2041,Z2041⟩,⟨Z2827,Z6815,Z2827,Z2827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2949,Z6863,(R u1 Z12 1)⟩,⟨(R u45 Z625 45),Z3868,Z7723,(R u45 Z625 45)⟩,⟨(R u92 Z1445 92),(R Z5068 u78 78),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2079,(R (R Z5573 u56 56) u120 120),Z2079,Z2079⟩⟩,⟨⟨Z167,Z3319,(R Z7055 u16 16),Z167⟩,⟨Z941,(R (R Z4458 u90 90) u124 124),Z941,Z941⟩,⟨Z1581,(R Z5164 u78 78),Z1581,Z1581⟩,⟨(R u43 Z2247 43),(R Z5706 u124 124),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z314,Z3506,(R Z7307 u16 16),Z314⟩,⟨(R u18 Z1108 18),(R Z4796 u124 124),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨Z1770,(R (R Z5273 u56 56) u120 120),Z1770,Z1770⟩,⟨(R Z2482 u128 128),(R (R Z5865 u56 56) u120 120),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z406,Z3682,Z7501,Z406⟩,⟨Z1218,(R Z4934 u124 124),Z1218,Z1218⟩,⟨Z1939,(R (R (R Z5440 u86 86) u90 90) u124 124),Z1939,Z1939⟩,⟨Z2652,Z6480,Z2652,Z2652⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u107 Z3041 107),Z6911,(R u65 Z31 65)⟩,⟨(R Z697 u16 16),(R (R Z4106 u56 56) u120 120),Z7791,(R Z697 u16 16)⟩,⟨Z1488,(R (R Z5097 u78 78) u86 86),Z1488,Z1488⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z5604 u56 56) u90 90) u120 120),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z191,Z3366,Z7120,Z191⟩,⟨Z989,(R Z4544 u124 124),Z989,Z989⟩,⟨Z1601,(R (R Z5191 u78 78) u124 124),Z1601,Z1601⟩,⟨(R u45 Z2301 45),(R Z5744 u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z346,Z3563,(R Z7326 u16 16),Z346⟩,⟨Z1157,(R (R (R Z4834 u56 56) u90 90) u120 120),Z1157,Z1157⟩,⟨(R u107 Z1828 107),(R (R (R Z5323 u56 56) u86 86) u120 120),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2509 113),Z6088,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z480,Z3724,Z7536,Z480⟩,⟨(R (R Z1253 u86 86) u120 120),(R Z4982 u90 90),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨Z1980,(R Z5463 u86 86),Z1980,Z1980⟩,⟨(R u113 Z2712 113),Z6724,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u109 Z3147 109),Z6960,(R u65 Z65 65)⟩,⟨Z775,(R (R Z4238 u56 56) u120 120),Z775,Z775⟩,⟨Z1509,(R (R Z5118 u78 78) u90 90),Z1509,Z1509⟩,⟨Z2204,(R (R (R Z5639 u56 56) u90 90) u120 120),Z2204,Z2204⟩⟩,⟨⟨(R u65 Z232 65),Z3415,(R Z7184 u16 16),(R u65 Z232 65)⟩,⟨Z1025,(R (R Z4696 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1618,(R Z5221 u86 86),Z1618,Z1618⟩,⟨(R u109 Z2323 109),(R (R Z5779 u56 56) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z369,Z3599,(R Z7347 u16 16),Z369⟩,⟨Z1179,(R (R Z4864 u56 56) u120 120),Z1179,Z1179⟩,⟨Z1862,Z5377,Z1862,Z1862⟩,⟨(R u49 Z2527 49),(R Z6258 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u43 Z530 43),Z3769,Z7600,(R u43 Z530 43)⟩,⟨(R Z1305 u90 90),Z5011,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z1996,(R Z5502 u86 86),Z1996,Z1996⟩,⟨(R u126 Z2777 126),(R Z6776 u16 16),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3211,Z6983,(R u65 Z127 65)⟩,⟨Z828,(R Z4366 u86 86),Z828,Z828⟩,⟨Z1533,(R Z5140 u78 78),Z1533,Z1533⟩,⟨(R u107 Z2230 107),(R (R Z5668 u56 56) u120 120),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z269,Z3462,Z7233,Z269⟩,⟨(R Z1090 u86 86),(R Z4752 u78 78),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨(R u92 Z1663 92),Z5252,(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u109 Z2360 109),(R Z5829 u124 124),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z390,Z3633,(R Z7379 u16 16),Z390⟩,⟨Z1195,(R Z4902 u124 124),Z1195,Z1195⟩,⟨Z1884,(R (R (R Z5412 u56 56) u120 120) u124 124),Z1884,Z1884⟩,⟨(R u49 Z2587 49),Z6384,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z3823,Z7657,(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1381 u28 28),Z5046,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2047,(R Z5529 u124 124),Z2047,Z2047⟩,⟨Z2831,Z6824,Z2831,Z2831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2966,Z6872,(R u65 Z19 65)⟩,⟨(R u109 Z657 109),Z3884,Z7773,(R u109 Z657 109)⟩,⟨(R (R u92 (R Z1461 u90 90) 92) u124 124),(R (R Z5075 u78 78) u90 90),(R (R u92 (R Z1461 u90 90) 92) u124 124),(R (R u92 (R Z1461 u90 90) 92) u124 124)⟩,⟨Z2086,(R Z5578 u124 124),Z2086,Z2086⟩⟩,⟨⟨Z176,Z3325,(R Z7060 u16 16),Z176⟩,⟨(R Z959 u17 17),(R (R Z4498 u56 56) u120 120),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1585,(R Z5172 u78 78),Z1585,Z1585⟩,⟨(R u43 Z2251 43),(R (R Z5721 u56 56) u120 120),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z328,Z3522,(R Z7312 u16 16),Z328⟩,⟨(R u18 Z1112 18),(R Z4803 u86 86),(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨Z1777,(R (R Z5288 u56 56) u120 120),Z1777,Z1777⟩,⟨(R Z2486 u128 128),Z5976,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R u65 Z440 65),Z3690,Z7508,(R u65 Z440 65)⟩,⟨(R Z1225 u56 56),(R (R Z4948 u56 56) u120 120),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1962,(R Z5446 u86 86),Z1962,Z1962⟩,⟨(R Z2677 u120 120),Z6584,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3047 u124 124),(R Z6919 u16 16),(R u1 Z36 1)⟩,⟨(R Z748 u16 16),(R Z4112 u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1494,(R (R Z5102 u78 78) u90 90),Z1494,Z1494⟩,⟨Z2175,(R Z5612 u90 90),Z2175,Z2175⟩⟩,⟨⟨(R u1 Z195 1),Z3378,Z7140,(R u1 Z195 1)⟩,⟨Z995,(R (R Z4575 u56 56) u120 120),Z995,Z995⟩,⟨Z1606,Z5200,Z1606,Z1606⟩,⟨(R u45 Z2310 45),(R Z5751 u124 124),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z350,Z3570,(R Z7330 u16 16),Z350⟩,⟨Z1161,Z4841,Z1161,Z1161⟩,⟨Z1838,(R Z5337 u124 124),Z1838,Z1838⟩,⟨(R u113 Z2513 113),(R Z6172 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z500,Z3739,Z7570,Z500⟩,⟨Z1266,(R (R Z4988 u90 90) u124 124),Z1266,Z1266⟩,⟨Z1984,(R (R Z5478 u86 86) u124 124),Z1984,Z1984⟩,⟨(R u113 Z2719 113),Z6742,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R u126 Z3191 126),Z6965,(R Z87 u82 82)⟩,⟨Z810,(R (R Z4318 u86 86) u90 90),Z810,Z810⟩,⟨Z1515,(R (R (R (R Z5123 u56 56) u78 78) u90 90) u120 120),Z1515,Z1515⟩,⟨(R u43 Z2212 43),(R (R Z5644 u90 90) u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z247,Z3433,Z7206,Z247⟩,⟨(R u92 Z1035 92),(R (R (R Z4710 u56 56) u120 120) u124 124),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1625,Z5230,Z1625,Z1625⟩,⟨(R u109 Z2327 109),(R (R Z5792 u56 56) u120 120),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R Z377 u16 16),Z3608,(R Z7362 u16 16),(R Z377 u16 16)⟩,⟨Z1183,(R (R Z4872 u56 56) u120 120),Z1183,Z1183⟩,⟨Z1869,Z5384,Z1869,Z1869⟩,⟨(R u49 (R u18 Z2531 18) 49),(R Z6270 u16 16),(R u49 (R u18 Z2531 18) 49),(R u49 (R u18 Z2531 18) 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3794,Z7608,(R u107 Z545 107)⟩,⟨Z1314,(R Z5018 u124 124),Z1314,Z1314⟩,⟨Z2017,(R Z5509 u90 90),Z2017,Z2017⟩,⟨Z2803,Z6800,Z2803,Z2803⟩⟩⟩,⟨⟨⟨Z141,Z3255,Z6990,Z141⟩,⟨(R u113 (R u65 Z876 65) 113),Z4402,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1544 u62 62),(R (R Z5145 u78 78) u124 124),(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨(R u107 Z2235 107),(R Z5684 u124 124),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z286,Z3467,Z7240,Z286⟩,⟨(R u18 Z1096 18),(R Z4757 u78 78),(R u18 Z1096 18),(R u18 Z1096 18)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5257,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5843 u56 56) u120 120),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z394,Z3641,(R Z7386 u16 16),Z394⟩,⟨Z1199,(R Z4911 u78 78),Z1199,Z1199⟩,⟨Z1888,(R Z5420 u86 86),Z1888,Z1888⟩,⟨(R u113 Z2604 113),Z6414,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u92 Z599 92),Z3847,Z7674,(R u92 Z599 92)⟩,⟨(R u92 Z1387 92),(R (R (R Z5051 u56 56) u120 120) u124 124),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2051,(R (R Z5538 u56 56) u120 120),Z2051,Z2051⟩,⟨(R Z2836 u120 120),Z6833,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 Z2989 126),Z6895,(R u65 Z23 65)⟩,⟨(R u109 Z664 109),Z4032,Z7779,(R u109 Z664 109)⟩,⟨(R (R u92 (R Z1465 u90 90) 92) u124 124),(R (R (R Z5084 u56 56) u78 78) u120 120),(R (R u92 (R Z1465 u90 90) 92) u124 124),(R (R u92 (R Z1465 u90 90) 92) u124 124)⟩,⟨(R Z2096 u120 120),(R Z5585 u124 124),(R Z2096 u120 120),(R Z2096 u120 120)⟩⟩,⟨⟨Z183,Z3335,Z7086,Z183⟩,⟨Z968,(R Z4504 u124 124),Z968,Z968⟩,⟨Z1589,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1589,Z1589⟩,⟨(R u107 Z2272 107),(R Z5729 u124 124),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z332,Z3546,(R Z7316 u16 16),Z332⟩,⟨Z1149,(R Z4812 u86 86),Z1149,Z1149⟩,⟨Z1781,(R Z5300 u124 124),Z1781,Z1781⟩,⟨(R u49 Z2493 49),Z5996,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z455,Z3710,Z7517,Z455⟩,⟨Z1233,(R (R Z4963 u86 86) u124 124),Z1233,Z1233⟩,⟨Z1967,(R (R (R Z5450 u56 56) u86 86) u120 120),Z1967,Z1967⟩,⟨Z2681,Z6588,Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3105,(R Z6925 u16 16),(R u1 Z40 1)⟩,⟨Z753,(R Z4134 u78 78),Z753,Z753⟩,⟨Z1498,(R Z5109 u78 78),Z1498,Z1498⟩,⟨Z2179,(R (R (R Z5621 u56 56) u90 90) u120 120),Z2179,Z2179⟩⟩,⟨⟨(R u1 Z206 1),Z3385,(R Z7175 u16 16),(R u1 Z206 1)⟩,⟨(R u18 Z1002 18),(R (R Z4634 u56 56) u120 120),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨Z1610,Z5207,Z1610,Z1610⟩,⟨(R u109 Z2314 109),(R Z5765 u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z354,Z3578,(R Z7336 u16 16),Z354⟩,⟨Z1165,Z4848,Z1165,Z1165⟩,⟨Z1847,(R (R (R Z5348 u56 56) u90 90) u120 120),Z1847,Z1847⟩,⟨(R u113 Z2517 113),(R Z6240 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z3759,Z7576,(R (R Z510 u78 78) u90 90)⟩,⟨(R Z1279 u17 17),(R Z4999 u124 124),(R Z1279 u17 17),(R Z1279 u17 17)⟩,⟨Z1988,(R Z5487 u86 86),Z1988,Z1988⟩,⟨Z2731,(R Z6765 u16 16),Z2731,Z2731⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u126 Z3203 126),Z6969,(R u1 Z100 1)⟩,⟨Z820,(R Z4346 u86 86),Z820,Z820⟩,⟨Z1520,(R Z5129 u78 78),Z1520,Z1520⟩,⟨(R u43 Z2222 43),(R (R Z5651 u90 90) u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z257,Z3439,Z7216,Z257⟩,⟨Z1056,(R (R Z4719 u56 56) u120 120),Z1056,Z1056⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z5235 u90 90),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u45 Z2331 45),(R (R Z5807 u56 56) u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z381,Z3614,(R Z7366 u16 16),Z381⟩,⟨Z1187,(R (R Z4879 u56 56) u120 120),Z1187,Z1187⟩,⟨Z1876,(R (R Z5393 u56 56) u120 120),Z1876,Z1876⟩,⟨(R u113 Z2551 113),(R Z6280 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3810,Z7638,(R u107 Z556 107)⟩,⟨(R u18 Z1324 18),(R Z5026 u124 124),(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨Z2025,(R Z5515 u90 90),Z2025,Z2025⟩,⟨(R Z2809 u56 56),Z6810,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩⟩,⟨⟨⟨Z158,(R Z3262 u128 128),Z7004,Z158⟩,⟨(R u18 Z898 18),(R Z4410 u124 124),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1573,(R Z5151 u78 78),Z1573,Z1573⟩,⟨(R u107 Z2239 107),(R (R Z5694 u56 56) u120 120),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3493,Z7259,(R (R Z297 u78 78) u86 86)⟩,⟨(R u18 Z1100 18),(R (R Z4765 u78 78) u124 124),(R u18 Z1100 18),(R u18 Z1100 18)⟩,⟨Z1742,(R (R Z5264 u56 56) u120 120),Z1742,Z1742⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5851 u124 124),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z398,Z3656,(R Z7393 u16 16),Z398⟩,⟨Z1203,(R (R Z4918 u78 78) u124 124),Z1203,Z1203⟩,⟨(R u45 Z1899 45),(R Z5430 u86 86),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2614 113),Z6430,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u92 Z607 92),Z3858,Z7701,(R u92 Z607 92)⟩,⟨(R u92 Z1391 92),(R Z5059 u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2058,Z5546,Z2058,Z2058⟩,⟨(R u49 Z2902 49),Z6850,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u113 Z2937 113),Z6857,(R u1 Z7 1)⟩,⟨Z613,Z3863,Z7713,Z613⟩,⟨Z1403,(R Z5065 u78 78),Z1403,Z1403⟩,⟨(R Z2072 u56 56),(R Z5563 u124 124),(R Z2072 u56 56),(R Z2072 u56 56)⟩⟩,⟨⟨Z164,(R u64 Z3283 64),Z7027,Z164⟩,⟨(R u18 (R Z907 u17 17) 18),(R Z4452 u90 90),(R u18 (R Z907 u17 17) 18),(R u18 (R Z907 u17 17) 18)⟩,⟨Z1578,(R Z5157 u78 78),Z1578,Z1578⟩,⟨(R u43 Z2244 43),Z5701,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z308,Z3501,Z7276,Z308⟩,⟨Z1105,(R Z4784 u86 86),Z1105,Z1105⟩,⟨Z1755,Z5270,Z1755,Z1755⟩,⟨Z2474,(R (R Z5859 u56 56) u120 120),Z2474,Z2474⟩⟩,⟨⟨Z403,Z3677,Z7496,Z403⟩,⟨Z1212,Z4931,Z1212,Z1212⟩,⟨(R u109 Z1925 109),(R (R Z5437 u86 86) u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2648,Z6462,Z2648,Z2648⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u43 Z3016 43),Z6906,(R u65 Z28 65)⟩,⟨(R Z694 u16 16),(R Z4062 u86 86),Z7787,(R Z694 u16 16)⟩,⟨Z1477,(R (R Z5091 u78 78) u86 86),Z1477,Z1477⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5595 u90 90) u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z188,Z3352,Z7103,Z188⟩,⟨Z985,(R (R Z4538 u56 56) u120 120),Z985,Z985⟩,⟨Z1596,(R Z5186 u78 78),Z1596,Z1596⟩,⟨(R u45 Z2298 45),(R Z5740 u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z340,Z3559,(R Z7323 u16 16),Z340⟩,⟨Z1154,(R (R Z4822 u56 56) u120 120),Z1154,Z1154⟩,⟨(R u107 Z1818 107),(R (R (R Z5307 u56 56) u120 120) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2506 113),Z6056,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z472,Z3718,Z7533,Z472⟩,⟨(R (R Z1250 u86 86) u120 120),(R (R Z4975 u56 56) u120 120),(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨Z1975,(R Z5459 u86 86),Z1975,Z1975⟩,⟨(R u49 Z2694 49),Z6714,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R u126 (R u109 Z3141 109) 126),Z6950,(R u18 (R u1 Z45 1) 18)⟩,⟨Z772,(R (R (R Z4176 u56 56) u78 78) u120 120),Z772,Z772⟩,⟨Z1504,(R (R Z5115 u78 78) u90 90),Z1504,Z1504⟩,⟨Z2201,(R (R (R Z5634 u56 56) u90 90) u120 120),Z2201,Z2201⟩⟩,⟨⟨(R u65 Z226 65),Z3395,(R Z7181 u16 16),(R u65 Z226 65)⟩,⟨Z1022,(R (R Z4680 u56 56) u120 120),Z1022,Z1022⟩,⟨Z1615,(R Z5217 u86 86),Z1615,Z1615⟩,⟨(R u109 Z2320 109),(R (R Z5775 u56 56) u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z363,Z3595,(R Z7344 u16 16),Z363⟩,⟨Z1176,Z4860,Z1176,Z1176⟩,⟨Z1856,Z5366,Z1856,Z1856⟩,⟨(R u49 Z2524 49),(R Z6248 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u43 Z521 43),Z3764,Z7597,(R u43 Z521 43)⟩,⟨(R Z1301 u90 90),Z5007,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z1993,(R Z5498 u86 86),Z1993,Z1993⟩,⟨(R Z2759 u62 62),(R Z6773 u16 16),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R u126 Z3208 126) u128 128),Z6977,(R u65 Z117 65)⟩,⟨(R Z825 u78 78),(R (R (R Z4356 u56 56) u86 86) u120 120),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1527,(R (R Z5135 u78 78) u124 124),Z1527,Z1527⟩,⟨(R u107 Z2227 107),(R Z5660 u124 124),(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z264,Z3456,Z7229,Z264⟩,⟨(R Z1068 u17 17),(R (R Z4747 u56 56) u120 120),(R Z1068 u17 17),(R Z1068 u17 17)⟩,⟨(R u92 Z1657 92),Z5247,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u109 Z2356 109),(R (R Z5819 u56 56) u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z387,Z3619,(R Z7374 u16 16),Z387⟩,⟨Z1192,(R (R Z4894 u56 56) u120 120),Z1192,Z1192⟩,⟨Z1881,(R (R Z5408 u56 56) u120 120),Z1881,Z1881⟩,⟨(R u49 Z2576 49),Z6350,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z3818,Z7654,(R (R Z588 u16 16) u28 28)⟩,⟨Z1360,Z5042,Z1360,Z1360⟩,⟨Z2043,Z5524,Z2043,Z2043⟩,⟨Z2828,Z6820,Z2828,Z2828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2956,Z6869,(R u1 Z14 1)⟩,⟨(R u45 Z627 45),Z3875,Z7770,(R u45 Z627 45)⟩,⟨(R u92 Z1447 92),(R (R (R Z5069 u56 56) u78 78) u120 120),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨Z2080,(R Z5574 u124 124),Z2080,Z2080⟩⟩,⟨⟨Z172,Z3321,(R Z7056 u16 16),Z172⟩,⟨Z954,(R (R Z4460 u90 90) u124 124),Z954,Z954⟩,⟨Z1582,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1582,Z1582⟩,⟨(R u43 Z2248 43),Z5712,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z320,Z3517,(R Z7308 u16 16),Z320⟩,⟨Z1109,Z4798,Z1109,Z1109⟩,⟨Z1771,(R Z5274 u124 124),Z1771,Z1771⟩,⟨Z2483,(R Z5867 u124 124),Z2483,Z2483⟩⟩,⟨⟨(R u1 Z414 1),Z3683,Z7503,(R u1 Z414 1)⟩,⟨Z1222,Z4936,Z1222,Z1222⟩,⟨Z1943,(R (R Z5442 u86 86) u90 90),Z1943,Z1943⟩,⟨Z2664,Z6572,Z2664,Z2664⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u107 Z3042 107),Z6913,(R u65 Z32 65)⟩,⟨Z724,(R (R Z4108 u56 56) u120 120),Z7792,Z724⟩,⟨Z1489,(R (R (R (R Z5098 u56 56) u78 78) u86 86) u120 120),Z1489,Z1489⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5605 u90 90) u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z192,Z3372,Z7137,Z192⟩,⟨(R u18 Z990 18),Z4552,(R u18 Z990 18),(R u18 Z990 18)⟩,⟨Z1602,Z5194,Z1602,Z1602⟩,⟨(R u45 Z2306 45),Z5746,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z347,Z3564,(R Z7327 u16 16),Z347⟩,⟨Z1158,(R (R Z4835 u90 90) u124 124),Z1158,Z1158⟩,⟨(R u107 Z1830 107),(R Z5327 u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2510 113),Z6134,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z483,Z3733,Z7552,Z483⟩,⟨Z1254,(R Z4984 u90 90),Z1254,Z1254⟩,⟨Z1981,(R (R (R Z5469 u56 56) u86 86) u120 120),Z1981,Z1981⟩,⟨(R u113 Z2713 113),Z6725,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u109 Z3150 109),Z6962,(R u65 Z66 65)⟩,⟨Z776,(R (R Z4240 u56 56) u120 120),Z776,Z776⟩,⟨Z1510,(R (R Z5119 u78 78) u90 90),Z1510,Z1510⟩,⟨Z2205,(R (R Z5640 u90 90) u124 124),Z2205,Z2205⟩⟩,⟨⟨(R u65 Z233 65),Z3417,(R Z7185 u16 16),(R u65 Z233 65)⟩,⟨(R u92 Z1032 92),(R Z4698 u124 124),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1619,(R Z5222 u90 90),Z1619,Z1619⟩,⟨(R u109 Z2324 109),(R Z5780 u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z372,Z3601,(R Z7349 u16 16),Z372⟩,⟨Z1180,Z4867,Z1180,Z1180⟩,⟨Z1863,(R (R Z5378 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u49 Z2528 49),(R Z6260 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3773,Z7601,(R u43 Z531 43)⟩,⟨Z1306,Z5013,Z1306,Z1306⟩,⟨Z1999,(R (R (R (R Z5503 u56 56) u86 86) u120 120) u124 124),Z1999,Z1999⟩,⟨(R (R Z2783 u86 86) u120 120),(R Z6777 u16 16),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u64 Z3213 64),Z6984,(R u65 Z128 65)⟩,⟨(R Z829 u78 78),(R Z4372 u90 90),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1536,(R Z5142 u78 78),Z1536,Z1536⟩,⟨(R u107 Z2232 107),(R (R Z5676 u56 56) u120 120),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z270,Z3463,Z7234,Z270⟩,⟨(R Z1091 u86 86),(R Z4754 u78 78),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R u92 Z1668 92),Z5253,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R (R Z5832 u56 56) u120 120) u124 124),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z391,Z3635,(R Z7380 u16 16),Z391⟩,⟨Z1196,(R Z4904 u78 78),Z1196,Z1196⟩,⟨Z1885,(R (R Z5414 u56 56) u120 120),Z1885,Z1885⟩,⟨(R u49 Z2588 49),Z6402,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u92 Z594 92),Z3825,Z7658,(R u92 Z594 92)⟩,⟨(R Z1382 u28 28),(R (R Z5047 u56 56) u120 120),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2048,Z5531,Z2048,Z2048⟩,⟨Z2833,Z6825,Z2833,Z2833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z2968 u62 62),Z6888,(R u65 Z20 65)⟩,⟨(R u109 Z659 109),Z3885,Z7776,(R u109 Z659 109)⟩,⟨(R (R u92 (R Z1462 u90 90) 92) u124 124),(R Z5078 u78 78),(R (R u92 (R Z1462 u90 90) 92) u124 124),(R (R u92 (R Z1462 u90 90) 92) u124 124)⟩,⟨Z2088,Z5580,Z2088,Z2088⟩⟩,⟨⟨Z178,Z3326,(R Z7064 u16 16),Z178⟩,⟨(R Z960 u17 17),(R (R Z4499 u56 56) u120 120),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1586,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1586,Z1586⟩,⟨(R u43 Z2252 43),(R Z5722 u124 124),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z329,Z3524,(R Z7313 u16 16),Z329⟩,⟨(R u18 Z1113 18),(R Z4808 u86 86),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨Z1778,(R (R Z5294 u56 56) u120 120),Z1778,Z1778⟩,⟨(R u49 Z2490 49),Z5978,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z443 65),Z3691,Z7513,(R u65 Z443 65)⟩,⟨(R Z1226 u56 56),Z4951,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1964,(R Z5447 u86 86),Z1964,Z1964⟩,⟨(R Z2678 u124 124),Z6585,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 Z3057 64),(R Z6920 u16 16),(R u1 Z37 1)⟩,⟨(R Z749 u16 16),Z4120,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1495,(R Z5103 u78 78),Z1495,Z1495⟩,⟨Z2176,(R (R (R Z5613 u56 56) u90 90) u120 120),Z2176,Z2176⟩⟩,⟨⟨(R u1 Z200 1),Z3380,Z7141,(R u1 Z200 1)⟩,⟨Z996,(R (R Z4576 u56 56) u120 120),Z996,Z996⟩,⟨Z1607,Z5201,Z1607,Z1607⟩,⟨(R u45 Z2311 45),(R (R Z5757 u56 56) u120 120),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z351,Z3572,(R Z7332 u16 16),Z351⟩,⟨Z1162,Z4843,Z1162,Z1162⟩,⟨Z1840,Z5339,Z1840,Z1840⟩,⟨(R u113 Z2514 113),Z6182,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z3741,Z7572,(R (R Z506 u78 78) u90 90)⟩,⟨(R Z1275 u17 17),(R Z4990 u90 90),(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z1985,(R Z5480 u86 86),Z1985,Z1985⟩,⟨(R u113 Z2720 113),(R Z6748 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨Z88,(R u126 Z3193 126),Z6966,Z88⟩,⟨Z811,(R (R Z4320 u86 86) u90 90),Z811,Z811⟩,⟨Z1516,(R (R (R Z5124 u78 78) u90 90) u124 124),Z1516,Z1516⟩,⟨(R u43 Z2213 43),(R Z5646 u90 90),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z249,Z3434,Z7207,Z249⟩,⟨(R Z1038 u82 82),(R (R (R Z4711 u56 56) u120 120) u124 124),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1627,(R (R Z5231 u56 56) u120 120),Z1627,Z1627⟩,⟨(R u109 Z2328 109),(R (R Z5798 u56 56) u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z378 u16 16),Z3609,(R Z7363 u16 16),(R Z378 u16 16)⟩,⟨Z1184,(R Z4873 u124 124),Z1184,Z1184⟩,⟨Z1870,(R (R Z5386 u56 56) u120 120),Z1870,Z1870⟩,⟨(R u49 (R u18 Z2532 18) 49),(R Z6272 u16 16),(R u49 (R u18 Z2532 18) 49),(R u49 (R u18 Z2532 18) 49)⟩⟩,⟨⟨(R u107 Z547 107),Z3795,Z7619,(R u107 Z547 107)⟩,⟨(R u18 Z1315 18),Z5023,(R u18 Z1315 18),(R u18 Z1315 18)⟩,⟨Z2018,(R Z5510 u90 90),Z2018,Z2018⟩,⟨Z2804,Z6801,Z2804,Z2804⟩⟩⟩,⟨⟨⟨Z146,(R Z3258 u128 128),Z7001,Z146⟩,⟨(R u18 Z894 18),Z4404,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u126 Z1549 126),(R Z5148 u78 78),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u107 Z2236 107),(R (R Z5689 u56 56) u120 120),(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3488,Z7242,(R (R Z294 u78 78) u86 86)⟩,⟨Z1097,(R Z4758 u78 78),Z1097,Z1097⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5258,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5844 u124 124),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z395,Z3652,(R Z7388 u16 16),Z395⟩,⟨Z1200,(R Z4913 u78 78),Z1200,Z1200⟩,⟨Z1889,(R Z5423 u86 86),Z1889,Z1889⟩,⟨(R u113 Z2605 113),Z6416,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z602,Z3848,Z7697,Z602⟩,⟨(R u92 Z1388 92),(R (R Z5053 u56 56) u120 120),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2053,(R Z5539 u124 124),Z2053,Z2053⟩,⟨(R Z2837 u120 120),Z6834,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z2996 u90 90) u124 124),Z6897,(R u65 Z24 65)⟩,⟨(R Z665 u78 78),(R (R Z4034 u56 56) u120 120),Z7782,(R Z665 u78 78)⟩,⟨Z1466,(R (R Z5085 u78 78) u124 124),Z1466,Z1466⟩,⟨(R Z2098 u120 120),(R Z5587 u90 90),(R Z2098 u120 120),(R Z2098 u120 120)⟩⟩,⟨⟨Z184,Z3337,Z7095,Z184⟩,⟨Z969,Z4510,Z969,Z969⟩,⟨Z1590,(R (R Z5180 u78 78) u124 124),Z1590,Z1590⟩,⟨(R u107 Z2273 107),(R (R Z5734 u56 56) u120 120),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z333,Z3547,(R Z7317 u16 16),Z333⟩,⟨Z1150,Z4816,Z1150,Z1150⟩,⟨Z1782,Z5302,Z1782,Z1782⟩,⟨(R u49 Z2495 49),Z6006,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z459,Z3712,Z7518,Z459⟩,⟨Z1235,(R Z4965 u86 86),Z1235,Z1235⟩,⟨Z1969,(R (R Z5451 u86 86) u124 124),Z1969,Z1969⟩,⟨(R u49 Z2682 49),Z6590,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R u45 Z3121 45),(R Z6928 u16 16),(R u18 (R u1 Z41 1) 18)⟩,⟨Z758,(R (R Z4140 u78 78) u90 90),Z758,Z758⟩,⟨Z1499,(R Z5110 u78 78),Z1499,Z1499⟩,⟨Z2195,(R (R Z5622 u90 90) u124 124),Z2195,Z2195⟩⟩,⟨⟨(R u1 Z213 1),Z3388,(R Z7176 u16 16),(R u1 Z213 1)⟩,⟨(R u18 Z1005 18),(R (R Z4636 u56 56) u120 120),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨Z1611,(R (R Z5209 u86 86) u90 90),Z1611,Z1611⟩,⟨(R u109 Z2315 109),Z5769,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z356,Z3579,(R Z7338 u16 16),Z356⟩,⟨Z1166,Z4849,Z1166,Z1166⟩,⟨Z1849,(R (R Z5349 u90 90) u124 124),Z1849,Z1849⟩,⟨(R u113 Z2518 113),(R Z6241 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z3760,Z7579,(R (R Z511 u78 78) u90 90)⟩,⟨(R Z1280 u17 17),Z5001,(R Z1280 u17 17),(R Z1280 u17 17)⟩,⟨Z1989,(R (R (R Z5490 u56 56) u86 86) u120 120),Z1989,Z1989⟩,⟨Z2734,(R Z6766 u16 16),Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u126 Z3204 126),Z6971,(R u1 Z101 1)⟩,⟨Z821,(R Z4348 u86 86),Z821,Z821⟩,⟨Z1521,(R Z5130 u78 78),Z1521,Z1521⟩,⟨(R u43 Z2223 43),Z5654,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z258,Z3451,Z7218,Z258⟩,⟨(R Z1063 u17 17),(R (R Z4720 u56 56) u120 120),(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨(R u92 Z1652 92),(R Z5237 u90 90),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u45 Z2333 45),(R Z5808 u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z382,Z3615,(R Z7367 u16 16),Z382⟩,⟨Z1188,(R Z4880 u124 124),Z1188,Z1188⟩,⟨Z1877,(R Z5394 u124 124),Z1877,Z1877⟩,⟨(R u113 Z2553 113),(R Z6281 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3811,Z7639,(R u107 Z557 107)⟩,⟨(R u18 Z1325 18),Z5028,(R u18 Z1325 18),(R u18 Z1325 18)⟩,⟨Z2028,(R Z5516 u90 90),Z2028,Z2028⟩,⟨(R Z2810 u56 56),Z6812,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩⟩,⟨⟨⟨Z159,Z3263,Z7005,Z159⟩,⟨(R u18 Z899 18),(R Z4412 u124 124),(R u18 Z899 18),(R u18 Z899 18)⟩,⟨Z1574,(R Z5152 u78 78),Z1574,Z1574⟩,⟨(R u107 Z2240 107),(R Z5695 u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3495,Z7260,(R (R Z298 u78 78) u86 86)⟩,⟨(R u18 Z1101 18),(R Z4767 u78 78),(R u18 Z1101 18),(R u18 Z1101 18)⟩,⟨Z1746,(R Z5265 u124 124),Z1746,Z1746⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5853 u56 56) u120 120),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z399,Z3671,Z7489,Z399⟩,⟨Z1204,Z4923,Z1204,Z1204⟩,⟨(R u45 Z1904 45),(R (R Z5431 u86 86) u90 90),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2616 113),Z6434,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u92 Z608 92),Z3859,Z7703,(R u92 Z608 92)⟩,⟨(R u92 Z1392 92),(R (R Z5060 u78 78) u90 90),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2060,(R (R Z5547 u56 56) u120 120),Z2060,Z2060⟩,⟨(R u113 Z2921 113),Z6851,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40985 ok40985)
