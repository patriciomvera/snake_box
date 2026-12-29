import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s27236 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 217375) (lf 3589) (lf 3589)) (node (lf 5513169417) (lf 21231599646) (lf 5513169417) (lf 5513169417)) (node (lf 5912387943877872708) (lf 34418283562) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 61197991) (lf 8315216432485414) (lf 61197991) (lf 61197991))) (node (node (lf 27017945737) (lf 218465) (lf 27017945737) (lf 27017945737)) (node (lf 16243074880676) (lf 23116955692) (lf 16243074880676) (lf 16243074880676)) (node (lf 8389164252632262) (lf 6626362533106696) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 32408717997) (lf 16241715602480) (lf 32408717997) (lf 32408717997))) (node (node (lf 28089589385) (lf 17480963652648) (lf 28089589385) (lf 28089589385)) (node (lf 5516420680164066322) (lf 14595931543616) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 45639) (lf 16240641856524) (lf 45639) (lf 45639)) (node (lf 17624595028200) (lf 17620153180222) (lf 17624595028200) (lf 17624595028200))) (node (node (lf 15281266963606) (lf 11564230922256) (lf 15281266963606) (lf 15281266963606)) (node (lf 66157228) (lf 15972884860936) (lf 66157228) (lf 66157228)) (node (lf 64093) (lf 6626364143719444) (lf 64093) (lf 64093)) (lf 13378667731269692))) (node (node (node (lf 68101) (lf 216367) (lf 68101) (lf 68101)) (node (lf 44386953) (lf 21237907486) (lf 44386953) (lf 44386953)) (node (lf 8177095005538440) (lf 14526165583932) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 6489412817325690920) (lf 8316453383075878) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 11803147) (lf 211313) (lf 11803147) (lf 11803147)) (node (lf 8468059663) (lf 7473266470984750) (lf 8468059663) (lf 8468059663)) (node (lf 13040392777) (lf 8316449356544008) (lf 13040392777) (lf 13040392777)) (node (lf 17075330607) (lf 15970863194160) (lf 17075330607) (lf 17075330607))) (node (node (lf 11422413333) (lf 27423184960) (lf 11422413333) (lf 11422413333)) (node (lf 10915271640894486) (lf 34124382272) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 102039) (lf 16241715602444) (lf 102039) (lf 102039)) (node (lf 16808995381) (lf 17623916009552) (lf 16808995381) (lf 16808995381))) (node (node (lf 49689) (lf 17336668028944) (lf 49689) (lf 49689)) (node (lf 66944671) (lf 28369779724) (lf 66944671) (lf 66944671)) (node (lf 58983) (lf 8316588406111252) (lf 58983) (lf 58983)) (lf 34019326653))) (node (node (node (lf 51726981) (lf 222127) (lf 51726981) (lf 51726981)) (node (lf 45962891) (lf 16515252387880) (lf 45962891) (lf 45962891)) (node (lf 14651005453) (lf 16798749354088) (lf 14651005453) (lf 14651005453)) (node (lf 120427) (lf 13491852304426) (lf 120427) (lf 120427))) (node (node (lf 27821153927) (lf 213919) (lf 27821153927) (lf 27821153927)) (node (lf 32128196239) (lf 34124365876) (lf 32128196239) (lf 32128196239)) (node (lf 32401366729) (lf 11289867855884) (lf 32401366729) (lf 32401366729)) (node (lf 32138698415) (lf 8599304362041394) (lf 32138698415) (lf 32138698415))) (node (node (lf 40185479) (lf 34142485568) (lf 40185479) (lf 40185479)) (node (lf 93336) (lf 14595934693452) (lf 93336) (lf 93336)) (node (lf 29180924056) (lf 34411153420) (lf 29180924056) (lf 29180924056)) (lf 33353271)) (node (node (lf 84517) (lf 8882973800718352) (lf 84517) (lf 84517)) (node (lf 5840188786643076100) (lf 15346766466084) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 117349) (lf 11704335356964) (lf 117349) (lf 117349)) (lf 9024756340350174))) (node (node (node (lf 4757210232804084740) (lf 201041) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 14642600485) (lf 16515789252652) (lf 14642600485) (lf 14642600485)) (node (lf 16247379040964) (lf 16373517916168) (lf 16247379040964) (lf 16247379040964)) (node (lf 16806894157) (lf 8175853869497386) (lf 16806894157) (lf 16806894157))) (node (node (lf 6581132813) (lf 13423691717656) (lf 6581132813) (lf 6581132813)) (node (lf 6588486161) (lf 24452825142) (lf 6588486161) (lf 6588486161)) (node (lf 108179) (lf 16377276024844) (lf 108179) (lf 108179)) (node (lf 15195218481) (lf 8317006091683900) (lf 15195218481) (lf 15195218481))) (node (node (lf 15899) (lf 33865660512) (lf 15899) (lf 15899)) (node (lf 13081980261530) (lf 8953351672225876) (lf 13081980261530) (lf 13081980261530)) (node (lf 128723) (lf 8386131711779854) (lf 128723) (lf 128723)) (lf 32831083)) (node (node (lf 5299825683971458054) (lf 8455815409192990) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 20746823) (lf 16246160021542) (lf 20746823) (lf 20746823)) (node (lf 62245573) (lf 8175715625236516) (lf 62245573) (lf 62245573)) (lf 200969)))) (node (node (node (node (lf 71301) (lf 207141) (lf 71301) (lf 71301)) (node (lf 14103629321) (lf 17475986554910) (lf 14103629321) (lf 14103629321)) (node (lf 28104298181) (lf 31197024304) (lf 28104298181) (lf 28104298181)) (node (lf 64868007) (lf 12941557522470) (lf 64868007) (lf 64868007))) (node (node (lf 7047339141565572) (lf 202083) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 8468586027) (lf 17340694554670) (lf 8468586027) (lf 8468586027)) (node (lf 8389164117101710) (lf 17615038731272) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 34019330765) (lf 13081949796400) (lf 34019330765) (lf 34019330765))) (node (node (lf 54600334) (lf 26217594924) (lf 54600334) (lf 54600334)) (node (lf 16654588003474) (lf 27674057792) (lf 16654588003474) (lf 16654588003474)) (node (lf 6165082517612825622) (lf 23903887372) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 17624594501840) (lf 17623911290942) (lf 17624594501840) (lf 17624594501840))) (node (node (lf 15897) (lf 11976541494288) (lf 15897) (lf 15897)) (node (lf 8740691487) (lf 28358748172) (lf 8740691487) (lf 8740691487)) (node (lf 49759) (lf 12251944214548) (lf 49759) (lf 49759)) (lf 34023009005))) (node (node (node (lf 18092549) (lf 207153) (lf 18092549) (lf 18092549)) (node (lf 15965644998792) (lf 17338547105822) (lf 15965644998792) (lf 15965644998792)) (node (lf 104011) (lf 16246165788732) (lf 104011) (lf 104011)) (node (lf 32407670441) (lf 17618536269862) (lf 32407670441) (lf 32407670441))) (node (node (lf 20208141) (lf 219505) (lf 20208141) (lf 20208141)) (node (lf 14914706959) (lf 8881053681887278) (lf 14914706959) (lf 14914706959)) (node (lf 13040392721) (lf 8176261622958088) (lf 13040392721) (lf 13040392721)) (node (lf 32409245391) (lf 16248963387440) (lf 32409245391) (lf 32409245391))) (node (node (lf 20440228996) (lf 28505319488) (lf 20440228996) (lf 20440228996)) (node (lf 48064151) (lf 34124394560) (lf 48064151) (lf 48064151)) (node (lf 25473621) (lf 14318905096204) (lf 25473621) (lf 25473621)) (node (lf 34021427925) (lf 17623922301032) (lf 34021427925) (lf 34021427925))) (node (node (lf 17052177) (lf 8458012553416720) (lf 17052177) (lf 17052177)) (node (lf 34275679903) (lf 31193878540) (lf 34275679903) (lf 34275679903)) (node (lf 124645) (lf 8599300335509524) (lf 124645) (lf 124645)) (lf 9024618898766012))) (node (node (node (lf 10231303) (lf 206149) (lf 10231303) (lf 10231303)) (node (lf 6588487205) (lf 7473128226723880) (lf 6588487205) (lf 6588487205)) (node (lf 5984586550283110412) (lf 34421712492) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 62773995) (lf 16790399770666) (lf 62773995) (lf 62773995))) (node (node (lf 23529856651) (lf 211867) (lf 23529856651) (lf 23529856651)) (node (lf 16380782793870) (lf 27674057780) (lf 16380782793870) (lf 16380782793870)) (node (lf 28105347729) (lf 13488899500044) (lf 28105347729) (lf 28105347729)) (node (lf 8460704723606702) (lf 8600953629495346) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 41758343) (lf 26894712904) (lf 41758343) (lf 41758343)) (node (lf 50166443) (lf 14596203128910) (lf 50166443) (lf 50166443)) (node (lf 63059) (lf 34414305292) (lf 63059) (lf 63059)) (lf 66973367)) (node (node (lf 23264053893) (lf 11840164747288) (lf 23264053893) (lf 23264053893)) (node (lf 30789702341) (lf 14525085546532) (lf 30789702341) (lf 30789702341)) (node (lf 27576869) (lf 17615046071332) (lf 27576869) (lf 27576869)) (lf 8989227831901374))) (node (node (node (lf 20573393543) (lf 214357) (lf 20573393543) (lf 20573393543)) (node (lf 8199096845) (lf 14041878659116) (lf 8199096845) (lf 8199096845)) (node (lf 6020121941324106766) (lf 17611280620552) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 6561611630829422636) (lf 17618537318442) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 12853775) (lf 17480959458328) (lf 12853775) (lf 12853775)) (node (lf 15179471377) (lf 7191380249055286) (lf 15179471377) (lf 15179471377)) (node (lf 6128138514200037396) (lf 22292745228) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 12955629020815408) (lf 8388199470112828) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 79507) (lf 17349571573872) (lf 79507) (lf 79507)) (node (lf 17205148865690) (lf 17349552959600) (lf 17205148865690) (lf 17205148865690)) (node (lf 128667) (lf 17618529978382) (lf 128667) (lf 128667)) (lf 66451187)) (node (node (lf 31052354215) (lf 11978412153886) (lf 31052354215) (lf 31052354215)) (node (lf 60658375) (lf 29975142442) (lf 60658375) (lf 60658375)) (node (lf 60132005) (lf 17618535745572) (lf 60132005) (lf 60132005)) (lf 198925)))) (node (node (node (node (lf 71303) (lf 202023) (lf 71303) (lf 71303)) (node (lf 14105727497) (lf 8950595645378590) (lf 14105727497) (lf 14105727497)) (node (lf 28104297097) (lf 67216944) (lf 28104297097) (lf 28104297097)) (node (lf 16270021223) (lf 16789862899750) (lf 16270021223) (lf 16270021223))) (node (node (lf 11278859) (lf 201065) (lf 11278859) (lf 11278859)) (node (lf 6589009423) (lf 14179586572334) (lf 6589009423) (lf 6589009423)) (node (lf 15187877453) (lf 16236078456840) (lf 15187877453) (lf 15187877453)) (node (lf 8882986311862476) (lf 16243057784880) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 13381139) (lf 26218119214) (lf 13381139) (lf 13381139)) (node (lf 15717393957) (lf 28479367232) (lf 15717393957) (lf 15717393957)) (node (lf 126681) (lf 27938283532) (lf 126681) (lf 126681)) (node (lf 65923827) (lf 17623375990852) (lf 65923827) (lf 65923827))) (node (node (lf 8139281) (lf 12526288923664) (lf 8139281) (lf 8139281)) (node (lf 17062194735) (lf 29974088716) (lf 17062194735) (lf 17062194735)) (node (lf 114383) (lf 16787446980628) (lf 114383) (lf 114383)) (lf 34560404189))) (node (node (node (lf 9710085) (lf 220469) (lf 9710085) (lf 9710085)) (node (lf 10492233332577826) (lf 7259960408300584) (lf 10492233332577826) (lf 10492233332577826)) (node (lf 61709003) (lf 34409070140) (lf 61709003) (lf 61709003)) (node (lf 31332864681) (lf 17623368126502) (lf 31332864681) (lf 31332864681))) (node (node (lf 10615537167) (lf 214393) (lf 10615537167) (lf 10615537167)) (node (lf 23533014671) (lf 17340694589486) (lf 23533014671) (lf 23533014671)) (node (lf 15187874321) (lf 8601222870259720) (lf 15187874321) (lf 15187874321)) (node (lf 32409243311) (lf 34421659696) (lf 32409243311) (lf 32409243311))) (node (node (lf 28493292676) (lf 51167296) (lf 28493292676) (lf 28493292676)) (node (lf 48058007) (lf 8880507415730248) (lf 48058007) (lf 48058007)) (node (lf 25473609) (lf 16792815695884) (lf 25473609) (lf 25473609)) (node (lf 32946899156) (lf 17624191786092) (lf 32946899156) (lf 32946899156))) (node (node (lf 18979) (lf 14175564766224) (lf 18979) (lf 18979)) (node (lf 21998972991536) (lf 67216908) (lf 21998972991536) (lf 21998972991536)) (node (lf 118467) (lf 8601224480872468) (lf 118467) (lf 118467)) (lf 17076903487))) (node (node (node (lf 39657095) (lf 211277) (lf 39657095) (lf 39657095)) (node (lf 8199099941) (lf 8458840408369192) (lf 8199099941) (lf 8199099941)) (node (lf 31864494789) (lf 34423815796) (lf 31864494789) (lf 31864494789)) (node (lf 65920747) (lf 8315766725174314) (lf 65920747) (lf 65920747))) (node (node (lf 27829026447) (lf 219519) (lf 27829026447) (lf 27829026447)) (node (lf 6589012497) (lf 31506484) (lf 6589012497) (lf 6589012497)) (node (lf 16520780028048) (lf 11704333781004) (lf 16520780028048) (lf 16520780028048)) (node (lf 123505) (lf 17624176581682) (lf 123505) (lf 123505))) (node (node (lf 6564361) (lf 27431583820) (lf 6564361) (lf 6564361)) (node (lf 49637019) (lf 27680358478) (lf 49637019) (lf 49637019)) (node (lf 113363) (lf 34420609036) (lf 113363) (lf 113363)) (lf 25854794590312)) (node (node (lf 8033879178167428) (lf 20426293272) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 30791801541) (lf 16246159497252) (lf 30791801541) (lf 30791801541)) (node (lf 30722629) (lf 15964957597732) (lf 30722629) (lf 30722629)) (lf 34560669936))) (node (node (node (lf 27017941639) (lf 213335) (lf 27017941639) (lf 27017941639)) (node (lf 25412589221) (lf 16515789258796) (lf 25412589221) (lf 25412589221)) (node (lf 32132931275) (lf 11288260397064) (lf 32132931275) (lf 32132931275)) (node (lf 34020383467) (lf 8600952555753514) (lf 34020383467) (lf 34020383467))) (node (node (lf 10876099081) (lf 26213908510) (lf 10876099081) (lf 10876099081)) (node (lf 15183667729) (lf 14045636759616) (lf 15183667729) (lf 15183667729)) (node (lf 32940337813) (lf 16789862894604) (lf 32940337813) (lf 32940337813)) (node (lf 32409246417) (lf 17623373893692) (lf 32409246417) (lf 32409246417))) (node (node (lf 31245) (lf 10464712994832) (lf 31245) (lf 31245)) (node (lf 16794286645) (lf 14521856968712) (lf 16794286645) (lf 16794286645)) (node (lf 25475661) (lf 11289871009812) (lf 25475661) (lf 25475661)) (lf 66975467)) (node (node (lf 31052353159) (lf 21231593502) (lf 31052353159) (lf 31052353159)) (node (lf 60657287) (lf 14525355555882) (lf 60657287) (lf 60657287)) (node (lf 27577927) (lf 8319476771639332) (lf 27577927) (lf 27577927)) (lf 208141)))) (node (node (node (node (lf 75403) (lf 197931) (lf 75403) (lf 75403)) (node (lf 31317118629) (lf 14589760677918) (lf 31317118629) (lf 31317118629)) (node (lf 31327621769) (lf 15972895871026) (lf 31327621769) (lf 31327621769)) (node (lf 15194165801) (lf 8386134933005350) (lf 15194165801) (lf 15194165801))) (node (node (lf 53288587) (lf 200045) (lf 53288587) (lf 53288587)) (node (lf 14911036943) (lf 23385374766) (lf 14911036943) (lf 14911036943)) (node (lf 10892382737) (lf 17616112477192) (lf 10892382737) (lf 10892382737)) (node (lf 8882779749193900) (lf 34409577520) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 7400970914441363) (lf 51167284) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 10844766129637396) (lf 17483234322496) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 108183) (lf 32779558924) (lf 108183) (lf 108183)) (node (lf 8813030826419378) (lf 17624986609732) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 25443857) (lf 14587878473744) (lf 25443857) (lf 25443857)) (node (lf 50163359) (lf 58482700) (lf 50163359) (lf 50163359)) (node (lf 12391577405141072) (lf 17616115622932) (lf 12391577405141072) (lf 12391577405141072)) (lf 34560391869))) (node (node (node (lf 43324037) (lf 211265) (lf 43324037) (lf 43324037)) (node (lf 23533541003) (lf 13766462832680) (lf 23533541003) (lf 23533541003)) (node (lf 8247326714725514) (lf 16795923703876) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 8460291869348008) (lf 8601364335746086) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 23526186635) (lf 199555) (lf 23526186635) (lf 23526186635)) (node (lf 32123999887) (lf 28476211252) (lf 32123999887) (lf 32123999887)) (node (lf 6056785156821258256) (lf 19071507468) (lf 6056785156821258256) (lf 6056785156821258256)) (node (lf 34288293583) (lf 8316592432643122) (lf 34288293583) (lf 34288293583))) (node (node (lf 14430743) (lf 51179584) (lf 14430743) (lf 14430743)) (node (lf 8668436843023510) (lf 16519547371592) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 31765017) (lf 14319978842124) (lf 31765017) (lf 31765017)) (lf 33354359)) (node (node (lf 84643) (lf 19358859280) (lf 84643) (lf 84643)) (node (lf 104131) (lf 28358762516) (lf 104131) (lf 104131)) (node (lf 120483) (lf 7329778860313636) (lf 120483) (lf 120483)) (lf 13449173378055230))) (node (node (node (lf 52252295) (lf 210255) (lf 52252295) (lf 52252295)) (node (lf 14645746219) (lf 8953345766645800) (lf 14645746219) (lf 14645746219)) (node (lf 15146256012484) (lf 12937530972168) (lf 15146256012484) (lf 15146256012484)) (node (lf 8812479994762410) (lf 8316453919946794) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 7259959083209862) (lf 19352536592) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 15179472425) (lf 17349552955444) (lf 15179472425) (lf 15179472425)) (node (lf 43603) (lf 13491046991884) (lf 43603) (lf 43603)) (node (lf 15195755057) (lf 8316593774820412) (lf 15195755057) (lf 15195755057))) (node (node (lf 29165431433) (lf 16521179750484) (lf 29165431433) (lf 29165431433)) (node (lf 50157211) (lf 17345794850900) (lf 50157211) (lf 50157211)) (node (lf 114379) (lf 34423760908) (lf 114379) (lf 114379)) (lf 25854794059864)) (node (node (lf 7394316839) (lf 20432601112) (lf 7394316839) (lf 7394316839)) (node (lf 8036082504795268) (lf 34418280484) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 64344805) (lf 7330603494040612) (lf 64344805) (lf 64344805)) (lf 206083))) (node (node (node (lf 27015844485) (lf 211297) (lf 27015844485) (lf 27015844485)) (node (lf 25278370980) (lf 7191378906877996) (lf 25278370980) (lf 25278370980)) (node (lf 32132404935) (lf 11425699351560) (lf 32132404935) (lf 32132404935)) (node (lf 34019333805) (lf 17624174484522) (lf 34019333805) (lf 34019333805))) (node (node (lf 12853769) (lf 26213924894) (lf 12853769) (lf 12853769)) (node (lf 5480322201191733264) (lf 16519547359296) (lf 5480322201191733264) (lf 5480322201191733264)) (node (lf 7755433910044820) (lf 12942094390284) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 34557254377) (lf 17624179203132) (lf 34557254377) (lf 34557254377))) (node (node (lf 16530959) (lf 10877029858320) (lf 16530959) (lf 16530959)) (node (lf 16793233965) (lf 29966229512) (lf 16793233965) (lf 16793233965)) (node (lf 32815701) (lf 17614236567572) (lf 32815701) (lf 32815701)) (lf 129661)) (node (node (lf 8104935117636742) (lf 13765120655390) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 14114132549) (lf 16246161070122) (lf 14114132549) (lf 14114132549)) (node (lf 27037223) (lf 17624172911652) (lf 27037223) (lf 27037223)) (lf 212253))))) (node (node (node (node (node (lf 5639) (lf 198949) (lf 5639) (lf 5639)) (node (lf 14103629349) (lf 16513910210590) (lf 14103629349) (lf 14103629349)) (node (lf 5911824443228325896) (lf 28369254448) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 64872167) (lf 8596691411293222) (lf 64872167) (lf 64872167))) (node (node (lf 27022140041) (lf 220075) (lf 27022140041) (lf 27022140041)) (node (lf 31724755620) (lf 17340426141740) (lf 31724755620) (lf 31724755620)) (node (lf 7825252091006094) (lf 8174474916549640) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 34020383437) (lf 16379155080240) (lf 34020383437) (lf 34020383437))) (node (node (lf 38083720) (lf 23128211500) (lf 38083720) (lf 38083720)) (node (lf 48064147) (lf 27405621312) (lf 48064147) (lf 48064147)) (node (lf 61017) (lf 16378081334284) (lf 61017) (lf 61017)) (node (lf 16593399697616) (lf 8319480261300286) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 15281266963598) (lf 11839094151184) (lf 15281266963598) (lf 15281266963598)) (node (lf 97855) (lf 16795907975176) (lf 97855) (lf 97855)) (node (lf 58043085) (lf 7330051590738964) (lf 58043085) (lf 58043085)) (lf 13378666925963324))) (node (node (node (lf 3412485) (lf 198961) (lf 3412485) (lf 3412485)) (node (lf 61166245) (lf 17338547093534) (lf 61166245) (lf 61166245)) (node (lf 8177644761352328) (lf 15350799304764) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 6489413298765205544) (lf 17617462523942) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 11805197) (lf 215409) (lf 11805197) (lf 11805197)) (node (lf 14914706987) (lf 14591908161582) (lf 14914706987) (lf 14914706987)) (node (lf 15187876425) (lf 17617454659592) (lf 15187876425) (lf 15187876425)) (node (lf 15195741743) (lf 16245742149680) (lf 15195741743) (lf 15195741743))) (node (node (lf 22309397) (lf 27431573568) (lf 22309397) (lf 22309397)) (node (lf 10915272581729302) (lf 32243769408) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 126615) (lf 16379155080204) (lf 126615) (lf 126615)) (node (lf 16271059509) (lf 17624184446032) (lf 16271059509) (lf 16271059509))) (node (node (lf 33297) (lf 17474107506704) (lf 33297) (lf 33297)) (node (lf 25683648159) (lf 29980392460) (lf 25683648159) (lf 25683648159)) (node (lf 6381115388755739682) (lf 17617726241812) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 9024618900871388))) (node (node (node (lf 13491068014725) (lf 198981) (lf 13491068014725) (lf 13491068014725)) (node (lf 61693611) (lf 22580068392) (lf 61693611) (lf 61693611)) (node (lf 14649952781) (lf 34420663912) (lf 14649952781) (lf 14649952781)) (node (lf 29153899) (lf 14316489170986) (lf 29153899) (lf 29153899))) (node (node (lf 23529857679) (lf 215421) (lf 23529857679) (lf 23529857679)) (node (lf 13080233331854) (lf 26868748340) (lf 13080233331854) (lf 13080233331854)) (node (lf 28105872017) (lf 11702186289164) (lf 28105872017) (lf 28105872017)) (node (lf 34288279215) (lf 17620150034482) (lf 34288279215) (lf 34288279215))) (node (node (lf 48050839) (lf 14045667956808) (lf 48050839) (lf 48050839)) (node (lf 47796376) (lf 16520084242508) (lf 47796376) (lf 47796376)) (node (lf 47691) (lf 15970863194124) (lf 47691) (lf 47691)) (lf 66973427)) (node (node (lf 7125357093) (lf 10878095211544) (lf 7125357093) (lf 7125357093)) (node (lf 5840189336398889988) (lf 14522669618212) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 28627557) (lf 6626366291203108) (lf 28627557) (lf 28627557)) (lf 9024756340341950))) (node (node (node (lf 4758337232222555140) (lf 206161) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 8200149517) (lf 23116933164) (lf 8200149517) (lf 8200149517)) (node (lf 106063) (lf 34395396104) (lf 106063) (lf 106063)) (node (lf 16806894125) (lf 17617732009002) (lf 16806894125) (lf 16806894125))) (node (node (lf 10876100109) (lf 26212335640) (lf 10876100109) (lf 10876100109)) (node (lf 15179471401) (lf 24459116598) (lf 15179471401) (lf 15179471401)) (node (lf 109141) (lf 16789594458124) (lf 109141) (lf 109141)) (node (lf 15194169905) (lf 17618542037052) (lf 15194169905) (lf 15194169905))) (node (node (lf 41760403) (lf 33874049120) (lf 41760403) (lf 41760403)) (node (lf 17205419926698) (lf 32243769440) (lf 17205419926698) (lf 17205419926698)) (node (lf 108187) (lf 8316450161850382) (lf 108187) (lf 108187)) (lf 33355379)) (node (node (lf 24607806119) (lf 11566109970462) (lf 24607806119) (lf 24607806119)) (node (lf 27038279) (lf 16247770634278) (lf 27038279) (lf 27038279)) (node (lf 62245541) (lf 8316453114640420) (lf 62245541) (lf 62245541)) (lf 201993)))) (node (node (node (node (lf 75397) (lf 208165) (lf 75397) (lf 75397)) (node (lf 6587435529) (lf 13765126950942) (lf 6587435529) (lf 6587435529)) (node (lf 27030030985) (lf 31730751536) (lf 27030030985) (lf 27030030985)) (node (lf 60657319) (lf 14315952300070) (lf 60657319) (lf 60657319))) (node (node (lf 7048438653193348) (lf 207203) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 6589011471) (lf 12530323844142) (lf 6589011471) (lf 6589011471)) (node (lf 107089) (lf 12937530990600) (lf 107089) (lf 107089)) (node (lf 34019330733) (lf 13494268229680) (lf 34019330733) (lf 34019330733))) (node (node (lf 27955371144) (lf 23396646958) (lf 27955371144) (lf 27955371144)) (node (lf 8201201173) (lf 16520352668736) (lf 8201201173) (lf 8201201173)) (node (lf 111315) (lf 25248686092) (lf 111315) (lf 111315)) (node (lf 124531) (lf 17624179727422) (lf 124531) (lf 124531))) (node (node (lf 15889) (lf 19344156688) (lf 15889) (lf 15889)) (node (lf 17062723119) (lf 28362950668) (lf 17062723119) (lf 17062723119)) (node (lf 48719) (lf 12939141603348) (lf 48719) (lf 48719)) (lf 34023008957))) (node (node (node (lf 5511685) (lf 197939) (lf 5511685) (lf 5511685)) (node (lf 87595) (lf 11842315376680) (lf 87595) (lf 87595)) (node (lf 20748875) (lf 16247776401468) (lf 20748875) (lf 20748875)) (node (lf 31333388969) (lf 8177090283216934) (lf 31333388969) (lf 31333388969))) (node (node (lf 4830535838627795972) (lf 203659) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 5444222897855681550) (lf 8951422426589230) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 15187876369) (lf 17618528405512) (lf 15187876369) (lf 15187876369)) (node (lf 32409245359) (lf 16798721298480) (lf 32409245359) (lf 32409245359))) (node (node (lf 14588969297028) (lf 25198627) (lf 14588969297028) (lf 14588969297028)) (node (lf 64843443) (lf 7262026287585352) (lf 64843443) (lf 64843443)) (node (lf 23374409) (lf 15968178829324) (lf 23374409) (lf 23374409)) (node (lf 17350255036628) (lf 8601373194116200) (lf 17350255036628) (lf 17350255036628))) (node (node (lf 25440785) (lf 7262018771392528) (lf 25440785) (lf 25440785)) (node (lf 17480430476446) (lf 31197024268) (lf 17480430476446) (lf 17480430476446)) (node (lf 117443) (lf 17620142170132) (lf 117443) (lf 117443)) (lf 8918858818762940))) (node (node (node (lf 37556871) (lf 209221) (lf 37556871) (lf 37556871)) (node (lf 8200149547) (lf 8458290652551208) (lf 8200149547) (lf 8200149547)) (node (lf 28105348805) (lf 34421718636) (lf 28105348805) (lf 28105348805)) (node (lf 65919723) (lf 34404327466) (lf 65919723) (lf 65919723))) (node (node (lf 27824823947) (lf 213375) (lf 27824823947) (lf 27824823947)) (node (lf 16380782791822) (lf 28479367220) (lf 16380782791822) (lf 16380782791822)) (node (lf 32401365649) (lf 14313536366604) (lf 32401365649) (lf 32401365649)) (node (lf 8953355324464302) (lf 17623371272242) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 48053911) (lf 17344202864712) (lf 48053911) (lf 48053911)) (node (lf 50166427) (lf 8458845508642894) (lf 50166427) (lf 50166427)) (node (lf 63051) (lf 16248963387404) (lf 63051) (lf 63051)) (lf 64868023)) (node (node (lf 30781297317) (lf 11840167893016) (lf 30781297317) (lf 30781297317)) (node (lf 27567426181) (lf 15349719267364) (lf 27567426181) (lf 27567426181)) (node (lf 30726757) (lf 12254091698212) (lf 30726757) (lf 30726757)) (lf 34560932593))) (node (node (node (lf 22720877191) (lf 218453) (lf 22720877191) (lf 22720877191)) (node (lf 14645746213) (lf 14179318136876) (lf 14645746213) (lf 14645746213)) (node (lf 6020685853485732878) (lf 8313700577454088) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 6561189211801688108) (lf 8177090820087850) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 10884489743) (lf 21223196190) (lf 10884489743) (lf 10884489743)) (node (lf 8737018385) (lf 7262023871666230) (lf 8737018385) (lf 8737018385)) (node (lf 6128983214411523092) (lf 12254360128524) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 12955628752379952) (lf 17620152655932) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 79499) (lf 17488621141116) (lf 79499) (lf 79499)) (node (lf 17205417301146) (lf 28364553770) (lf 17205417301146) (lf 17205417301146)) (node (lf 8811378329097370) (lf 17620140597262) (lf 8811378329097370) (lf 8811378329097370)) (lf 66451179)) (node (node (lf 31048683143) (lf 7048852832017438) (lf 31048683143) (lf 31048683143)) (node (lf 52792967) (lf 14523744937002) (lf 52792967) (lf 52792967)) (node (lf 118375) (lf 8177090014781476) (lf 118375) (lf 118375)) (lf 199949)))) (node (node (node (node (lf 75399) (lf 207143) (lf 75399) (lf 75399)) (node (lf 10421727417093128) (lf 14040004859934) (lf 10421727417093128) (lf 10421727417093128)) (node (lf 31325522569) (lf 67223088) (lf 31325522569) (lf 31325522569)) (node (lf 15194180169) (lf 34403278886) (lf 15194180169) (lf 15194180169))) (node (node (lf 11279883) (lf 207209) (lf 11279883) (lf 11279883)) (node (lf 14911036967) (lf 14591905005614) (lf 14911036967) (lf 14911036967)) (node (lf 10892384785) (lf 16373517934600) (lf 10892384785) (lf 10892384785)) (node (lf 8882986311862444) (lf 16380497262640) (lf 8882986311862444) (lf 8882986311862444))) (node (node (lf 40708755) (lf 42762292) (lf 40708755) (lf 40708755)) (node (lf 15717393941) (lf 16521157978176) (lf 15717393941) (lf 15717393941)) (node (lf 111255) (lf 31165800460) (lf 111255) (lf 111255)) (node (lf 64349875) (lf 8601230923323460) (lf 64349875) (lf 64349875))) (node (node (lf 17055257) (lf 13763241607184) (lf 17055257) (lf 17055257)) (node (lf 17062194719) (lf 28364526604) (lf 17062194719) (lf 17062194719)) (node (lf 130783) (lf 34398560276) (lf 130783) (lf 130783)) (lf 34560404157))) (node (node (node (lf 18098693) (lf 210231) (lf 18098693) (lf 18098693)) (node (lf 5372023466279846922) (lf 11979762719784) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 53843595) (lf 34418292796) (lf 53843595) (lf 53843595)) (node (lf 32407655081) (lf 8390120662685734) (lf 32407655081) (lf 32407655081))) (node (node (lf 4865508142411944966) (lf 215971) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 32123999911) (lf 24444431412) (lf 32123999911) (lf 32123999911)) (node (lf 15192072721) (lf 17623897135112) (lf 15192072721) (lf 15192072721)) (node (lf 34288819919) (lf 16799526607920) (lf 34288819919) (lf 34288819919))) (node (node (lf 28494080644) (lf 32255041600) (lf 28494080644) (lf 28494080644)) (node (lf 64843431) (lf 14183080959048) (lf 64843431) (lf 64843431)) (node (lf 31769177) (lf 34409052172) (lf 31769177) (lf 31769177)) (node (lf 17350255036628) (lf 17624997095532) (lf 17350255036628) (lf 17350255036628))) (node (node (lf 20003) (lf 8458424870280208) (lf 20003) (lf 20003)) (node (lf 35395) (lf 67223052) (lf 35395) (lf 35395)) (node (lf 118435) (lf 17623900280852) (lf 118435) (lf 118435)) (lf 13449173917031518))) (node (node (node (lf 43851399) (lf 212301) (lf 43851399) (lf 43851399)) (node (lf 6051088909) (lf 16515252404264) (lf 6051088909) (lf 6051088909)) (node (lf 31867642573) (lf 9776422983688) (lf 31867642573) (lf 31867642573)) (node (lf 62772939) (lf 17616121390122) (lf 62772939) (lf 62772939))) (node (node (lf 7259957204161670) (lf 221567) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 15179472429) (lf 33855422516) (lf 15179472429) (lf 15179472429)) (node (lf 16520780026000) (lf 22024308748) (lf 16520780026000) (lf 16520780026000)) (node (lf 15195757161) (lf 17624981891122) (lf 15195757161) (lf 15195757161))) (node (node (lf 40185493) (lf 27691630670) (lf 40185493) (lf 40185493)) (node (lf 65895091) (lf 17344989544526) (lf 65895091) (lf 65895091)) (node (lf 113355) (lf 16799258171404) (lf 113355) (lf 113355)) (lf 25854794590296)) (node (node (lf 15690632610948) (lf 16513104904216) (lf 15690632610948) (lf 15690632610948)) (node (lf 28642216581) (lf 16247770109988) (lf 28642216581) (lf 28642216581)) (node (lf 30722597) (lf 16239836553252) (lf 30722597) (lf 30722597)) (lf 67501296))) (node (node (node (lf 27022135943) (lf 214359) (lf 27022135943) (lf 27022135943)) (node (lf 31855040165) (lf 23116939308) (lf 31855040165) (lf 31855040165)) (node (lf 28105873039) (lf 8174062599686152) (lf 28105873039) (lf 28105873039)) (node (lf 32408721101) (lf 17623369175082) (lf 32408721101) (lf 32408721101))) (node (node (lf 12853773) (lf 21231584798) (lf 12853773) (lf 12853773)) (node (lf 5478632320136138768) (lf 14183076237376) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 32941386389) (lf 34403273740) (lf 32941386389) (lf 32941386389)) (node (lf 34557255401) (lf 8390123615475772) (lf 34557255401) (lf 34557255401))) (node (node (lf 16001549) (lf 8454714018508816) (lf 16001549) (lf 16001549)) (node (lf 17070637) (lf 15346490689544) (lf 17070637) (lf 17070637)) (node (lf 32817757) (lf 6907426805663764) (lf 32817757) (lf 32817757)) (lf 130811)) (node (node (lf 6415535501558918) (lf 12528167971870) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 8106588688450694) (lf 14526160865322) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 27577895) (lf 17623367602212) (lf 27577895) (lf 27577895)) (lf 197903)))) (node (node (node (node (lf 99979) (lf 199979) (lf 99979) (lf 99979)) (node (lf 44387977) (lf 14589766969374) (lf 44387977) (lf 44387977)) (node (lf 31329718921) (lf 16246163167282) (lf 31329718921) (lf 31329718921)) (node (lf 16267907625) (lf 17616120341542) (lf 16267907625) (lf 16267907625))) (node (node (lf 44906123) (lf 203117) (lf 44906123) (lf 44906123)) (node (lf 8468059687) (lf 17340694560814) (lf 8468059687) (lf 8468059687)) (node (lf 15192072783) (lf 6909074462504968) (lf 15192072783) (lf 15192072783)) (node (lf 8882986310277292) (lf 15969252575280) (lf 8882986310277292) (lf 8882986310277292))) (node (node (lf 76309) (lf 24470388790) (lf 76309) (lf 76309)) (node (lf 93751) (lf 32241664064) (lf 93751) (lf 93751)) (node (lf 114375) (lf 67133452) (lf 114375) (lf 114375)) (node (lf 125557) (lf 8389851421921360) (lf 125557) (lf 125557))) (node (node (lf 25461279) (lf 19352551440) (lf 25461279) (lf 25461279)) (node (lf 66944695) (lf 28366627852) (lf 66944695) (lf 66944695)) (node (lf 52837) (lf 7331288541329428) (lf 52837) (lf 52837)) (lf 34021432029))) (node (node (node (lf 51712645) (lf 213313) (lf 51712645) (lf 51712645)) (node (lf 45438603) (lf 14041341788200) (lf 45438603) (lf 45438603)) (node (lf 105037) (lf 34418296900) (lf 105037) (lf 105037)) (node (lf 16042568028328) (lf 17624978745382) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 27821153931) (lf 201607) (lf 27821153931) (lf 27821153931)) (node (lf 25681546895) (lf 25198644) (lf 25681546895) (lf 25681546895)) (node (lf 28105874121) (lf 12251138890764) (lf 28105874121) (lf 28105874121)) (node (lf 34288293551) (lf 17617734106162) (lf 34288293551) (lf 34288293551))) (node (node (lf 14433815) (lf 33865660480) (lf 14433815) (lf 14433815)) (node (lf 48059033) (lf 26875052104) (lf 48059033) (lf 48059033)) (node (lf 56994505) (lf 15969252575244) (lf 56994505) (lf 56994505)) (lf 31780407)) (node (node (lf 85667) (lf 17336668045328) (lf 85667) (lf 85667)) (node (lf 100933) (lf 14526155098132) (lf 100933) (lf 100933)) (node (lf 124611) (lf 8174203796737060) (lf 124611) (lf 124611)) (lf 34560931567))) (node (node (node (lf 6977933276680327) (lf 215375) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14641550861) (lf 23102253100) (lf 14641550861) (lf 14641550861)) (node (lf 16245767640260) (lf 14311925749768) (lf 16245767640260) (lf 16245767640260)) (node (lf 121453) (lf 8386822664648746) (lf 121453) (lf 121453))) (node (node (lf 74257) (lf 21915287568) (lf 74257) (lf 74257)) (node (lf 8737021457) (lf 13768341880886) (lf 8737021457) (lf 8737021457)) (node (lf 109267) (lf 14315683858444) (lf 109267) (lf 109267)) (node (lf 15195742769) (lf 17617736727612) (lf 15195742769) (lf 15195742769))) (node (node (lf 56963733) (lf 17483252431956) (lf 56963733) (lf 56963733)) (node (lf 65896107) (lf 17483234328660) (lf 65896107) (lf 65896107)) (node (lf 128735) (lf 8174475721856014) (lf 128735) (lf 128735)) (lf 128635)) (node (node (lf 5298136284355380230) (lf 11566095290398) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8036632260609156) (lf 14522670142502) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61196997) (lf 8315765919867940) (lf 61196997) (lf 61196997)) (lf 209815))) (node (node (node (lf 22722974341) (lf 213345) (lf 22722974341) (lf 22722974341)) (node (lf 16243074880676) (lf 7472853885685804) (lf 16243074880676) (lf 16243074880676)) (node (lf 27836386959) (lf 8174200038640648) (lf 27836386959) (lf 27836386959)) (node (lf 31871310509) (lf 17624979793962) (lf 31871310509) (lf 31871310509))) (node (node (lf 21242377) (lf 22591340584) (lf 21242377) (lf 21242377)) (node (lf 5480322201191731216) (lf 26875039808) (lf 5480322201191731216) (lf 5480322201191731216)) (node (lf 8600134121530516) (lf 13079533868044) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 32408720081) (lf 17624984512572) (lf 32408720081) (lf 32408720081))) (node (node (lf 5155429569463331854) (lf 6133644954980368) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 32799285) (lf 14525078206472) (lf 32799285) (lf 32799285)) (node (lf 47701) (lf 8314939138657300) (lf 47701) (lf 47701)) (lf 13378667733375068)) (node (node (lf 8104935922943110) (lf 14039999610910) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 10890807817) (lf 16383600024618) (lf 10890807817) (lf 10890807817)) (node (lf 62771943) (lf 17624978221092) (lf 62771943) (lf 62771943)) (lf 215325))))) (node (node (node (node (node (lf 4650039322884967428) (lf 199973) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 6587436553) (lf 21237891102) (lf 6587436553) (lf 6587436553)) (node (lf 5912387942937561096) (lf 29979867184) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 62770887) (lf 17615046595622) (lf 62770887) (lf 62770887))) (node (node (lf 27022144137) (lf 197987) (lf 27022144137) (lf 27022144137)) (node (lf 89647) (lf 14591904999470) (lf 89647) (lf 89647)) (node (lf 8389164252632206) (lf 8315212405953544) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 34020383405) (lf 16791473513520) (lf 34020383405) (lf 34020383405))) (node (node (lf 27955371144) (lf 26217578540) (lf 27955371144) (lf 27955371144)) (node (lf 63794867) (lf 16520084232256) (lf 63794867) (lf 63794867)) (node (lf 45591) (lf 16790399767564) (lf 45591) (lf 45591)) (node (lf 17624595028176) (lf 17623374417982) (lf 17624595028176) (lf 17624595028176))) (node (node (lf 15281266961550) (lf 11839102539792) (lf 15281266961550) (lf 15281266961550)) (node (lf 8740695599) (lf 34415120392) (lf 8740695599) (lf 8740695599)) (node (lf 66435797) (lf 8315214016566292) (lf 66435797) (lf 66435797)) (lf 34560407277))) (node (node (node (lf 5509637) (lf 201009) (lf 5509637) (lf 5509637)) (node (lf 31317117577) (lf 17475986571294) (lf 31317117577) (lf 31317117577)) (node (lf 8177645701663880) (lf 15971287879740) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 6489413298764681256) (lf 17617730960422) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 20193805) (lf 216433) (lf 20193805) (lf 20193805)) (node (lf 8468057615) (lf 8458841213675566) (lf 8468057615) (lf 8468057615)) (node (lf 10891858449) (lf 8316586795498504) (lf 10891858449) (lf 10891858449)) (node (lf 17074789935) (lf 16383181627440) (lf 17074789935) (lf 17074789935))) (node (node (lf 28628560531) (lf 27691621440) (lf 28628560531) (lf 28628560531)) (node (lf 50163379) (lf 17486992433216) (lf 50163379) (lf 50163379)) (node (lf 8670640303869078) (lf 34406425612) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 16807930421) (lf 17624989755472) (lf 16807930421) (lf 16807930421))) (node (node (lf 49681) (lf 7191375148781584) (lf 49681) (lf 49681)) (node (lf 34275684015) (lf 28371355660) (lf 34275684015) (lf 34275684015)) (node (lf 118501) (lf 8317000722974740) (lf 118501) (lf 118501)) (lf 9024618900871356))) (node (node (node (lf 3936775) (lf 200005) (lf 3936775) (lf 3936775)) (node (lf 8245123388097674) (lf 7472853348814888) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 5984586550283113540) (lf 34420670056) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 28628523) (lf 15965762904106) (lf 28628523) (lf 28628523))) (node (node (lf 27824824975) (lf 219517) (lf 27824824975) (lf 27824824975)) (node (lf 16380782793894) (lf 14595931543604) (lf 16380782793894) (lf 16380782793894)) (node (lf 32401366673) (lf 19876816908) (lf 32401366673) (lf 32401366673)) (node (lf 8953355324476622) (lf 8319478650687538) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 41758355) (lf 14183106911304) (lf 41758355) (lf 41758355)) (node (lf 86168) (lf 27411923020) (lf 86168) (lf 86168)) (node (lf 63069) (lf 16245742149644) (lf 63069) (lf 63069)) (lf 64874167)) (node (node (lf 5263726381306497570) (lf 10878103600152) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 5840189336935760900) (lf 28362956836) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 30724709) (lf 8174478674646052) (lf 30724709) (lf 30724709)) (lf 9024756338244798))) (node (node (node (lf 4758337233298133510) (lf 211285) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 14645748269) (lf 12530047020076) (lf 14645748269) (lf 14645748269)) (node (lf 14919441935) (lf 9776431897608) (lf 14919441935) (lf 14919441935)) (node (lf 15195216429) (lf 8176266186360874) (lf 15195216429) (lf 15195216429))) (node (node (lf 4464137) (lf 26212352024) (lf 4464137) (lf 4464137)) (node (lf 8737020433) (lf 17341768302646) (lf 8737020433) (lf 8737020433)) (node (lf 15725791765) (lf 34402748428) (lf 15725791765) (lf 15725791765)) (node (lf 12955629021876304) (lf 8177093236006972) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 41760395) (lf 34134096992) (lf 41760395) (lf 41760395)) (node (lf 17205419926682) (lf 33855434848) (lf 17205419926682) (lf 17205419926682)) (node (lf 128715) (lf 17617456232462) (lf 128715) (lf 128715)) (lf 33355371)) (node (node (lf 23532490375) (lf 11840973199390) (lf 23532490375) (lf 23532490375)) (node (lf 19172871) (lf 34418281510) (lf 19172871) (lf 19172871)) (node (lf 64342725) (lf 17617461999652) (lf 64342725) (lf 64342725)) (lf 206089)))) (node (node (node (node (lf 83589) (lf 197927) (lf 83589) (lf 83589)) (node (lf 14105727525) (lf 8458014432464926) (lf 14105727525) (lf 14105727525)) (node (lf 31327621831) (lf 31733897264) (lf 31327621831) (lf 31327621831)) (node (lf 8671741968485542) (lf 15965226033190) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 7048439726935172) (lf 209251) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 14911036971) (lf 13767268139054) (lf 14911036971) (lf 14911036971)) (node (lf 10892384841) (lf 14311925768200) (lf 10892384841) (lf 10892384841)) (node (lf 31869737645) (lf 14318905096240) (lf 31869737645) (lf 31869737645))) (node (node (lf 54600328) (lf 26218102830) (lf 54600328) (lf 54600328)) (node (lf 15719492147) (lf 27680349248) (lf 15719492147) (lf 15719492147)) (node (lf 114393) (lf 25517645836) (lf 114393) (lf 114393)) (node (lf 30729779) (lf 17624985036862) (lf 30729779) (lf 30729779))) (node (node (lf 33311) (lf 19352545296) (lf 33311) (lf 33311)) (node (lf 17062723103) (lf 29973563404) (lf 17062723103) (lf 17062723103)) (node (lf 65119) (lf 14313536380948) (lf 65119) (lf 65119)) (lf 34023004861))) (node (node (node (lf 9705989) (lf 214325) (lf 9705989) (lf 9705989)) (node (lf 6320051723) (lf 11842323765288) (lf 6320051723) (lf 6320051723)) (node (lf 28089931) (lf 34409063996) (lf 28089931) (lf 28089931)) (node (lf 32407669449) (lf 17620146888742) (lf 32407669449) (lf 32407669449))) (node (node (lf 73231) (lf 211321) (lf 73231) (lf 73231)) (node (lf 5444222897855679502) (lf 23385391150) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 15192072777) (lf 17620139024392) (lf 15192072777) (lf 15192072777)) (node (lf 34288819943) (lf 34420609072) (lf 34288819943) (lf 34288819943))) (node (node (lf 28494080658) (lf 42778688) (lf 28494080658) (lf 28494080658)) (node (lf 50163367) (lf 14045642004552) (lf 50163367) (lf 50163367)) (node (lf 31765077) (lf 16243057784844) (lf 31765077) (lf 31765077)) (node (lf 33887216868) (lf 17624190737512) (lf 33887216868) (lf 33887216868))) (node (node (lf 25461273) (lf 14038125811728) (lf 25461273) (lf 25461273)) (node (lf 17071665) (lf 31730751500) (lf 17071665) (lf 17071665)) (node (lf 120551) (lf 8319474624155668) (lf 120551) (lf 120551)) (lf 9024618093459644))) (node (node (node (lf 43848327) (lf 214345) (lf 43848327) (lf 43848327)) (node (lf 6588487181) (lf 8458428091505704) (lf 6588487181) (lf 6588487181)) (node (lf 31864494795) (lf 34422242926) (lf 31864494795) (lf 31864494795)) (node (lf 62248651) (lf 7330604299346986) (lf 62248651) (lf 62248651))) (node (node (lf 23529856647) (lf 215423) (lf 23529856647) (lf 23529856647)) (node (lf 6589012521) (lf 16521157978164) (lf 6589012521) (lf 6589012521)) (node (lf 32401363601) (lf 16237689055244) (lf 32401363601) (lf 32401363601)) (node (lf 8953355323415726) (lf 8601228507404338) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 48049799) (lf 17481641819208) (lf 48049799) (lf 48049799)) (node (lf 65896125) (lf 8951426721556558) (lf 65896125) (lf 65896125)) (node (lf 63003) (lf 16386402865164) (lf 63003) (lf 63003)) (lf 17487962426550)) (node (node (lf 11842341913732) (lf 14176633782296) (lf 11842341913732) (lf 11842341913732)) (node (lf 30791799493) (lf 15971281588260) (lf 30791799493) (lf 30791799493)) (node (lf 28625477) (lf 12941289087012) (lf 28625477) (lf 28625477)) (lf 34560669936))) (node (node (node (lf 27015844487) (lf 221525) (lf 27015844487) (lf 27015844487)) (node (lf 14641547789) (lf 14591636570156) (lf 14641547789) (lf 14641547789)) (node (lf 6020685853485730830) (lf 17612085929992) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 6561611424266754092) (lf 17620147937322) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 4463113) (lf 21918941214) (lf 4463113) (lf 4463113)) (node (lf 15183667753) (lf 24459132982) (lf 15183667753) (lf 15183667753)) (node (lf 6128983214008076308) (lf 15965226028044) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 32409246441) (lf 8319479992864828) (lf 32409246441) (lf 32409246441))) (node (node (lf 10765) (lf 5569595485728784) (lf 10765) (lf 10765)) (node (lf 96829) (lf 28355598344) (lf 96829) (lf 96829)) (node (lf 113245) (lf 8601361114520590) (lf 113245) (lf 113245)) (lf 129787)) (node (node (lf 24607805063) (lf 11978420542494) (lf 24607805063) (lf 24607805063)) (node (lf 60661447) (lf 14525087119402) (lf 60661447) (lf 60661447)) (node (lf 29151847) (lf 8599302482993188) (lf 29151847) (lf 29151847)) (lf 203021)))) (node (node (node (node (lf 83591) (lf 208167) (lf 83591) (lf 83591)) (node (lf 44388005) (lf 8950870523287582) (lf 44388005) (lf 44388005)) (node (lf 31329723081) (lf 14526162962482) (lf 31329723081) (lf 31329723081)) (node (lf 16270021193) (lf 8175028698899494) (lf 16270021193) (lf 16270021193))) (node (node (lf 40705675) (lf 209257) (lf 40705675) (lf 40705675)) (node (lf 8468585999) (lf 23379083310) (lf 8468585999) (lf 8468585999)) (node (lf 13040393801) (lf 34395414536) (lf 13040393801) (lf 13040393801)) (node (lf 8460567284127916) (lf 16792815695920) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 47000211) (lf 51150900) (lf 47000211) (lf 47000211)) (node (lf 15717386773) (lf 28485658688) (lf 15717386773) (lf 15717386773)) (node (lf 108231) (lf 31703719948) (lf 108231) (lf 108231)) (node (lf 64874163) (lf 17623912863812) (lf 64874163) (lf 64874163))) (node (node (lf 25443865) (lf 14038120562704) (lf 25443865) (lf 25443865)) (node (lf 17062190623) (lf 29975139340) (lf 17062190623) (lf 17062190623)) (node (lf 114335) (lf 7330601346556948) (lf 114335) (lf 114335)) (lf 34560400093))) (node (node (node (lf 18106885) (lf 214327) (lf 18106885) (lf 18106885)) (node (lf 10492233063875594) (lf 8456229068233768) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 61710027) (lf 34415148094) (lf 61710027) (lf 61710027)) (node (lf 16524007557320) (lf 8601226896791590) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 4866635141830415366) (lf 217465) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 25681548943) (lf 26862452788) (lf 25681548943) (lf 25681548943)) (node (lf 6056784125626454032) (lf 17624165571592) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 34288819887) (lf 34422185008) (lf 34288819887) (lf 34288819887))) (node (node (lf 77335) (lf 32263430208) (lf 77335) (lf 77335)) (node (lf 25683644055) (lf 8458432386473032) (lf 25683644055) (lf 25683644055)) (node (lf 31765065) (lf 16243326221324) (lf 31765065) (lf 31765065)) (node (lf 33887209684) (lf 17624997619822) (lf 33887209684) (lf 33887209684))) (node (node (lf 22051) (lf 14587881629712) (lf 22051) (lf 22051)) (node (lf 101059) (lf 14522663851022) (lf 101059) (lf 101059)) (node (lf 124651) (lf 17624974026772) (lf 124651) (lf 124651)) (lf 13449173917023294))) (node (node (node (lf 52240007) (lf 215373) (lf 52240007) (lf 52240007)) (node (lf 14641550885) (lf 22580084776) (lf 14641550885) (lf 14641550885)) (node (lf 31867640517) (lf 11700575672328) (lf 31867640517) (lf 31867640517)) (node (lf 62772907) (lf 6909079025907754) (lf 62772907) (lf 62772907))) (node (node (lf 7259959083474570) (lf 21915271184) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 8737021481) (lf 34124382260) (lf 8737021481) (lf 8737021481)) (node (lf 16520779501712) (lf 12254091692044) (lf 16520779501712) (lf 16520779501712)) (node (lf 15195757105) (lf 7331431348993084) (lf 15195757105) (lf 15195757105))) (node (node (lf 40185481) (lf 27700019278) (lf 40185481) (lf 40185481)) (node (lf 49632923) (lf 16521157984340) (lf 49632923) (lf 49632923)) (node (lf 128733) (lf 34421659660) (lf 128733) (lf 128733)) (lf 13237654830239832)) (node (node (lf 15691169481860) (lf 7473126079240216) (lf 15691169481860) (lf 15691169481860)) (node (lf 30789700229) (lf 16383598451748) (lf 30789700229) (lf 30789700229)) (node (lf 26511909) (lf 16789594464292) (lf 26511909) (lf 26511909)) (lf 67500272))) (node (node (node (lf 20573393541) (lf 218455) (lf 20573393541) (lf 20573393541)) (node (lf 31859235499) (lf 17340426125356) (lf 31859235499) (lf 31859235499)) (node (lf 32132931271) (lf 8314800089090056) (lf 32132931271) (lf 32132931271)) (node (lf 32408721069) (lf 8601227433662506) (lf 32408721069) (lf 32408721069))) (node (node (lf 21242381) (lf 21918957598) (lf 21242381) (lf 21242381)) (node (lf 5480322201191733288) (lf 14595394670656) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 32939281045) (lf 22829618188) (lf 32939281045) (lf 32939281045)) (node (lf 32409244369) (lf 8601229849581628) (lf 32409244369) (lf 32409244369))) (node (node (lf 9998691924977676) (lf 5921851526102032) (lf 9998691924977676) (lf 9998691924977676)) (node (lf 32801341) (lf 15346759126024) (lf 32801341) (lf 32801341)) (node (lf 49757) (lf 7329639273875476) (lf 49757) (lf 49757)) (lf 128755)) (node (node (lf 8104935923207842) (lf 7471615056047134) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 102985) (lf 14527771484202) (lf 102985) (lf 102985)) (node (lf 29150759) (lf 8601226628356132) (lf 29150759) (lf 29150759)) (lf 206095)))) (node (node (node (node (lf 83603) (lf 203051) (lf 83603) (lf 83603)) (node (lf 61166247) (lf 8881051534403614) (lf 61166247) (lf 61166247)) (node (lf 8177645701663940) (lf 34415141938) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 6489413298765219880) (lf 6697972254930982) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 53302923) (lf 207213) (lf 53302923) (lf 53302923)) (node (lf 6319525391) (lf 17478134038574) (lf 6319525391) (lf 6319525391)) (node (lf 13040393745) (lf 7331286930716680) (lf 13040393745) (lf 13040393745)) (node (lf 122479) (lf 16244131530800) (lf 122479) (lf 122479))) (node (node (lf 6564371) (lf 26886312000) (lf 6564371) (lf 6564371)) (node (lf 8470160935) (lf 31506496) (lf 8470160935) (lf 8470160935)) (node (lf 114327) (lf 14317562913804) (lf 114327) (lf 114327)) (node (lf 16271074869) (lf 8600957656027216) (lf 16271074869) (lf 16271074869))) (node (node (lf 12817) (lf 16512031162384) (lf 12817) (lf 12817)) (node (lf 50159263) (lf 28369254412) (lf 50159263) (lf 50159263)) (node (lf 54885) (lf 8316450967156756) (lf 54885) (lf 54885)) (lf 34021431997))) (node (node (node (lf 43330181) (lf 215361) (lf 43330181) (lf 43330181)) (node (lf 61692587) (lf 14591099699240) (lf 61692587) (lf 61692587)) (node (lf 14651005509) (lf 34418303056) (lf 14651005509) (lf 14651005509)) (node (lf 16524007542952) (lf 12254897004586) (lf 16524007542952) (lf 16524007542952))) (node (node (lf 21378702983) (lf 211325) (lf 21378702983) (lf 21378702983)) (node (lf 32128196263) (lf 31490100) (lf 32128196263) (lf 32128196263)) (node (lf 32401366733) (lf 12938336279564) (lf 32401366733) (lf 32401366733)) (node (lf 34288291535) (lf 8317004749506610) (lf 34288291535) (lf 34288291535))) (node (node (lf 40185491) (lf 33874049088) (lf 40185491) (lf 40185491)) (node (lf 47796376) (lf 14183617829964) (lf 47796376) (lf 47796376)) (node (lf 56994457) (lf 16244131530764) (lf 56994457) (lf 56994457)) (lf 33353331)) (node (node (lf 87715) (lf 17474107523088) (lf 87715) (lf 87715)) (node (lf 11428729413) (lf 16246155302932) (lf 11428729413) (lf 11428729413)) (node (lf 124579) (lf 8314941286140964) (lf 124579) (lf 124579)) (lf 34560925375))) (node (node (node (lf 70153) (lf 216399) (lf 70153) (lf 70153)) (node (lf 8200149541) (lf 14591636564012) (lf 8200149541) (lf 8200149541)) (node (lf 16247379040970) (lf 15961199482888) (lf 16247379040970) (lf 16247379040970)) (node (lf 15195231821) (lf 8597928898754602) (lf 15195231821) (lf 15195231821))) (node (node (lf 2285640201) (lf 19352552976) (lf 2285640201) (lf 2285640201)) (node (lf 15183667759) (lf 14180660314166) (lf 15183667759) (lf 15183667759)) (node (lf 108227) (lf 15964957591564) (lf 108227) (lf 108227)) (node (lf 15195230801) (lf 7331843665856572) (lf 15195230801) (lf 15195230801))) (node (node (lf 56963721) (lf 42791008) (lf 56963721) (lf 56963721)) (node (lf 47011483) (lf 16521160089684) (lf 47011483) (lf 47011483)) (node (lf 114331) (lf 17615040304142) (lf 114331) (lf 114331)) (lf 33356411)) (node (node (lf 5299825684777029154) (lf 7048440515153950) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8036632797480068) (lf 29974093862) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 61196965) (lf 17616119817252) (lf 61196965) (lf 61196965)) (lf 220075))) (node (node (node (lf 27017941637) (lf 215393) (lf 27017941637) (lf 27017941637)) (node (lf 31720821924) (lf 14591639726124) (lf 31720821924) (lf 31720821924)) (node (lf 32132404879) (lf 17614501858312) (lf 32132404879) (lf 32132404879)) (node (lf 34020383461) (lf 14317562913840) (lf 34020383461) (lf 34020383461))) (node (node (lf 10884489737) (lf 26216529960) (lf 10884489737) (lf 10884489737)) (node (lf 5480322201191206928) (lf 17481623703616) (lf 5480322201191206928) (lf 5480322201191206928)) (node (lf 8599858840176788) (lf 13491852301324) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 34557254353) (lf 8317006360119358) (lf 34557254353) (lf 34557254353))) (node (node (lf 25677346447) (lf 11564216242192) (lf 25677346447) (lf 25677346447)) (node (lf 32799277) (lf 15349711927304) (lf 32799277) (lf 32799277)) (node (lf 32815693) (lf 17614505004052) (lf 32815693) (lf 32815693)) (lf 13378667733375036)) (node (node (lf 86569) (lf 14177439088670) (lf 86569) (lf 86569)) (node (lf 14112033289) (lf 16795916888106) (lf 14112033289) (lf 14112033289)) (node (lf 64869095) (lf 11704603792422) (lf 64869095) (lf 64869095)) (lf 210207))))) (node (node (node (node (node (lf 69253) (lf 202021) (lf 69253) (lf 69253)) (node (lf 14105727527) (lf 17338547077150) (lf 14105727527) (lf 14105727527)) (node (lf 5912387943877872648) (lf 28371355696) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62770855) (lf 12254360133670) (lf 62770855) (lf 62770855))) (node (node (lf 5921439234722948) (lf 200035) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 6589011495) (lf 23379077166) (lf 6589011495) (lf 6589011495)) (node (lf 8389164252630158) (lf 8385581150655496) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 32408705709) (lf 34406425648) (lf 32408705709) (lf 32408705709))) (node (node (lf 27955371144) (lf 23128227884) (lf 27955371144) (lf 27955371144)) (node (lf 63792787) (lf 14596199980096) (lf 63792787) (lf 63792787)) (node (lf 60999) (lf 34404324364) (lf 60999) (lf 60999)) (node (lf 17624595026128) (lf 8601230118017086) (lf 17624595026128) (lf 17624595026128))) (node (node (lf 7824008685366414) (lf 11976533105680) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 17062723127) (lf 34418266120) (lf 17062723127) (lf 17062723127)) (node (lf 66435789) (lf 17615041877012) (lf 66435789) (lf 66435789)) (lf 34560407229))) (node (node (node (lf 9703941) (lf 203057) (lf 9703941) (lf 9703941)) (node (lf 61166217) (lf 16513912332318) (lf 61166217) (lf 61166217)) (node (lf 8177645701662856) (lf 15972898492476) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 32407670473) (lf 8176265649489958) (lf 32407670473) (lf 32407670473))) (node (node (lf 10346570253) (lf 218023) (lf 10346570253) (lf 10346570253)) (node (lf 14910508559) (lf 14591914453038) (lf 14910508559) (lf 14910508559)) (node (lf 15192072781) (lf 17617723096072) (lf 15192072781) (lf 15192072781)) (node (lf 34288819947) (lf 34414305328) (lf 34288819947) (lf 34288819947))) (node (node (lf 28628560517) (lf 27700010048) (lf 28628560517) (lf 28628560517)) (node (lf 48064167) (lf 33855434816) (lf 48064167) (lf 48064167)) (node (lf 111193) (lf 13494268229644) (lf 111193) (lf 111193)) (node (lf 34021435093) (lf 8601235755161704) (lf 34021435093) (lf 34021435093))) (node (node (lf 49729) (lf 7261743893483536) (lf 49729) (lf 49729)) (node (lf 34275683999) (lf 29981968396) (lf 34275683999) (lf 34275683999)) (node (lf 120549) (lf 8177087867297812) (lf 120549) (lf 120549)) (lf 9024618900863164))) (node (node (node (lf 10228231) (lf 202053) (lf 10228231) (lf 10228231)) (node (lf 88621) (lf 13766469128232) (lf 88621) (lf 88621)) (node (lf 5984586550283113484) (lf 16799283079276) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 29152811) (lf 16240641859626) (lf 29152811) (lf 29152811))) (node (node (lf 27829019279) (lf 210303) (lf 27829019279) (lf 27829019279)) (node (lf 16378768215182) (lf 27405621300) (lf 16378768215182) (lf 16378768215182)) (node (lf 32401365705) (lf 12939141589004) (lf 32401365705) (lf 32401365705)) (node (lf 8953355324476590) (lf 8389847395389490) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 48049811) (lf 14595423774792) (lf 48049811) (lf 48049811)) (node (lf 50166451) (lf 17482160586828) (lf 50166451) (lf 50166451)) (node (lf 42571) (lf 16383181627404) (lf 42571) (lf 42571)) (lf 66973415)) (node (node (lf 5263725831013024772) (lf 6133646028722200) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 28642218693) (lf 29973569572) (lf 28642218693) (lf 28642218693)) (node (lf 27576901) (lf 8315216164049956) (lf 27576901) (lf 27576901)) (lf 9024755801373886))) (node (node (node (lf 4758337233298133508) (lf 212309) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 14642600461) (lf 13766999703596) (lf 14642600461) (lf 14642600461)) (node (lf 6020685853485732934) (lf 6624438387743752) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 16805829165) (lf 8317003675764778) (lf 16805829165) (lf 16805829165))) (node (node (lf 6581132809) (lf 16518886776856) (lf 6581132809) (lf 6581132809)) (node (lf 15183667757) (lf 17479207780406) (lf 15183667757) (lf 15183667757)) (node (lf 6128983214411523140) (lf 11704602217484) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 12955629021863984) (lf 8317830725410876) (lf 12955629021863984) (lf 12955629021863984))) (node (node (lf 81563) (lf 34142485600) (lf 81563) (lf 81563)) (node (lf 17205419922586) (lf 34124394592) (lf 17205419922586) (lf 17205419922586)) (node (lf 104091) (lf 8175850111400974) (lf 104091) (lf 104091)) (lf 66976507)) (node (node (lf 31050257063) (lf 11840981587998) (lf 31050257063) (lf 31050257063)) (node (lf 54366919) (lf 28364529706) (lf 54366919) (lf 54366919)) (node (lf 64342693) (lf 17617730436132) (lf 64342693) (lf 64342693)) (lf 208137)))) (node (node (node (node (lf 99973) (lf 200999) (lf 99973) (lf 99973)) (node (lf 14103628297) (lf 13765133242398) (lf 14103628297) (lf 14103628297)) (node (lf 31327621829) (lf 32804497456) (lf 31327621829) (lf 31327621829)) (node (lf 119401) (lf 16240104988710) (lf 119401) (lf 119401))) (node (node (lf 3938827) (lf 199017) (lf 3938827) (lf 3938827)) (node (lf 8468586023) (lf 14042147094574) (lf 8468586023) (lf 8468586023)) (node (lf 13040393805) (lf 15961199501320) (lf 13040393805) (lf 13040393805)) (node (lf 34019318445) (lf 15968178829360) (lf 34019318445) (lf 34019318445))) (node (node (lf 13380115) (lf 23396663342) (lf 13380115) (lf 13380115)) (node (lf 7126927893) (lf 17482429013056) (lf 7126927893) (lf 7126927893)) (node (lf 111303) (lf 26324525068) (lf 111303) (lf 111303)) (node (lf 64875251) (lf 17620154753092) (lf 64875251) (lf 64875251))) (node (node (lf 49695) (lf 16512031156240) (lf 49695) (lf 49695)) (node (lf 8470158879) (lf 28363475980) (lf 8470158879) (lf 8470158879)) (node (lf 48671) (lf 16237689069588) (lf 48671) (lf 48671)) (lf 34560404205))) (node (node (node (lf 18094597) (lf 219445) (lf 18094597) (lf 18094597)) (node (lf 10488109895271434) (lf 11979754331176) (lf 10488109895271434) (lf 10488109895271434)) (node (lf 54368971) (lf 34415147068) (lf 54368971) (lf 54368971)) (node (lf 32407669417) (lf 8600952018882598) (lf 32407669417) (lf 32407669417))) (node (node (lf 10615529999) (lf 213369) (lf 10615529999) (lf 10615529999)) (node (lf 25681548967) (lf 17340694577198) (lf 25681548967) (lf 25681548967)) (node (lf 13040390673) (lf 8600947992350728) (lf 13040390673) (lf 13040390673)) (node (lf 32409243343) (lf 16799258171440) (lf 32409243343) (lf 32409243343))) (node (node (lf 14588969297028) (lf 25200192) (lf 14588969297028) (lf 14588969297028)) (node (lf 64847543) (lf 8458294947518536) (lf 64847543) (lf 64847543)) (node (lf 23374361) (lf 16380497262604) (lf 23374361) (lf 23374361)) (node (lf 33887216852) (lf 17624996046952) (lf 33887216852) (lf 33887216852))) (node (node (lf 25461265) (lf 8458287431325712) (lf 25461265) (lf 25461265)) (node (lf 17070641) (lf 32804497420) (lf 17070641) (lf 17070641)) (node (lf 124647) (lf 17623363407892) (lf 124647) (lf 124647)) (lf 130687))) (node (node (node (lf 52236935) (lf 216393) (lf 52236935) (lf 52236935)) (node (lf 14642600491) (lf 8951009304419368) (lf 14642600491) (lf 14642600491)) (node (lf 31863445189) (lf 34423809652) (lf 31863445189) (lf 31863445189)) (node (lf 62248619) (lf 8175029235770410) (lf 62248619) (lf 62248619))) (node (node (lf 27824823943) (lf 217471) (lf 27824823943) (lf 27824823943)) (node (lf 8737021485) (lf 32241664052) (lf 8737021485) (lf 8737021485)) (node (lf 16520780028104) (lf 34398545932) (lf 16520780028104) (lf 16520780028104)) (node (lf 8953285932850350) (lf 17623908145202) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 78361) (lf 14183643782220) (lf 78361) (lf 78361)) (node (lf 49637035) (lf 16520352677966) (lf 49637035) (lf 49637035)) (node (lf 114397) (lf 16798721298444) (lf 114397) (lf 114397)) (lf 13237654830239832)) (node (node (lf 15691170269858) (lf 14588952215576) (lf 15691170269858) (lf 15691170269858)) (node (lf 28641168005) (lf 15972892200996) (lf 28641168005) (lf 28641168005)) (node (lf 28625445) (lf 14315683864612) (lf 28625445) (lf 28625445)) (lf 67501308))) (node (node (node (lf 22722974343) (lf 210263) (lf 22722974343) (lf 22722974343)) (node (lf 14645746189) (lf 23110647852) (lf 14645746189) (lf 14645746189)) (node (lf 6020685853350202382) (lf 5851894024521736) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 6561611630827837484) (lf 8319477576945706) (lf 6561611630827837484) (lf 6561611630827837484))) (node (node (lf 6581131785) (lf 21223997470) (lf 6581131785) (lf 6581131785)) (node (lf 15179469329) (lf 17479207796790) (lf 15179469329) (lf 15179469329)) (node (lf 32940337861) (lf 16240104983564) (lf 32940337861) (lf 32940337861)) (node (lf 34557255405) (lf 8389848737566780) (lf 34557255405) (lf 34557255405))) (node (node (lf 31253) (lf 10464704606224) (lf 31253) (lf 31253)) (node (lf 17070645) (lf 29966211080) (lf 17070645) (lf 17070645)) (node (lf 25475669) (lf 17624972453902) (lf 25475669) (lf 25475669)) (lf 66975475)) (node (node (lf 31052357287) (lf 21223204894) (lf 31052357287) (lf 31052357287)) (node (lf 54365831) (lf 15349720840234) (lf 54365831) (lf 54365831)) (node (lf 31248999) (lf 17620146364452) (lf 31248999) (lf 31248999)) (lf 206093)))) (node (node (node (node (lf 99975) (lf 216361) (lf 99975) (lf 99975)) (node (lf 22726658697) (lf 14177443814430) (lf 22726658697) (lf 22726658697)) (node (lf 29180138121) (lf 15971285258290) (lf 29180138121) (lf 29180138121)) (node (lf 16270021161) (lf 8315766188303398) (lf 16270021161) (lf 16270021161))) (node (node (lf 44899979) (lf 199021) (lf 44899979) (lf 44899979)) (node (lf 14914708015) (lf 16516057694254) (lf 14914708015) (lf 14914708015)) (node (lf 15187877449) (lf 8315762161771528) (lf 15187877449) (lf 15187877449)) (node (lf 8882986311850156) (lf 34409052208) (lf 8882986311850156) (lf 8882986311850156))) (node (node (lf 47001235) (lf 42778676) (lf 47001235) (lf 47001235)) (node (lf 10844766129644564) (lf 17345794844736) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 126675) (lf 31972679692) (lf 126675) (lf 126675)) (node (lf 65922739) (lf 17624181300292) (lf 65922739) (lf 65922739))) (node (node (lf 17055249) (lf 14175560040464) (lf 17055249) (lf 17055249)) (node (lf 50163375) (lf 55336972) (lf 50163375) (lf 50163375)) (node (lf 25473617) (lf 8315763772384276) (lf 25473617) (lf 25473617)) (lf 34560400061))) (node (node (node (lf 39129733) (lf 209815) (lf 39129733) (lf 39129733)) (node (lf 45963947) (lf 8948810281147432) (lf 45963947) (lf 45963947)) (node (lf 54367883) (lf 34418293822) (lf 54367883) (lf 54367883)) (node (lf 16524007557288) (lf 17623904999462) (lf 16524007557288) (lf 16524007557288))) (node (node (lf 21378702987) (lf 219513) (lf 21378702987) (lf 21378702987)) (node (lf 32128196267) (lf 27669332020) (lf 32128196267) (lf 32128196267)) (node (lf 6056785156821782544) (lf 17624970881032) (lf 6056785156821782544) (lf 6056785156821782544)) (node (lf 32409231023) (lf 34423760944) (lf 32409231023) (lf 32409231023))) (node (node (lf 6565383) (lf 42790976) (lf 6565383) (lf 6565383)) (node (lf 33201942183) (lf 14595397822536) (lf 33201942183) (lf 33201942183)) (node (lf 23368217) (lf 34409577484) (lf 23368217) (lf 23368217)) (lf 126583)) (node (node (lf 26147) (lf 16512031178768) (lf 26147) (lf 26147)) (node (lf 102083) (lf 14522665423892) (lf 102083) (lf 102083)) (node (lf 120515) (lf 11429457447972) (lf 120515) (lf 120515)) (lf 13449173914926142))) (node (node (node (lf 43855495) (lf 218445) (lf 43855495) (lf 43855495)) (node (lf 8199099917) (lf 16515254509608) (lf 8199099917) (lf 8199099917)) (node (lf 8318658068976836) (lf 18266200072) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 61707947) (lf 8175716430542890) (lf 61707947) (lf 61707947))) (node (node (lf 7259959083474566) (lf 26210238480) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 6589010449) (lf 32243769396) (lf 6589010449) (lf 6589010449)) (node (lf 108115) (lf 12941289080844) (lf 108115) (lf 108115)) (node (lf 15195755089) (lf 8175856285416508) (lf 15195755089) (lf 15195755089))) (node (node (lf 40184457) (lf 28505325652) (lf 40184457) (lf 40184457)) (node (lf 65895083) (lf 28485664852) (lf 65895083) (lf 65895083)) (node (lf 113307) (lf 34422184972) (lf 113307) (lf 113307)) (lf 25854794584152)) (node (node (lf 85543) (lf 14588955371544) (lf 85543) (lf 85543)) (node (lf 8036632798268098) (lf 34415134756) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 62247653) (lf 34402754596) (lf 62247653) (lf 62247653)) (lf 203659))) (node (node (node (lf 22720877189) (lf 207763) (lf 22720877189) (lf 22720877189)) (node (lf 31859235493) (lf 17477865603116) (lf 31859235493) (lf 31859235493)) (node (lf 32132931215) (lf 17614233421832) (lf 32132931215) (lf 32132931215)) (node (lf 34019333837) (lf 17623906048042) (lf 34019333837) (lf 34019333837))) (node (node (lf 10884489741) (lf 21231601182) (lf 10884489741) (lf 10884489741)) (node (lf 5480321169996402704) (lf 26868748352) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 8600134121530564) (lf 12254897001484) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 34557255377) (lf 17623910766652) (lf 34557255377) (lf 34557255377))) (node (node (lf 81439) (lf 10877021469712) (lf 81439) (lf 81439)) (node (lf 16017965) (lf 14522662278152) (lf 16017965) (lf 16017965)) (node (lf 24422989) (lf 8314801699702804) (lf 24422989) (lf 24422989)) (lf 128747)) (node (node (lf 8104385361822854) (lf 12528176360478) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 14112034313) (lf 15971283161130) (lf 14112034313) (lf 14112034313)) (node (lf 31247911) (lf 17623904475172) (lf 31247911) (lf 31247911)) (lf 211229)))) (node (node (node (node (lf 6836920372497540) (lf 207147) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 31317118601) (lf 16513910226974) (lf 31317118601) (lf 31317118601)) (node (lf 7614145052117128) (lf 34418287666) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 6489131342348980264) (lf 8175715893671974) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 13904191757451) (lf 209261) (lf 13904191757451) (lf 13904191757451)) (node (lf 14910510631) (lf 8950597792862254) (lf 14910510631) (lf 14910510631)) (node (lf 15187877393) (lf 8175711867140104) (lf 15187877393) (lf 15187877393)) (node (lf 17075330639) (lf 34411153456) (lf 17075330639) (lf 17075330639))) (node (node (lf 13906453) (lf 26894700608) (lf 13906453) (lf 13906453)) (node (lf 10915272581735446) (lf 33855422528) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 126663) (lf 15966836646924) (lf 126663) (lf 126663)) (node (lf 16808995413) (lf 17623379136592) (lf 16808995413) (lf 16808995413))) (node (node (lf 33305) (lf 19358842896) (lf 33305) (lf 33305)) (node (lf 66944687) (lf 29979867148) (lf 66944687) (lf 66944687)) (node (lf 54887) (lf 17617457805332) (lf 54887) (lf 54887)) (lf 34021423805))) (node (node (node (lf 51718789) (lf 220481) (lf 51718789) (lf 51718789)) (node (lf 31586604683) (lf 22573776936) (lf 31586604683) (lf 31586604683)) (node (lf 10891856397) (lf 16798746208360) (lf 10891856397) (lf 10891856397)) (node (lf 16524007018664) (lf 12942094393386) (lf 16524007018664) (lf 16524007018664))) (node (node (lf 23526186631) (lf 212349) (lf 23526186631) (lf 23526186631)) (node (lf 32123997839) (lf 33855406132) (lf 32123997839) (lf 32123997839)) (node (lf 28105874065) (lf 34396969996) (lf 28105874065) (lf 28105874065)) (node (lf 34288291503) (lf 8177091893829682) (lf 34288291503) (lf 34288291503))) (node (node (lf 41759383) (lf 34134096960) (lf 41759383) (lf 41759383)) (node (lf 93352) (lf 8458432923343948) (lf 93352) (lf 93352)) (node (lf 56988313) (lf 16793889441804) (lf 56988313) (lf 56988313)) (lf 33353319)) (node (node (lf 91811) (lf 16512033284112) (lf 91811) (lf 91811)) (node (lf 13576213061) (lf 34418272276) (lf 13576213061) (lf 13576213061)) (node (lf 8530729332999330) (lf 17614509198372) (lf 8530729332999330) (lf 8530729332999330)) (lf 34290392767))) (node (node (node (lf 9808650761) (lf 218447) (lf 9808650761) (lf 9808650761)) (node (lf 6588484109) (lf 23110641708) (lf 6588484109) (lf 6588484109)) (node (lf 16247378252996) (lf 16236078438408) (lf 16247378252996) (lf 16247378252996)) (node (lf 15195228749) (lf 17617463572522) (lf 15195228749) (lf 15195228749))) (node (node (lf 4464141) (lf 26210254864) (lf 4464141) (lf 4464141)) (node (lf 8737020457) (lf 14592978747446) (lf 8737020457) (lf 8737020457)) (node (lf 124627) (lf 16239836547084) (lf 124627) (lf 124627)) (node (lf 15195230769) (lf 8176268602279996) (lf 15195230769) (lf 15195230769))) (node (node (lf 14863981684872) (lf 51179616) (lf 14863981684872) (lf 14863981684872)) (node (lf 65889963) (lf 8882982927523924) (lf 65889963) (lf 65889963)) (node (lf 108235) (lf 34396987406) (lf 108235) (lf 108235)) (lf 32831091)) (node (node (lf 5299825134215644166) (lf 11566103679006) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 101959) (lf 15972892725286) (lf 101959) (lf 101959)) (node (lf 64346853) (lf 7331290688813092) (lf 64346853) (lf 64346853)) (lf 198921))) (node (node (node (lf 22722978441) (lf 217441) (lf 22722978441) (lf 22722978441)) (node (lf 31724755626) (lf 14591646017580) (lf 31724755626) (lf 31724755626)) (node (lf 32132402831) (lf 11700577260552) (lf 32132402831) (lf 32132402831)) (node (lf 32408718029) (lf 15966836646960) (lf 32408718029) (lf 32408718029))) (node (node (lf 21258769) (lf 16518890971176) (lf 21258769) (lf 21258769)) (node (lf 91699) (lf 14183613110336) (lf 91699) (lf 91699)) (node (lf 8600133718083732) (lf 15965762901004) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 34557252305) (lf 17618542561342) (lf 34557252305) (lf 34557252305))) (node (node (lf 15277104901262) (lf 11564224630800) (lf 15277104901262) (lf 15277104901262)) (node (lf 66419373) (lf 15971274248200) (lf 66419373) (lf 66419373)) (node (lf 47693) (lf 11702187873300) (lf 47693) (lf 47693)) (lf 13378667733366844)) (node (node (lf 6587436581) (lf 14589757521950) (lf 6587436581) (lf 6587436581)) (node (lf 14114132489) (lf 34415137834) (lf 14114132489) (lf 14114132489)) (node (lf 61198023) (lf 6274522836128806) (lf 61198023) (lf 61198023)) (lf 215327))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc793c9810cb2a1f38986810610739d8ead840c18a53560ff32d8f517a9cb2a7a960fb341a0f721788b97a9c1a27a949d326c89d183cc7c220350b342c91924568ead3ecc94e256893653494ce7ac94d527bc9ee0c6a0e5002c00a43b8fb1831ceda83149f726d8b0a27d60ef2198ad5831c73e83160eb2668e0d7f0cb267f060e7537831e27b60e30af828619f60531f3a051837c10208660db29082bd435d10643560d746490b1807c37a80760d31c8a09527be0c227b60c72c9a0c5833ca0a2818645832c9b229682463918af6275603726da0357f3c9b67f360c73e58d6a3e260c37fc867d452d14e45260bf2c38d063d160bb2c38f4582dc34a4c149ef4f3834e4f2479b1e689ed366ce92366a0457f4c7422c99fd182cc34e4f360af2ca9fd17a3cb2a7a360970ec8645156c55a410d19e45390414e5c3424e55ee33a9917f825917d366cee61cd82ce82986ce3669ee182ae08e3a960a72ca82960b3830d828c85e2b5609f092803d826cd6a3ea50cf2bc90cd825d18245750cf3ae8e7226c8a5a38f90cd824c9b238f89d57fccb2a7fc5fc31cd9fc1433c9d643390d6460910645791964628e9e3d98da63bd608f312915d822c0ea034803d821ce463a9608339c9fed801ceba8015067464906535dcd7681e607f8059159437d1924378a1181ece863a38b7d27dca7a27d507f420907d81dd19e42ed14e42e6073341899622e606f3908ea5516ca5a2c089b238f8efe0b789d5515d4560d3945981acb2a1d09e8d819ca6a818cc2a3ab605f298895a2cc605b26f8ad5815c98a243439f2ee839d41ad16641a5fdb7f6918d814cd66240604f3b88ede2df604b26f8ede38c60472c98ee61d08f91810c18a241603f26d8b0627d603b26d89f580dc78e27b60332eb8d2580bc9b627b510344191017ebcc923769fad80acd7635f8b7d809cd4e3568b7d808c2ca05b82fd7f9dfe6433601f3278489806d0f2805d19246360132c38d063d4600f1ba9fd5802cb1a3a0870e3da60072c68e821c98f69800c3de19c5fff3a0870e7fb5ffb1f388497fdd18245f50d346189d645990d17fcc7320a59e8d7fbcb1a3ae9fd63da9feb45f9fe746091957f8cbf63e050bf42f917d3fcd1823fc5fdf440910645b5fdb46490717f5ceba3bf5fd309f9e8d0e3c06a0e35fcf2c1878e27c5fcb031901b40691723ef4c133058c122925fc732a8d8d7f0cee63a48f857e5c37619f86662928c167e55fbf11b87017eecbca27a8e697edcc027d85fb32ec8c6d7ebcbae34a5fab196867d7cbdf2e4025fa73009fa5230cc0e32a88c20fd5fa702983f57e8cbca3965f9f2fd8d8d7e6c12614e84657e5c0b20fb5f9340c9005424d0ee4245f8f1f488497e2c3fa19f5f873ce87017e0c29e1a05f7f2fe8b7d7dacda67da4f5b3698f597dec7d600f5f771d989ca1e15f7310e9f3d009c37e00986117dbc6a22b55f6b3218cd17d9ca762925f632eb8c6d7d7c07e27a82617b0c07e7b05f5b0b582d200f4fd745d8fd57d5cb0e3d35f5340e8fae5135f4f2da8d8d7d2c1c21795f4740691727d0d0461795e772f18d2544bdf1217d48ab0dc9e75227c8aa2278ad5415d1724154f5b3218bda3348b4644b91724424f4b3d28aaa3d65f3f3008c6d1eec76a1ee5f3b02c8a497cddf2e44c5f3302983ed7cbd1764125f2b2f3913f0dc839d3edcfb644f5f2745c901934dc1222218d3611a5f230dc80822f483a57c7cb961d9805e221878a3928cd9408cbf631b4faf3eb9021446cb463ed911923fc76e02a88fe30287e57c6cc963268ad57c5c5ea7c4d01a45c90457c3d04617b5f0b3898e597c1cf263965f03048849a1175eff407903745d90353f4d0323f45efb1da80822f487b17bdcf7a3e95ef31da80822f487b540cd17240c48c3008848922dc8c22a988b57bbc86622e5eeb29f88493f7d0ee3f7508f455908d7b9c3720208bd20e8500f455900d444cfae4448b457b8c12e32a848934dccd640c917244b4d2f34b8b4e34d544f0da809214e83bd3fed1923fe541f2ed8c6906bcbc23d141ab06a802206b541b0238be60ef53c704e8ad54eed162459907931fcc7e4ee941e30b94194f0d16a427d14e4274c7f31f93c630a93c131fcc3230d944d31ecc7e2d28c79639c40e0ff98e57b7cb227a95edb1599ed732a8d917b4d7425d18a497b3ceee3ba8b7d7b2de960c39ec70b2803d213c7d21f583f5210c84e28788417b0c76a27a8bca1ee5ebf3298ca22b55ebb43d8c4b46090cd311cc4a2cd8c457adc2ca04f50bf46090f53eecfba42f5eb32c887ce21789762415eaf11b85917aaceda11b86fe1b35ea71f3890d7a8cee63e25e9f3b68f557a6c85e22b4d9b2c98e923b98f9215c86cd365cd9a2d68d95430ccae2b546c7422917643046c31b18ad21b05e970a282c60c34d132ec8c6933bccee3448b7d7a4ccf23458b7d7a3c2ce0c05e8b1d9895a25387817a1ca723a95e830af9e7f03f867d79ecb722d39e7701e83a979cc22a1845e6f0d8838d) (ReplayFast.packedGroup 6 0x2b88b1243e90ee8a1945689bcea639da26d8a1cc2e3ac628353894de53a94b653986f62b993962998e423ec90f67fd831e3bf93ca3ae827e81a94ed898e262533605743b909a815627f15c9ed5338ccfa338627b2888a460af625f2b388b9892c7c27da61c32b78a52250877a87060e7060803d066c30e064c192066803d536e25e53394de5368ade294a0e653489421de8b1243d8c4a89f89cd839e0e6892a25e53394de3418b0e89e891624aa0f6535627b89794ce53794da2b78a522c490fa43ba27a536a27f5398e4652d627730da105839e25e53394de4e5a276245895e24a9306535a0e60c780fe4f2818a085627753aa25e53394de5368ade2948b1243e90ee89da27b89c94e589dce3e5395e9b25e9e9989cd3963ac8ea630d8e76515a26f19d94c989ac2e63bf62671828e3186dce8286d62634e586768188e76532625f537a24a896e0e60d29306895c99a87462532f487b9893d0ba43f624b53794da2b78a5253894e63ec90f6312a0ca52d610b09fa109891c7ce2686243805a0d63ae8d3e3d98a0e236623f3248d2988ec77688dce3680b6233341898e1e388b588bd0ba4678f7188ae0aa27562272c682723a090ea4688f6587ee1fa4676223233a0763d9621f2918301886caca22f62170f48e9630641130258111884c742883cee63e1500342e9001882ccee21888ad881ca963d962032df886a354890187fca7284c61fb42e88d587dceba87cce723d946bf1af8ad5438c9b221288421ef87764388c4a27361ef00c825187ace723da48fb7af88fa21c61e71f38905878c86622c61df1f088d1876cc3a875d0e644861d304182190a3c29a0a361cf3c68ad542ccd3e42c88cd872c3062918ad23e45ebb2b78e467ae61c7236a0763db61c32748c4a43d8b11372c8ce3728fbb3ee915186fc28a00f61bb39ca1b73ae8f6986cc2ce0bf61af2f287b186ae08e2734e6b2178901397ce6a2d48e5d7cbde6e7cb85f9869cb9279b61a32b78e3e7aecb127ae89d5867c28a08c619b7af8d91443c00a44361972ed87b1815e0563a760d30208bd20ea60572838801814cece3e05f9b8578f817dac8562335f0301f87b17b2c85e24158e735087223dc541b2268ad5460c7ce20e517701b807627c51730a6809f0278a490a3c28e00f4d372e68d35459cb2a7b251633a0a0d1455c982814514f2c8a0550e3cbaa0e351332c0a00d44acb867da51170d99f99230c37a230510710298e5420c4125064b330da9f010edc3660ed46030db86010efc3660ef43bb0d983b9119c36a119445f0da845d11ac36a11a44630da84611e0c7661e047871d987851e2c7661e2438b0d88389234cb1623449d726c89d5273c9b227349db26c89d92c4cb122cc4f6b2c68f690bdcb1e0bd4f6f2c68f6d3d9cb1a3d948df2c588dd236cb1623648cf2c588cd235cb162355063420906143ad10643a4fc74558fc5439d176439508b45d9089402d176402510b45d913140bd14e40b4a134598a1143bd166458505b4599059429d182429506f41b9129425d06e42550c743b90c53fad0ee3fa4fcb43b8fc92d1d1722d14fe745c8fe52d1d10a2d1510f4458b45439d10e2d14a134398a1143ad0ea28450e34388a11864cbe60f0c3660f0605f2c4a05d7c1cbb27c1603729d8b0680d618f09f83013dccb1a3dc5e8739d9e851e6cb0a1e65fe32c99fe1844ca7e8445ea72609ea57e9c3767e95f330dd9f31213c3762135edb3039ed97a8cb267a843ab0dc83a90e9c3720e947af1da87ad1edc76a1ed4e3326f8e3108cc9c208c43a30dc83a10e6c3720e643f30dd83f10fdc3760fd43ef0dd83ed0fac3760fa43e70dd83e527fc9b627f49f326d89f127ec9b627e48731dc88711ecc76a1ec49072c889051f9c76e1f9448b0de8489242cb2224249032c88901243cb2224349132c889113e4cb263e44f832c98f813e2cb263e246130df861179cc37e79c430b2ca83090bfcb2a0bf43032ca83013e1cb263e14f8f2c98f8d862c732829604b3a1a0497a5cb2a7a5618709e82bd0c3cb2a0c361831f48a4985fdff219e617b1f389862126177215888985ce02200f616f061a16b0b3873a0c1cb2a0c1607f81f8ea5859cb5e31b616309c86451e6c9b639487997f8ce8e7f8615f3948e4e8094ce3338a079856cb221f38a49808cb2a8086157272981d854ccb622d50d339290d142bd10642b50d326c8b021bd90d1853d0d6462614b2ee8c71434cefe09190d13aae08e3aa614705b817a00f614381aa10984fc84220f8bb22ff8c6d840c10220f4fb32c48b320d2831e3ec89364c1a1024f2613b39d8ea584dc31e7f493c984cce723ae8b021bd8e427b88efd83cc92a83c53bb4ee87610e7c3720e7612f08da03984adfda1d8612729aa12330d8ead847ced63b48b7d426d166426611b33e8ce22df6117266a0dd844c27e04082bd7a9cd6e7a960b30c6a0b1464ceae456918f4648b1a4638f69843c27e2ca818608582fe03480ea0b19ec54e5d396537610b)) (q (ReplayFast.packedGroup 6 0x8fdc1228fa631f2e4a31e8fc54eb3248c0e37888ee53a63f30169e6d8fbc8227be63eb323851a17ba3e740d84658f7c0928f763e315c84898f7cbe67c4c52217b9f120ef63db2cd8b3e33550974258fcd8f5c12214384658f4cd4a3db63cf1f0892a234566b2d78d11597d66a597892a59f56572539655596c92224b9659595c936256965559ac91e25096698f2cc9234861a735787da2405b4f2c1885e25e8cfe1e888ad6cdc48e6c69b366d384ee6ba9996016841a86963c7298892a2c463c32988ae62c44f5b2e18f598efc98a3814f6724d8d3e8ee8f662818a0e2c4a24e23363bb46791a242e91022338a022c463b729e80ea09382bd8ecda166e684da7485b6f3278bc61398d2943fd14a43f58f32c28b0e1ee58e32f08bca3d258df638841a103842263758e3638841e10198f1638db6e63863af6eb84d268d63ab2f38e616f0e3aa6f09a5612f9d1d8eae3aa68984ba66e63ab13484c66e863a701b8119436e3a643699f212a99ad436c4b643663a76969bc61299cb1128c4a212b84d26e344a368084a266f4257004803209563a3299894e8a759933769f6100ac02a00ba079018c06201a805a6645bbf15983e9418ce464185b876ef9a5212f9d19436c4da6e141af2c28e5206ba02d418e0ca09190da41886316dac6226da5bef6eb99ca1339bed7f7dfde3ab5b6f1049b6d8e7c0320984eab3918ea98e6cbc644f63972bf81520ba63932fe8e998e3cb0a33e8e523d1638b319a2918e1cae22c463832b8894e2c4637f2b889422c44197067819600f61d78758c3d8dec07a02089f18ddcb4e36463731e3a2d98cdcf528cd8f4d8dbca768a4636b2a388cd8d9ca96233636343ba0658d7ce268d6cbbe396635780ba03a01f82518d4caaa2ab86cd8d3c46e13d634b2668c6621263470f38c198d0c99a7be5e9730483f5459de960a4830e4598ace1f789050a4ca420a4890621b803d243c90e2428a422b3830d7f3ca767f3633f32688718cecb5a31a61478c1a1458cdcece3389f998cccbae11461478519ec78c1830a0c182927b1632f81e8f8d8cac17205f803d035c0ee035803d8c9e04e35dcf8635d8f898c8e0d2114631f30f906e405631b0fd84518c5c2ce0c163132898a42211630f26488418c2c7de06089058b6c1068b663070b1828a0c063035378781867c2c686762ff3a9917e3c162a72bd82468a962fb11b84fd8bdcc3e031a2f33f291258bbc2c62b562eb23b89a18b9c85623561bf0b486115a6c29286f55575a68d4655550eb43a8ead3aaca5a3aa89d5417cb6a34a462f275905e18b62e37929d861889bdd8b7ccce3c062db319899a21062d734285058b4e2d28b6a2d671f84d267a62db12484be12e99f18b5c4a21299a158b4e2d26e699a612b9b818b4e2d266884c66e162d3126849666b62cf2d78e618b2dd2a68c84ae72462c701ea2c32f383a98afc07e1ee601b063821520acf728068b11206c82a2068a492ffcbfe2fe8a498aecade27562b782389d58acc36a124838d8abc4a212e9c95463d18e2c462ab3918aee88a62a739da2298a8c77a274614f8539fd581fceba81f8f698a7cea67f7dfde2c455df39c8e76577629b00484898a5c47a2df50d72968e3e2bca229417d0d6417503740d90498a4c7ce26088498a1cd6639a518f46390f1099cb0e34188ad096c26600582598a0e24e236627338f8ea589bcd423dc626304b803d896c1a224462432f68b45850c8ee26961373ae90d179dcc9e79d610b1dc8ad583de04e3e060b739c8ea5318cc563188b7d815cc922df54ef3b986c953ac57e36454e712186cd537d0964054d7b74f89ca6c94d7335e8d722df54db80ea02e3d1824e533cbc21ec54b70b281960bf50b330a8a6a39c88561f090b14f2cd3e3aea0168908f6e05687060c253971f98a494c1ceaa273516f3a790eb43a916d482cbb234492072d78e59224d20a481939653688920a982ae093824a537831e4f2a0b6808803e05e8205224c89253394de4e594da52d94e62998b0a29ea03a38da27253694b62c2939629ea03a27c8bca53788925398a6645a909e4c1a10a0af4893537a25a22454b753794ea4e594e652d8a6684ca13653b54e33888e59535cd0633e87b14c1d4ce1dd89ee5368b0a22494de4e580ba03f80f64c187b22578d0620187c253594d325ea0f5532cee63e44fb328f8849224d4de2ba89ee53894e62998fb243e90ee2248e3689b9395224d4de5388aea5398a663ec90fa43b89ee898a2824e594da81589ee04294de2c294e22ba94e62998fb243d8a7a80ba286534894e1dd90fa43b90a643ca0160a986765328e763ab8c1e2248cb6369a14253b8fa63d98eb63d14893224888a05288564c1a17a535628f1f389018a1d4da53794e22ba94e62998fb243e90ee27ba03689860574e594da8a08b0a5388a7a53789f280e94e61dd8e36299a286533895a30aa05643e8aea817628b03782820af628753794e28a094da5398a662c2939629ea03a38d9fce534894e) (ReplayFast.packedGroup 6 0x1f3a6070418849980c2f22354b7b2de8e5997fc21a23b8205481cb4a48165fb13e8dfa08656bf5668e465af65af2d2a5ad97dcb622dd8e9a94f65f32ff8c69244cb621db8b6e1dc891197bc21a081a5eb063899d88aca5a88a65e75ec977e187983d894c08289465e33788f81638d8e21eb65df01e83a5375ccca37565db20c8c79975c07a96265d33a58e8a7a465cf0f983ea02b8c11972ccca174814e68a47d71f59f65417cb5241765c730a9e3d865c81e86565c30f6867196fca5a82465bb2398ad596dcbc60e9654b2b59ebe95265b32eb8c6a96bcb5a34840e71f580e621165ab2d38b6a39665a7964a359968c0960434ef739c8eba3bd659f3a48f8d966ca1a2b565970f18585964cb522da8d218eec8562478d4a8ee8f718e1c91e8e1658f312a091962cbc60ea4ef73bd8ea5961c18e7b760e705da0e5960c18e084657f11d86cd1bcccce1bc8ef9166c3861669b9995ecbce0e965772ef8e5595cdcbe72584ba6e4656f35b818e242656b2c887ce7d9656711b8589958ccea2df655f333814e223655b2479615891c8468918841955ceba46365532f0a2bd953cbce396654b36188714f1cb263b993c61b3559b38f8e42566654745d82bd950c6e23908efd58bcd468b94cbf3908cc23be4cbb32f8cba4394ef745f8ef555cd62e3908e3e55c562f55f8e4658b653f1db89ba292618729e824a86161ab296a1a994ee53a7568df6758653b37f8dfa75465376ac862269265332888a463a49e8194bca1628c82bd94ada322729989949e526133849a733652774e84b6720423309e8231948c28202d64bf05f87d692f651f29f8102838601b262a01974ac21237b85916c5dd1674a89ca6c560db287a0d9946c7d602d6517212883e2ed87b93c1c73e3c1a09a532651329f82be042867d821ca5a82140cf255894e2489361032c0ca00080cd1dfc94632f877e2224ea33a88a063ac650f39ca3df34fa0773dca0768b961ab86a8eb18a8c28203882bd879c73a7a360ab261a1e54e2cece3e18d7628881ad4b6cafa1dea0a92bbc2961d183090d7cb1a80590de2a4a1e90cdcaee8a8432f0d7832e0cd92e10d7d38a0d792d9818c40e8f75ebb298a06123ecaa623e58132999eb951ac31a604546351894698f5c49a8f5565f595965d596c93659658e73a098e5942c28a0bf6403105a401941ca7284164df2b7a4dd664cbf66645bbf3039bbd455cb26455438f0d8838d230c566230479b29d87993dbcd3e8d98f6d813ce8e3a1a04e8098f897d9c9b67d960ab38fa0aa273650324a87c223364ff2b588fb04c88f97b8ce727b89fd593ec2ce2ca8eda2c38ad593dc0fe31c64eb264a4e98e8c76a2dd8b5629e8e5a80b49133638911706ce7663dcae28e858df266a4e9441d8de70691066dd841663d64f30e090da13584a11acc6b22b564ef3a68a49939cb2626e876e4a7ce92939426725e82654a2d29e24789424a2529f4a7892a4a142671da877209964eb1da876e0408a7e20f5c1b637991e6e8840270664e70a18a49938c3424714c978f28d223258f81937ca522c4518326091818f8cc1e3804f071cfa20d3becefa2a28f05868ca66868581b04b8caa8f8464329c8e7609ca106456906619057975e5a4de12e84d660664df5e384ca5e964db4cd9606935c94a57b4d630cc92dd355cd623558b7d934c8a27be539b0ca9399933d636932c31e50164c7003801206c64c30df837a1b45f130249f11420c36642064bf0f280b5615c09a04356f328e8a1a0af56e75b996f15e5d85660284c25e564bb0c6944992dc33e0d3938982ccb2a82c64b3196a4af30083e992ad4565c6e4aa5cc973e12e971992ae4aa5e384c65e564ab12f84d2602580360997661269801926cbba112a3f701c83a110fc43e926579f3f280c15c0c49a8fd54f322194f15b9d6e65c084165e756e710696e5604c3120c793a15bcd78e5bc841e60464a730083f1928d4020d09385927d3fe1de93f1926cc02925c09a0fc64933228465923d52a922c31e4f4648758f97bb0c7940d5b9c4225b9578302983e55bad6ea5ee96f2100978d5bad6ea0ff840a5b956eb5ba84165e057bf3218cd5527c09a0fb549b02683e540dd03617c546f51b949a5e0841a5ef549b10383fe5e7546f5e3981210197b9518cb222c9946251b8b222c99462351949d518cd4234f946151acb222c994b251a8d4a526648321d899d91fca6257a647b0c6a4770d383464bc646f2caa46d91ccaba2ad86c991bc31a0d393bd91ac31e58e640b158a409919c08e90f646330383ed917c34a50043c302383c1916cb263e9645702581b1914cc8e119644f36c8bda30f644b27aa2bd911c65a1d56443024854e90fcbea0ef643b0c7964190dcc8e8f9643333d8b7d90bc3124bb642b2f983bd909cc3e908d06e40a641f04985168f9e3e6179641b51fa4170c793b5904cc0e7cc640f079a3f5902cb222ca812e02981b1901c12e1588489900c4928ffc04e79b63fb02c80a6241631f2f6a31d))) (q (q (ReplayFast.packedGroup 6 0x546c9425464dd72f087b9171c5c637561ab29ea28a27c87a600f615303fa5ed825c98a96f609327ca1ae80e5eaf1cb9ead464ce72464608f2c38d1e9a55ee301e83994c1c03e7d68ad604c82094b6cb0a26d8b263b69f5a00f8ad604c8205435c102435479f29f824e1e7516f266a5bd43fc2863a4873643894ca2c98eda26d8b0a29ea4e62929f5a30287e623c8ad5438c37e0dd8671435c28292f48d3081821a056891623450cf43f8dd13bfce4e8994e9f102a4650a6c29a9704b1f30b85da37449b30df837a1b04797393a6911e4c99208646f330ba2b63a8459b0c6859a0c7963d166c31a2c786f216689b238f8a5a51a87920c796363a795c209d8e761e5897e264961257b87c230a916d1e5ca5a38f8af21e595ee30a8efd1e5ca5a38f8af20408a7e1e54e9f0c687920c796363ea859a2c7957609190ce8234cbf19d947e27395751e4c31a1bc859a0c78792801899651a8e3e55da0ca312915e9a3a5be51f47931bc899651a859a2968e3e2bc831a2c7810229f87920c795c209d8e761e5d0e23078e9e32f915e08da58d1e4d46a29f81021bca4ea265859a2968e3e2bc89c60c682860af8e5e08d90d68248e72312915e3a88c1e21087921e5826200e822a0c79642812a6b93bfce9e4c1915e1dd8c4a7fda15282482de3be459b0c6946a1668b7b0c79621166c6f20c68b1e2c1859a2de8b027b892da29a831e55d95c258d8e421bd827639da13a30aa2fe4578cb67fd8efe2a490ea1f0a6965845ee32c086f22de859a3ea831a4b68a6a0c7957639086f67b8a08f7f096412dec9922de459b1bc831a2c789961668b7a2c092da29a831e55d95c239086f684c827639da13a590915a4579ff63bf8a9243787be1f0a2865844b7b7f3824e2de459b1bc89962c1a3a20c682ee0a186768ed8b022dea00629aa08e0c7925a55d947e1bd9ee25908e929a18f0622487020e6859a54a608f390831e55d4ef734385052dee0368c38ef62ec8b79801c31a4b6c31e57b50d32c8885e6d3a1a67b38ad68c29f593bdca7a2c19fce1e38102092883e7de88669aa4cbf836a1aa20f49cf832a08e98f48071f0891a20146f30c686f20c7960658889ce58d8cc232f95c239d8a5a38f8b028bf82de4354cbf58d8a5a3bd9575273c6f20c6831e5888a5a38f89b22c096060c493a22c789ce570827639d8cbe266810229f90e23078e9e4c1915a1dd90de1ef883d32fce765888a5a58192da57b49cf0c683124e8a6ca2968e3e2c0831a0c493a21de89ce312915e55d90d29a38eba51f964203fa64a08646f30c4831a0c793a258195761bd8e421bc8faa58d8cbe45e9186835a01643ba63e51f8676570a00684e8ea25908a029829612248885698488ce54a8d3a1cf9ea11bcc31a0c7957639086f62c083124e88a7a5818b1e9b495c209d8e769b6915a45790668059ff680186f23bf96422248a92825947e03fa6e29b590dd9b8c7be9b896121f0a34a57b66e32628219825d5c20fea09654a873e35a8f0611b8e8e162a6df16483f302983f19b6ce4284ea6d729aa6c99b4ce421bd8b020c683124e88a7a26d828619d947e9b4915a457a0d67fd9fd63bf96422a58b263a487363c18a4a532952a1ef8d3a359961205888dd9b4ce429a3a6c99b3e18600f66cb84595ed825c2761c7a0959b1cbc22efa02d9b0ce4284e4fbb0588d463ee66bf29c8e7643a5ecb25f9ec91cac72a54666bb3a4873680994c996fc0fe0865fe786e9fe696f66b7440a3c59acc7a622c66af2458dd19aac9921e388b19a9c2120868172025803d89dca6a89d66a326582199a7c99622d609b3a4874a826669b26582119a5c85e25f88b986ac77686a6273296a2711e7c79e45da37a021624b246a2499a4e02a98d65bf2bca5bd9a3cc363a8630f1e381028c3668b28a8ad59a1c9962c18d0e22e821222d821a218886621780961e881b281e8f0545fcea245f8ef99a0d3ba3a8667f80d878e040899284f60ef7d6a0ed99edf5a2b56677218848632c66732b9a66f299a29d992dfc29928fa999acd6a98d4fbb3748fba23665c33a4a5c17e8c9f27e8a039999c99a384666311b84f93accc2a29a90ee3ac8a0e819665f08a86d5996cdde5326657359a6451b8c6e232f66530a087d5993da3664a81ba6af638b042a389860ce96860664b3e78dee991ce921cd94c91ebcbc21eb5d771f38986945504375d9b461879bcd155d04215553072969305990c3c6114663f30b8ea198ec6ce983ccae21c623b7b38ad55afcd3a98d55b330aa505542ce4238f9509566d6be56695b17dec76e7de611f847a60d3acd0ee4268eb288e880198dce921d28f91222c856248888998ccc66381662f1249bc998acbae31a6627420808e7f2609b3e1a09a3e46623394a039987ce523458f553bdd63e3ea8afa3908cc27f08ef6590661b3e59fc133ece5233e8f557b7c9867b7661730a89463746613248816258b500324881620bd900258b660f3d48f4e3939e91982cc1e30a95ee2618a76) (ReplayFast.packedGroup 6 0x2c8885e25ea1a60bd480b2c8a0a11e9c7a627c47c72c8885e25ea1a67a68cfe3398275171c85e25da28d166c73e35d454f2c8a1a609d42f76d3a23909dcb7e7b3a059060c85e4554177166831a51a8182171817602e80fe0c795760ab947e30d827658882c339182c109dd47e30d925a49887ea2c38a7a80f89f238d8e4e394877609d87be1f0961225f885e39a8d720bd8fa631ea58d0bdcb0e81c427729a8ea24f0880905dc5c629a831a0c7957605d962239182768a995c109dceb609d42c38328c4a4578ea109dc31a0c7957605d9622391888a58d89ce51f4177171946a060831a0c7888a58d8c2a49692621668b0e86182c205d8676570827639da066456916a3fe90664528eda1f1824e203952a1c782f6191815a15385229ab82091f1ca7a19d89b627c9e828a2a1aa1e98a3a83b417751a8a7a838824e0c6831e060925a498a1861f1817658447c70c6946a0c79262496888a58d85c630a8a7a861947e838824e1f0892e1f1880e54a417725f885e8c2803e05d82093adc67651a4cbf256a285222e6a2060480f8ca82051f1c5b23ee45c70c685c61f1831e55d95c258887cb3918a5a8a947c78aa85c651a831a0c7957632f96351dfc93657945c751a81820c6859a29e85c61dfa006040a4ea264a0361e3a13e38d883e31587ce496926648d924a2998e7624d8aea8a7477f171946a29e818219da67e80145c706085c6801a37219f45c70c6946a060859a2c3899634182868ed8a7a80181021e3a18620f88ae2199f7a11fc31e49641830c6831e58181820c7847e0c69576570962239d92d9060c31e060847e51a831a55d9622391a0ca312915e9a3867651f447f0c7831a58185c60c7818229a87ea11f859a0c6946a29e8b0a495925e58d95c20b08afe30a894609d8e763ab8eb24568ffe46690aa4519066203952a22296421c991920d78f721918a963b28ec61f287c61df90e64079f8a90f488b3ad867d203ce7629a8c2a3ab915a41982761c782f61918522153a615171c31e0608a6a1fa847e166831a51a8a7a2c295c20b0827639d880e59087263b6888a4568fee84e8e3680ba03a01f94d608d85c63d5488b29aa4bd203c31a0c7859a0b0847e570925a498818229a87ea51a8a7a2c28ece2228f96536a5323388e3608d8f5284e915e3fc85c511fc31a0c796061668b0a51a8a7a0a1a3b606087ea824823619d831a0c7957611f880e1fa8c7a0a18a7a2c289b6498925a51f96423e9963630d82c225190b23ac988a5848ff617188023b68f4e3d48892393a5d27a48dcb1f68a49203c47e51a859a2c28a7a0a1a3b606087ea824823629a86760c6831e55d947e59082c239ca1224578eda3fc85c633e83a6200a2d622448031bba395171c6da1bfa396224447f1668b0a51a828629e81821fa8a6a8ed86760c6831e26d8b263b38e92939925a51f8a4a37287be22296362518eb242d91465af85c658488921f787da400916a427880e20080ba1dda18680b803e3938e5221b9e922df8d7211f8cb1400c94651f8a7a3ac9146171889249687ea26da68e38da02e80e9f221ec824a2f0803e21b8ad604d84f9222cece29e8b0a2224eb7831a151372cece29e8b0a1fa8c2a30d91f6520888b3e59f9a53641830c690020c79606590957639ca0aa0c6831e5818afe0b090025908e7251a95ee29f8102496926216682ee26d8b0a861879e37295c209d87263b6a1163e996368e8915a428888a280867e0608eb65848b22261930678090d61d54eb734fa22e7da418329f8102496926224589225848b2285e93060a0818210ea519222cb0a841a13a3ab947e38da60a80b8f46584877632d8889372d46a0c6831e57b859a2c2879a26d90025908e7229f8102581828619d947e9808a028bf8fa658da5ee30b96122488d3e2158dca8888cb63328eb63d486fe224660351a831a0c795ee0a1867651f859a1e689b6400964239c8a7e04096068aa963630b8eae456a0d6805a5ee584892234f88569808f7197bcb2285ea3bb2ff8c6d8aad46a0c6831e9b2623796f867d7d9cae28ee50030c6831e58195ee55d9f665708e76400a0ab58892db296a2a9400c31a166946a5819f66845963657082c20408b0a861879a1e7a2364b682762c990d654a871e4009612060a0aa0a087d621a80294b6d25a49892d988dc67e7d9d46a0c69576581a5ee58d9f6632fd6223918cbd7d9c31a51a867651f8a7e0a18e921668ece2c989b62c29f6685687be58496be42d90ee837a63e204a2355afc9229849f6a5af95291bcca662b78e461bc6687253a5598aac2468aa65ef98685998e3e24e2c4615f3b38f968e3a15e970e04a809658f6a882da6d764bf3fea0160d782f63dc87be1f0815a34e914e58463a33fea0160bd8f720568d3a34f9ede584610730ba1058bfe11651a60031cba001804cece3e5a011882cece3e5a38e81347930418791315cb0e264810680d878e3938842315a20a31862b780e89fe29d9ef9813e04e3e1628724a9615)) (q (ReplayFast.packedGroup 6 0x83cca6283c670f03c82199c2cc9e901561f5878d4654e67072c2a02d958cd029585f772e287fa7dd6703110a5799bfcc2e9bf411b01c81199bfc9367f766fb2c388098a0e3c61f0a28191dc93634fa4759bdca7a8089ff20b39e828a8a09d9bcc7227d9636746790ba89261f31f0892e34fa36687c579f011979d5aec2465ae66ef3659d695aecaf65ae66eb2b388ad9b9e2521145507224834e54166e309fa1e5730c1a285a5acf3a08f716addab6145852a7305ab76b385126ad66db8dea2c17fbdf3a7fb62ef270a2ed430d0c21b55f573899e71458c272458505f3b49f5641755f301495f10bdcb060bd66d7260a28d3aac2463aa66d38e69f2a3d24eab2bd8ea98cdcb0a3b3a3359b2cbae3768d2514ec53a024944e0598fea40966bb29ea02d909c4122f987fa0148b9a4b69082332a4257ddc0667dd66af0ab86899aac076533669721f81e24d253ab22189ca4ea668b3428f51537cbaa1e190cb537838d0cdd0ca0cd667f5a68a49234c7c221588d1957c7c224c88d9871cd4a87164df215a55d91de4769374a0f2a58a0d99cce82985518f299892a463a3ce83590ba43c919e2c48a8a87a518f2998e722a58a86463607f38f8e7281f62df2c086fa8b766178f18d4a984d0f2835a016881e206940660b2c38d1e3d450cb432a0d689266030b38ad51afc6ba1af65ef1ce8309978cb0a2b565bb2ff8c718aac27e808a2aa822658f329887195fc8ee36563bb2eea3b9952d2f60d2946557ccb8e57c65470b38ee61d086cd001cbea323853e00151177c990325138b3e4454c3b0efa42230e622b65a9e5a1fe9e2d6e0ce723dc58cb2eb8d215b4cb061e388ad5aece725144af32bc8e3e82055af8b484f22245453391a22950ec37e0de86d550dc27e0bf529f04c81a5072c1ca5148e4a50d41cb3908e4650e41bf07281be62b42832c9929d027c282027559b12d9b8155cd572593962a3929579554d8ca0769971542d59a5b495ae39296b942ad50a42a9551946cb263dda549821ce72821650f0bea5b9942c03e7d6a57d93acd528a3539703481020aa9395929c43a9295f9797386627e564e72e784da8fc536b09fa1b14ccd36a4cc64d701b826161ad86a9739c497aac2ce7aa4a0f28388dd7aac73a7aa64bf02c83ed4dac34e4da647781690f13d4ceda1bf8f5145dd17682443030a583017d4df52445645f3de8582365643f1588c027cc47b72ed87b58f7c48e34a446b0488c8a11a63b334388b58e8e1b21d563979359335436d0da0c683160c79335436e47691792ed128d0da12884de12c99a18dccdaa5ef40070ef800611962ff2b4830d83dcd6681ea0f58becbb631d62bb29f9f7a00f80e220f54ab52a834e52160ab062898a82a62ab080a2a70b182fd8a8c28205e82fd878c10229f8b061e39fce264879e20f824a8789f794b8c9228f752df4b792e20d193a14b7c34a0d392dd59bd5ea0d3966d8a7c4021059c25358e24626a432f0cb938635893a18a1d9461fe9dc589cc7d2211626f2ec8e59798cdb236f9e6188ec01288e6267248a50d7d8e5ae7d8623b04b930588bcc1e3ab5fdf2999fdd415ce4239da6712d0e5ce0fa8c025b946037c990560f08b4218050972e387fa03290961e061cf96d84fe0e661ab46190ee89c5e0b74c9c4a103840a0ff9e0a6539bce84fc072848cbba0e9610b27089b609860ef3d0a1cd36be0ee7568dae75360ef36d8db278f60c729e824e95160ab09fa0220bf82160b1a089828c08a01181ba03152db2e390821e0908a40744d713592d960ed23660e6073061a189816e0d680588d580fc41a8fc600704781556b9c09214883bd66cc09a10b8119018c0626b9998201999b16b9c0560179ae5135c4d680184ba12f9a59801c4d668a84d28ec44d713584da1309a154b6e0064b699a6137a3b14b6c4ca4b660076e999be1319bc57fbcc124e55f9b1bfa2f9094c2260945f8b26d89be3995e9b1c5a26d6d3ce923e448d723688d6283a2053e0cee63e059af2ec920631d56bf55d831e4f754db19694d958bc0462e1888657cc7fa1e05513139a589536c57610a83e5028c0a202a8a4a0ad8681258c1b63fe95ee2589635281ca067fb4caf32b8489535c92258b48fb2b388f93fdca528ae42d30b48ff5295ce8a8994337295833539aca7e8a84d370b1a5090a4cb0a536428b0a282910dac36a34d47c738388a2380454f2178eda9308d0625e8e6a1f18f562f2854d532cd0e26388b94f0c73e532530713fa5b613c52db13399ad497e2c69758f55495ceba3c0523727089be1844cbf120813d1dfc77e32f95f11dfc95a1df4e6b3bb8d522c8885e25ea68a39a51f73a4874a438a691455cc5a45551933b9a669457ca2619c51573138b7d439c15a8f350d73948f5542cc86604f50ab3919511428c9ba842509f12b9c95400d00e8fc4ffb3fe932625995f13ffcdfa9784ffb257895a4ce4ff718182313fbc18e3eec97e3b2c85e2424eb73478f55273c3ca948488b0f785890bdc9b6) (ReplayFast.packedGroup 6 0x8889b6188862a5f5976e4a49235088d7ce10f94561d78ba60e290067c98a5e2fb97ee113843a5bb97b60238bf218d82220ed851e5f84bf328c8a160af86812fbcba65f3843e0e290163ed97fe180875e5418f2e5fc8dbe44a8cde5fd972622097ea37b94c1297c38a405906e3ed90123f294565ff86025418f2e5fc889226d823652e94be5c9805a2978dbe3348cde2cfa1c230f4a5f5fb844e10e96ee5ed81de023835a030443f224841a0ff84165fb97b65bb843e196875a5f8475f26d875e3928e4253f475f5318e3e52e46035f684ba1d78891088df2651596d626b89b618d867619283c24e494ba53197d62fc8bee297860208890e926ec9be26e8bae8155f8b02281ce0315e773ce9e7525aca1696646c71e086c625a5f7f4098fea05a5eff1259a5912cdefe7df99ea12c9a157dfc4de12d9c7d7bfda2a72384ae7485b8f7bf84be133849a6e35eff66899be1249a01668c49e13099a17afc4be13397a179dcbbe7e25e4329f810a7fe5b736dc9a82787888278a5bd71fda69523dcb2228a88f62b55b736dc9e4221f9aa96dcc87a2219a916dacbb239846b73eb9135119cc8e14fa4667bf84651acc6b61ac41e301181e203159b33a29f7d53bd4ee4e8833a4cd54ef0cf92dd537e52a68752230b394ed486d2220d392191e1c7fa1e1459b3b985994b6c0524b650970149095153cb0e153526b01a9269470c1f647051c72be91c5273c0de27353c701a94dd4b4c4be80f436b12d83691e2cbaa1e2524f127924d4afc4e679d52b7324a6c94acc86a93a52af01c99b14a8c43a92c529b387a26d3bfceea3bf429b1d28299244c91200748fb2af88f94a5c0729c0413b04ea60d32bc13a32b4267099801d4a4c676096454f099854d0d7ce720d7429329e82914a3c2d64f1436b32283694a2c1068d24eff3a28efd4a1ce968004cfb2c28cf91e2c06a1e2527b09fa3b68514a573ba8a5549acbaa8c0838d494c57e904524f145812692452471a89ebd48fc61e1899bf51e9cb061e94d7b35e9d6d48ad22a48f9b9e1039bd548fc4060ff9d4148adc56705841a6dc51d36da9af1473c91e4d940370de801200d812e7b151cb2e7a3fd471c92693740fb29f80fa0af51c307c81da68850df18a9d6d428d46a92da4a1395cb52859401f007831a0c79261293c176436401f0078a4e472833e4984a4f395a1aa09f801e2ca92be493877226e92624b38e727fca6e282ba5f648887062938a7a29f810e35292ae4a4919e81f90ba4b1a24a4a84e577f4a1a92dbd0b6466a1f12b6ca96516430739d8272437401f86a8b2a0c1801e0d3a4e209f8a7a7fca5f5236cb0a4aa401f4af8ada0078b762d592aa39583063e7834e494927a38f88da48683429b891c52b6c30642848db4938b6e2d888d9007c34e00748db1428d4a3679e69043cd4a1c58f71007d24e4af830604390a22dd8b563958f9e0078a262db8b62494927a38fa1e6367921a3529e69043d2be299924e1dc89ba93e834e043401f00792be493834e299810f49192528e190f6312a0ca48a401f2b683064af924e1dc8b7626e8b5693e8f9e395801e428834e494927a48f8e3e3ae892a8f1a1a243d9ff689a9ab1007c8da1dc89ba93e8ada0c192be299924e00789162638b1243d9ff604390a30d39281043cd3e49a92b280392d1007c8da0c18b2a493876a007876e00b883a20f9ff297d827e4708d3e428a16e0438c664739269470d1d24a050a3352921a0cf91c1236d2be1dc89ba93e83062b6876a0078b6e1db8b6200b88da4288d8a367898e20e883e319a16e9ca810d428cb762d58e563e78a661da876e79a92b639c90a246691a243b91022c4891688b8839428e1f60d39279236cb764af8b561dc89ba93e8e560c18f9e2b6924e2369e6a4ad8e72428a6128f150a34a5928d236d2be0c18ada299924e1da8b6e2d88d8a367873a23690a237688b5236c9162c490f2835a31605688da81687c24a650a31cea3161ce877226ea4fa3e785728d48e1234387010c1c2ce1da876e00d802e1d08ee64288ada8b9a06a0c18a26291815a884a0463c18faa34e8dee0698de6377883a9a792be29992864a2a38d9d2c7420b3a21e3c162e71dc89ba93ea2e60d392458b9c7428c5924e4af8a668e190f2835891e056a2e634ea7339cca0454a1d24e4a2a2e623687c24a16747884a733291a06986ae73247c513338f8e7286a91319d0c6ea7ff52a393e92a19cfd0f2862a73b056a0599cdc1022114f673788dde6a481c27534ae32b888563ae8f65881ce8234fa2059ccc34e47852bf4af834e49c672f3479f999cac03600b936a9b881a54b5c34a4cc52b74ad8e3e4b552b34ac8e3e4b4529738f92959c9c44697767230d193317aece767ae624f8e0a24e89266bf09ca6bd473c33e47351d30cf91d19c7dcbe74b849e77b63b3265a3b193cc9ba1db8a7a0a044a393c84a19c6cad23d152ab3b690a1493d2aa0d3924d9c5ca7a27c50a32ca82ce428613f112a13d9c4cac22ad8a49)))) (q (q (q (ReplayFast.packedGroup 6 0x12684965cf44b312c97ce5f5849a7bf57d75f39cb21319a015f3c4ca133849e67c57bf26da5e15e6c39a01c82053c6cf3a3c697995edc98a241579b38ca1195e1ca7a5da576f261a0dd0c9db8e0c9576b2c2a0d29b6a7055c9cb0a27f56ff6bf84ce66156ef7249a0a1339ce95b5d6d612684b66c756d7662849e666562f9b6a02d566c49212f9a0d129dbae72584a668d558b3248dda7e743270c9953f54f84da566553f66984aa67a4bdf0488bde9395507004a39d53fd9ca6eb849a6e454f701c839953cdbee13084be6aa54c72ee8c6d35fcd7e3a393c13b7cede3878f91530cbae96e54bb2d79f4d4baceda3adcb0e3ad4b6f2db92ea0d293bd2dbc3160c792fd0d5ca7e85e435339ca3622db432f3b986d50c9db8e6e99c8e1299a290c8c32e0c983520d5832250043530cb83520c954b328f8a229cd54af1228cae0b58ad5089c22609853b30cf93b1529e4fe0c354a32c2a6214b7c5aa1d843270cba42e0d683264bc52234b7834253b41a71d09221025c57202588ee08081a5508cda65ef53d72e6805e1e041a704b81a51c4c7121c5871a4f5471354f8712508501b030901a919441f2e4841e79b4467104853e510440304884021298465524c31e4fc548b2c98b223655443011a6254eacb0620253930078d928c98d894dfcbc613b88a94c7c56208152e78de85053b8cede3b8a02a8cb52db0dd837a16252a33b78ee2809a32d18bc24618b529334388b948dc2ae081423f091823e4e7513b004a1ed44ac2867fb8671431c31e50250b709fa2a285c50972ed8bb280b4c3b0248be61488c393a7c31a3a74fd382282bd3d8ca7a7e84e9f0d39441375cbc68cc4cdf19d9f95066c73a06649bb14989b931cc1c27c44c4713398512fccdaa32188863354bef2fb841a10596fd2fbd6e210897992f8c40e1d74bdf7e4a4911ebc9b628a8a1637587ae01d88492b7c8ee37ba45d297cc0e15e83f5284c42e52749bb2fa83b90e2cfd2055425f146a435090c51a91442230889786090a13e088978609080725f38abe26f89b62708aa25fb825e5f997264a597fa18084425dba5b627297f222f8886524958a10386265ed97d61938611097c9b608897867bc8242208a25226e8abe2a888ba13ba0d1090c9ba5f382225e18abe26f89b62a896ee090829e09797ee284842213b97265fc81de36f838a5f9a2527bc88ba26389928ea937e4c7933239197f90e2c886425425f088978626e96ee5f38abe26d8aa22ee838a11189ae5fe839e7c8a5de003972613b97e622f976e5fc88862729492562840a18997b65f5864e9294243088978626e8abe26d8aa20908bba0e284465fe839e7c8a5de5c984ee5f988be5db97f222189ca4ea823e5624243088978626e96ee5f397ee10897260778a1212384ee5fc8b8636f82425f987fa58b8886424913a449a3da30f424308897862af89b62708aa28949ef202088ba097898e264976e4b9931e0909331284d7ee088978626e96ee28a8a1683497e621187fa2979e7697597fa284976d297d7e65c997ce2af8aa25fc88be13394f1284d6ee088978683497e61fe97ce10889b62729f7652294f6421842a7c995ea5ed859e42049bb2b18ac226f89c21b386d2192861126bc44684847b710d98551d7cbe66b943b701d8dd509bcb921018be630f422308886025db82da5c942235f396ee013822212384161d79006405900a7c9906e41283b65fa81fa09b97f636d896e17b97b6142852e5f892a25fb8b921ffa44d09bd6ee0ed97ea07e804e105875e402904a405906e40490c63f2822212396d626b87b65fb8dc61ff826e17e835a03247b75bb83b65fa81fa01384161d790123f289b62fd8a1226e837600697b602380c61fa87f61ed97e5284c2220e084f90edd6ee01384161d790123f290067c98bee1fa8a5e5fb8a122b7976a02281ce03083b62f797b50edc29e14883b618d86812b7d6ee2fb8a5e5fb8a1237a8bf61fa804e105875e4048fca088838223b8be226997b606d808e13e80c20cf834249689b9284d6ee2fb8a5e5fb87ea01384161d790067c997f625b8a125ed81ce10e8c025da89722b78daa5fc4bef5bb804e105875e4048fca08883827e2976a5c984fa07780c602397b62fb97ee2eb8df67dc4adf5fb89165bb804e105875e4019f262b089b65fd896e5ed97fe10e8c02029a4a60fb8dfe528865a98d94a652c94ae2b797e23d89fdd2fbd7ce088848e0e0972613e94ea5fd8db28c74a5f088838229784f92f8c43a4944bdf37a843a31e4a1301384161d7900a41290067c98222123896e5ed843a30089725fc8daa17b850a14c9f325da49732eb8df631c496f1498e9d09bc1fa105804e2e48dc61ff9f8a30f8c4625b80c603289722f68be22f78a72215826e28490b62374a5f26d87ea1fe97e622887ad1d7c2221239e6e2e98b925fe838a5fb460326d89c2935443f1fe92d90e2c9be26d9b69088c9b65f3860208897fa5ff8f2639742235f3822212f9725088d7ce10f9456) (ReplayFast.packedGroup 6 0x23ecab223e586b61b98697bbcb229435e0b0fe9e090c1ca720c15edf298a24d14ec12614e505f4178f49790c5323f44e8b3a58e893d8ce263d84e8b28f8e8a88058d307098d15b4cdbe778529f163929e16556cf1d48d755b2cd4a8d9810d0cbcee61cf832e7ef86c95b1d09631a569709282d158acd4a58a53b3341898e56896d12dde19e2dd4e9f2659eed354cc025ba49db2768e9d21acd5211e8869372cb223a58dc94aecb0a262a0f933bc9824ac879a2df49db7fc834e33b8e9e8bd8f5e4ec89da29e8b2a09f82ce80894a297da2a28ed824a00f834e4ae55a32199fce1e3898e092a2b93f4c85656849db27696952ddc27e8088fd12d5cb562dda0c95a8cf968cd4cdf0a18cde19c54a309f9e813b8cece2c294a21e5a03935dcee235d50ff26d8a7a0a08e920a1a15a1f7c7de43f568b3e9a6ed5a0e0e67b7567712195594a4c9964a455db11ba1a9568c91a87747a709387a5556c6c286f86cd540c566367543b1ce81a25a089054dccb029d052eb0b3873a50e8199469e04a80a4193092824e064507f09fa0222ca82ce3b69cba8a88ad6790887108cc24a08c4a07241801d280c01e8ca484f03f928a8b68c6621349db0d38e9e568a26e5b3955a1c58a065b286de091850a2bd83464eca3027fc937209fa3a25769cba0568e8203b96a25b18d4a043919646791a631290ba41f92de1d894aa16795021bf96761dd89da2748e3628092ea8bf88dd59de2da8ec96768929689556c34e5568e9e1cea30382b93b18bfc8565a262f789b834e5b362e729fa3898b2cd0a7e6471b1c5871a4f662a71c3871a4fb625b1c5870e54560cb3558772896801d52dc1524d6409f09f8b2a52d819e027803d175c5d616d94657f6d50e5648d4a8324a0f1c58d4a0438a0e8f45fa323d8a497adc7627f6810d03bc71616e9fa1035c2067ad80ee035969a8a9409f816809d7e8dfa21d862af2928c1292f614f068a03d0c0c7460c04a071ba8af63928a0684d49d785389d589be26e3a74cef0d193711eacb0e33b87aa22b626f7f493b189acc669996213346a43186ae6de9594e8f884a1aa3a39ed588bcbc221062274419efd888cf2e3ea61673a4874e75d6047859a04587cd7f274b5d773e39d763e461ef8148cf281e61ab1d09ea13e2cf8e3e28a468bf6173884a1671d08a460c2611b1d0a1070b386d54ecc34e4ec484f213a6e583cc74e42860cb56495860cd958d813cb5e813602b361801e80a605b2b182fd815caae0bf604f2da8d913eec18a3ee5ecb0629ec9809cc3237460032b19f955abcd46940419f52d819e00f56ab3e5a745550d542589d6260d396a958ac15e9575543550962a5a5c34e5ab55435a5834e5a5a7225a5a00255185ba0c694320cf936a7f4818a3e98d965509d6902dc17a02d60035a5833e800a02580fc27e97b60270d3a6e250c60030c6969575dcece3ea569775d96325888eae299a38243ca0165a5831e54993fe6399ff256f56970cfa6e25a55d770cf96227f4a0015b0c7428c5569780096214ebdf26420539f0689eb12c5cb1639d8c2a24ba0661f0915a9afa0d68da433f4e796220cf93ad32cc78a787486b21a8cb1555ca7e0409d75552c98a95b41d768d997e0759a91550d55655296963509541555d5565b0554b3528d3e552600f3a0a6f1373caca2b386c9154c52a1548dcd535c15a53552a34a8a04d800c34e7fec31e4ff5e432dc803d57ac10293d52d73e98d963509d6932fc8660b5817232f4eaf580939e0c78eae0d3a6e24ff4eaf3ab834e7fc93fd3abd2d62ba834e3ab547b12a9d613abd5be54993fe589962a7fe8e7629987226398d42466882a43b891625689368418eae57a960e51e8c1e7905ffb7f496314b5d2d6265a2357e8dfda63941b38ec9f223bd40ab02a81b17e7cc3283c5f73263a6317d3c9928375f13352a0595a0ca420c2539f0d0834e4e75603580834e5a043570408355468e6b6468529f04e86b13a6dfee3048e992a3e2222a3a225432c6ae1aa813a2b548f702a8a2a2b588f64a7478b43287897bfe2d213c9455742d106128945572ec18a4da490f1ce8d6e2435cb375b9bf6105996d712ce767f75ba729e82ae45d4f7f3df9b8f3878e994e5c2ba4e55b6b18a9d0967cd7825268205669daa61899a411d7c52244b875d615c08e2f9a2f5287ca1e2888c19602ceda1b457b71dc97b55ffdc8a68984ae74757fb7459a1e12b9c815fdc49a1319cad5fcd7f272f84c668357f3126849669957ef142a4ae5fa9c96709853674c57eb5fa9c4a1449c095fac50e1479cc55f9cd5616257e305a8fea41457df95c97de98b9d2d5f7e2ae1259bad240c76e1dc890200757db6068d6e32b89055f5ce0a2fd8e115f4cb0a3b48e4e3d357b71db97b600757cf5f3a3ae12e84c667257cf6999bca12f9d2d00cd13a00c80122c2a3565c98a765334d5735b801e355573f342a34d5cce2ca5cc9a621269cb95ccc4c61259a095cad72a602973212b97d15cad73e5f784c65ca573f)) (q (ReplayFast.packedGroup 6 0x39c86de3a692de1c3943241c907a50f89b629e8efe80590ee043a12650b94163728ced0cbc9da1ba929d03bc20a0ba871a4fb8f5e1d5867e0cb89da4f68e7251493e21b78e9a03b943250f8a7a2c2847a4f3859e2a2876250b907241da0163fca00a2a683464bc92ba7449d325098f2684b880111ecb0a3b693ee4f680ee50f8ef23d787561c691f247a91ee479848e1bf8d0a1b98cfa76c9d1238d8e4e16d955a4bc847a2df8c5276b85ca46690ee82d8a6a50587d24a245cb80285ca6e0432f276820a0ba94462c086ea7ff8e424f8420b0c6820a1b782ea4f8420b0c6945218b832e0d182ea276944a4bc8ece1b8a66a19d943e4ef8c2e08294320b093e1082c6764ef8ece99a943e98d8d8650b8d3a47c91ea26d8a7a2c28ee20a0824a093a32a0ab870a505879a9a48e4e08288129c1470b24b8eb24518b1d1b8d45219d82ea4f693be27694524f8a61a50f8c2e0b094320a18a7a3a48b2626da2ae0a08b0a30b8736991867230290968ed90fe3649ed64919cae76b853670f462f0c6832e0ba944a0d192f218b867e4f889da4fb8e7647c91ea5148e9a50c8ece1cf8d7e4e286463948e4e3c996762df46472c28a7a03fa70680e807e092880d18bc2ea4f689da4fb8e7651493e218b85ba50f86463a69431191cf96191462f0ba93ee18b867d191d1f247a8a7a2c296a2882a68a1a386924f3976a857a052338832518bd45203f82ea4f893da1c289da39d91f247a8e9a1d8943241c907a83590ee18b943e819941631594265db8206535942d18bcb0a29e91f247a8f965a8a20a9a286924f3976a12945ab743861e6eb432f0d18a5a0c689da3b985aa82682ea51491ea47c93e24bc93ee39d8e9a3c194322888a4628f8e867a0a3b60929e728ca832e2739f5916ac31a19182ea51492f24f6862e16a86764ef462f7f08faa27682ea4f894463908e922c99452992873699186e250c8e5e18b824660785fe6c882b633746e30a189b629e8a4a084a11623f46470ba9452276831a4f892f251193da4fb8b0239d8e9a50c864616e85aa50f93be03fa6a2509a09650b86e284594151b8ca6a81b915a8358e3d191ce761c28e4247a91ee47987623f4907241d8a0a29a90667fd9416191a1e20ec94261b88ebd296c2ea92e48df27295410bac34e0ba46e71bf8d0a7a742eb514a6e20ba45cb3b18f590baca5a51488de7fc82ce89686e62768e723d7827e0baa02272e91ba8a885ca2a2921e5438e9a46c4a8b1679eb5172c9da56492a63a68a0e5a442eb27682ce89686e639c827e172876241c90768058ff287a8a9a2a2834644c93124c691be46d870e0438e9a4db93624cc82f629e8b0a4de82ea08da5124b248df29688de51451bb007818a5ed8911237dff20b383462768e7209f88de486921e54393123a6a0228a891b35518a0f79f94b5237c9da0b3834639c827e19f88de483921252f930a3a6a02203fa2a252d94f9237c67e0d191323b689da0b38e7209f86fe9308a0e16e91b23a69e8e86c815a46ea02203f9cba8a8801e52d96925508d4a043a6a2467960242e96ca21588de59b87be29f928946ec15a1bf8eda0b38f5e09f8b2a4db933234289b629e8b0a2b588f67a788522928e4e8e48f7e38189167bb9362352a1fa04351b30b3827e4c69232567a02203f9cba8a8a6a256494b656396ca46c9585283c34644c8eda0b386fe930867e8968f5e09f8a0e1b782de4c6923280880fe72ea2a256494b635295965a2a6a27f691b329f884d283c27e86c815a3b682ce1bfa4c22768e721c3876241ca0d68058a0e6e0a1ea3b191b280880fe72ea2a2007959252d8e9a5a451b31bf8ef246c91ba4db8d0a1419d220e489ae3d69d1d44cc9da44c9516543955e390937144cc9da89682ce39c827e19fa1b205695de45e91324dd95a64b092c680880fe8a88e9a52d96b144cc27e2768b023ae913295095964c6922e48ca02203fa2a252d55df835a016283a1ba5a99cba4dd419b0b3819956ac1927f354b78eda6cd172c59e17293114dec14652d4a5b29694514b3e1120929f793b0d4ce1414a5b0d39fd20d1937a09fa1b27fc817a4b38ec118bcaf62768a5a18b54a32ff90974258c6d4b2d1760af4ec327692ca577827e80895aa3a696b629ea3b682794a1175c5d679093113afd07a43b90767fd90724198e42950a6c23be8ea23b08ebe29aa0ce2e18be68755e4316d85aa4bf462f391862d514d0a24eedff21a0481b2068c6938fde4289249d72968e3e275529f16aa12a86e4fd34eea1393a6caf60919451273c9ce19f470f16e9e9a1c5a1290d7c70e29a87c226d8e36393a13a456a0d60d78fd2892826a0568d3a3a6929d155c5ba7a68d4215559a38a586cd2d5cb5684354233bba6753dfcc063df490f2d2a2cd068c1a22434bdf2e1942112ac4aa2f7553f54f84ce66847872e3878544cd132276586f296a07d2d5c76e2d554db3b9a119107c04e10753d722193d54b4c0a653652b32e492d11e9ca7a1e94ab326092b1) (ReplayFast.packedGroup 6 0x238f5a77c8dea77581fa17e904e40391ca6f28a6a0789a6547ac4ce699432f0cb9d2d479c05261551cf2aba6e93fcc08e3fc51c744f839a2d3a2992aacaaa88651bf0bf90a146dc0ee58251b32aba25d462c0ee520517b03b9635451c0ee54a51337f09bbd447c85e8fe50ff43f9dbe1ff993543fc7f21fd993d42bc56e35d497725d8c6941ecbba40850772caa67d0c3d69a0c348c37f088c129acbf629a507332a8c0e5404ff301180c53f4c74a9674f8b3e298b207098cd3e2c1ce07799793dfc4463d8cbba7cf4a8b2ee8a89001d0320014f5b25b85267c541e31fa908e3f193d60789dc62079dd53b8cb3a8f54ec77d6889d3afc1c28184ea70aba3a53a8c44631e4e3f15e9391338c51e3384cef8dc896e2f78b9a7119de27718c0210c881e8be4ce31ac9db5337c43a7114ccf2219dc62079ef931dcdc61d74003106850e2e48be609b911e4489f2640283be0009e6d2c7d946771a2862c74c57378a23d2c7c0522e39f8a8bca44d2bec6662924af3473935d2a6cde28ba4a8f0478be20249f7d2a2cc0231d4a6f123841d29acbba31d4a5b34898ca88b49db77b850622189d9293c8822219dd62089dc5282cc0285249db7be9dc51cad3f21ca95f9275d5c254a83b251f49cf2bc933124cc1068b68c668c848ff23ba27d23cd606588877a57b48131d48d6a3e2480f7c99f0d200e2867784797596966625196790cbc40e0ff840a778832e6f247632be92551c6cb522da8d2511ee49e4fd415305480ee55d415305480ee11e963d1c0c48e1c046e71029b7d0d7c1520a7835e1b8dff2428435f7e081510d1ca7a834a6da9ae41531b880ee4e881521c3827e03b957658e96ba588a3b61b9415343680ee55d86e21c6815203b93a209f93360d79606498925a1b88a7a2c282ce86382fe831a6e27fc870654a95c23a0853a584819e092a51282441530d1848e0d780ee4cd960605486e258f87023ae8cce699a2de6968fa24628dfa42b9a1669491c6168894a584952a7a995ed0d7c0ee0d794021d8817658e4763436835f1b8835e1d8455b1568f711d8c0ee55d871b58896ba58e435f03b93a21e9835e1b9c0ee498925a09fa6f50d7c34612380ee4e88a7a0d7976a26d86e21b9a6e293e876254a885e58d85a64b546e703b9336051848e29e976a2c38fa688c8d0657b94d258489321b987191d8cd0603b933605194f268d435f03b835e1c3c6d2500435f1b880ee58f8b0255d835e588824627596390d7c0ee4e8963e55d926249686e21c3835e49e470f0d18f9e1c3471b6948dfa135470f03b9336051848e1c09a650d7c7060d7470b66f862269046eb03b814605493291b9cf2e82b86920c9435350293fa4fc835250146e303b96411b7ca7a3d8a0390d1c0ee0d186d358e82ef0bb8a4d191d64605d93390d1c0ee0d194020a793b918bc62e3508d3e548462f5858d4a54b45cb7b399a116dc92e29b8e8234f87c22a3447b590a1fe58e434711e834603b889250080ee58e964239c957616d8e9a58845b77fc82ce2ca8eda5ef8b0a29e89b603b9eaa54a86fe09f9642570872216d96363e98d423d39db677c8d963df88f229245b703b963a5709eaa54a87220b38b2a3b697be2c286fe09f926249686e638da0c686c85b657ba512568824a7d5819e04e86d116dc27e86c8b0a8318a7a0b38e72498925a1fa8a6a3a9915a8058f723529612153859f067824a824453b3528926057a07511ec0ee4e843470d180ee500a6e24e843470d383450d7c31a58e434f03b9ff2500434703b963e54a957657096422c0872286d91967fd9fd639096390c6ce420c6432f84f99450c6cb0282042eb1369d61082ce521e5410f2ca94a503bc34e0c6945204386760cb94520ba89da4f8820a39c8e9a50c8a7a1b7810e03b91f247a8f5e8a9a47a0d1943e3e9835e4f3976a1739d2e74c9bae1a486467258f3a51e435f06d8b0a0fe91f247a86fe11ba72e3d497d272f94267a48bd60f39c4614e92e26b2818e50b434703b810e0ba820a4f886de0cba47a51480fe4fba2a62768e723a694322c28a7a47c91ea3d783464f3976a861a01a50b85b611e84d63418f1e509a116619835e505447b29e83465da859e11e45b72c291f247aa70680e807e203459f3c98f3a53c447b1d890728059b8234e864638d8f263cea3e29a0434703f8eda2c286fe11b86e65cf8cfa3938392355a1868ca842a163432f0ba93e2043820a51494460cb86764fb410f19f89da0ba93be03b820a39c8f5e51493e21b78e9a50c83460438b0a29e89b64f882864ef969611e943e3e985da30b859e4f3976a0e19be65ec94a1167c6fe74b447b2c28a7a4f893be47c91ea8b293ce5da85be0e19bae6e68f269c1a03a01f82ae20343472768f5e5118f9e2c08eba84c8e429508a6a45e9186505a01643ba1f698f8ea234e943e307834683a92f10cbc6de2768b023909ffd043c2ea91e40ef03b945219d82ea4ef93e20ba820a1c693da0cb9446276945203b828647c91ea))) (q (q (ReplayFast.packedGroup 6 0x139a01e21d88a21428a69030c0ee72f850e5fc83bd002d946711808e0d9809637581260fe9d2e03b816a77c8bea149896e0ef90261238fca06e8c9e80c8d2a22888a63b69a665f39dc62a28f4e050876600280c28b1823a6cf41bb11197dd05acc922fd88ee36488fe1608f8a56b412774b994603b9aca07388ca77881267758dc60839339049c8ca7789d2e6519aca073808a0fe80ee025816a77c8db214c8b1e58d85f62f088a241390464038fe629b9cbe049831e059416b1d788ca7789d2e6519aca073808a0fe80ee617809605a8f5a7b688c223188e2699848e13980464a79bca14a92b276d901219686b23f78fca29788a606ea0a20038986533a28505acc0e0258c9274b81ce02283fa72f8ed21458bc605a88c63628e3e364475f2329de274b99466b281ce02283fa03b80967118dd6148875e31d8be636c9dd60ef9df2123921288f48cb6b283fa74b994603b80962eb8cde77c853223784323b48c9e2fc9dd636d88ca54b961611b8eca34a4bf36f2804e74b81ce02280ee69997ce0479f4a4a7904e41288c63f18fd643fa48205548df74b9aca77c85320258bae65181ce02280ee619985e7118c722fa9dd60ef848e2378c9e80c8d2a2c3889a2fc8a4d337cd123374ed36f29d2e07380ee72f97de145a41e1798b3a44b4d132fd80963248bae74b99466b281ce02283fa619985e14890021db92320de8b362df92b67eb905e3b48b0e34494ae7ac90ae36252332379d2d400dd2e2fd80962eb994648c8c692cdc0ee025848e13983be1799a666f28b36400904d29bca6e0254afb9c28afa1238a066f24a6f3279b6e34a8a6e6f2529f04797e27d2416b74b80ee72f812605a8fe641197f217943bf7d183bd491c48e6519a665f3a0a27b9a28548cc7ea14881ce10280ee025881e43f9dc63ef8fc23f280527c9908a4149ae61798b36123878221d9fad07ec1fa1498c7148bdd2e123981a5fc521f74b9a6607780ee1428572420a1f27d1521321d88a229a4c7336d8c7143fc7ea2079f8a0149dc5237c52203b9cbe5fc88dd3d8d0fe3d84afb139a709198c6622be520f2bc936d47cc35a51c51ef0b390a112acc0e15984a9225c896250891e5794787014878538fcc0e0dd8d8638f442f10b820547ad51e5469529479c0ee906513303b92f9445c102428510b03b964542bcd86007837a42b491b59796725a1891a5a74faf01c82191accb261ac4f8b32483722f193913d8ddca64e87fa76e47975958795382c4420864a072e4804e7cb477303b92591dbc76e1dc8a0533bcc9e0dea07a3e04a4f3278a4d338e1e64284ccf23981392fcc6b21654bdf5e4980612f9739293ceda52b49db6639a4e2729a61225d5ee246961117acd1687b409702591e610a809644585ea47948332e6853236a84ce0708bf27cd85f117add2e03b8832303925215985ea44c9bbe2849aca3e28ce24c3852a862a44676d483374b80ee77b9df236a883222589da54b852e14c9db64b49ac9276da6612380ee77b9d2e77c8daa20c948214285626b281c217c904a4428f6277884222f7994621d8a4e276489703b9dee74b91ea224483377b9d2e77c8daa03b8e02382a43e47a9aca14c9a6607085f2413904a3eb910a20c994633b8876333483320c8895479dbca77b9d2e13091cb03b8506224512f413900e900511703ba71e13f88913d6cc0e1599fc5338d25244c820e26290712a2c0520119a4d225c4322a245eb30384ab44c9fc5025c0960fe9dee71180ee74b84aa69984ce3389de22e18dbe0cb9aca22585e9338ddee74b9a660fe8ce26b2844617addee74b9a6613380ee6f28506939981a4029df24128daa14985e9338c4ce03b83fa1489f4a413900e9398f5912add2e03b9c4677b80960fe9cbe9c7850e3229a66048a3d612aa3e640c9bca077904665185ea11296d1225c44203b98666179946077804617e985641387ea8a187fe3eb9ef27be9dd64208b062258ce13d6c4466f24dc31498c7344b896d237d1167d041bb04781ba82881561fa887626a48372fd88ee7b547ef0d294ed13dc0ee4c3430703b952d078c0ee4ce409771180960789de274b840e77b8dbe46241e3711809677b9d2e0788c7a0c1994697688267759dc6370887a22d94950c1cc7a1fa9dee74b91ea078945603b830641e9df236a8f590c1c08e74b9dee6f284f601391ca40190127c98fca25b80c67e29df207e9aca2fd88fe77541e30ff840a6f299462ee92969779b3e77d8c7a209883677189fa23740973689d2e77b81e27788e123808be6103830669984ce51584fe0258c726b2432f1489f162f8430774b81e2778840e77b8b863848da2651832e0c181b699989967be9dc68a191e50c1cda20789de23849d2e1039946023891677b8b86616986203b9a66077804613393024bf985617e8aea29987ee4138b123eb8fc643ca1920c180c129ac43e771432f77b9d2e6f284c229a41e374b9dee03b832e078994677b9d2e47aa13e29ac50651541e347a8da2) (ReplayFast.packedGroup 6 0x2ba80ee00789d23b68ff6006803a492923a4ba892a8f1936a48590f20569f113fdc9d23b6801e0b38f5e4ee8b2a2ba80ee20a97be283933e21493264cb8e728f1a61643c930e83590e680f49d33d793ba03b8126492923a49d892a1f0a0ae4daa6e23ae8706056a1c648548fb0b38f5e4ee8b2a03b89d28539cba4c391aa4c9933a3fe8d4246b882a46e8eda4c88ec25efa18a26a88fa3e99e45274cf5e4ee827e2ba80ee007877e2748eda3fd801a00e924a48e92664baa3c64da866a9ce90f13fdc84e27493ba03b877e3d78eda29e89b6007827e2ca8fa628381ae4c9933a269933e97ca5c5274c0ee1df8f5e4ee827e2ba8126492923a49992768f193ca43c484f3d7882b4ee884e72e8829213c0ee4cf9ff2433482b4ee90ae29f87ea0a78aea03ba0ae7fca6e284481021c190fe19f823629483fa463884e3e9862e365996a0328fc242291c23a0882a3dc919631289d23fd8ba20149e8a9568781470c0ee57196ba559518f7fc879219f50af4ee8aea03b936a82b9ff29b8815a1c190fe47090ae463956a1f295b5484c08a3508829470d5c658695f699c953146ec0ee4ee8aea81790f2835a01688198e64cba14e13d51af0d281274ee80ee04991ae4a091b3283934546bd3ba9b881264ee80ee1db8a0e4cf9342299a1324c54a0f0b3827e8089ff28a88a0d049d3ba9b880ee0498a0759488cf58c9ff257387ca56041274ee80ee04980ee43f88ce2819ff255f87ca57248cf4ee80ee23391963129ff646b50ff7fc90fd46bceba03b8a5284d91ad049dcba4d080ee4ee9cba4cf93324ee80ee049a0ae0b787067f948cf82b9ff21c188cd46bd45a55e516772e934544bc9428f050ff03b952603b95be3aba00e58350cf43393313bbc1029a84b57844824a040899a637827e8ed8a7a808927a2d592ce02d928a1968eed433c0ee4c587ca4c850c32538936492a1e257f50af03b956e1f295b9022c966022507f24e961502dc03e7de80b5417e05e2568c32433504b31e8a7e8ee502f0b89aad3f9c2e26a34eef2ca9782816a5cd3b0c9b64ea4e3f061873a1644a8f299a131246defa3b0476f46e91ad10cc74210c45e717998e510ce73210ca54519acda219a471735a8e3d0cbc40e0cb40031248001070c1c22a345571c58555099c2663f9428b1db828920dc76e45947971e589191fbc1b61fb457315c883521aceee21a50034aa907d1eacb4a1ea484f19d884d3f9c7a64ec4fd710498553f4ceee43048f728d88f53e2c4125104c3b1038c393d6ceee5394ed325093253b2c98a9604e8726591b134ac0ee4984d1303b95c1337c99a330a6a5335c0ee504412782b87060d281264cf42eb53c9bee0ba9a35129c4a656694fd330c99a9c34c7703b940131cc0ee4e94bf36c79d3a2729d5d29bca5291f474b0df837a53644271d28a6e00740bf89d8c3602f916a40b84252fac95a30a9fdd2cfd5d224a95d52cdc95e25495e12c7e1162064afb0bb94012a2c49a73b4a6f3618fd1297da362979d6129ad8d26314a5f2219d3d281c0ee59349cf03b940d1d2c74a35d48df6b781c275b48cf86ea1b657143530d49411232c0ee4ff48c303b92ed206c0ee4fc476303b93251d7d48605d93b51accd462c541d31ef88cd06fc1d206f9551074c1f207481e6629466f2d3a33919ac62e58745e77fa925514bd9961879a3912ac61e75f4433606a3150d9cd7e1cf92da4f095da3a1a212508a2122df8396998423b7f4868107ece7685841eb330876105ac60e1b54143470991a07a98ad049c9ce4d040973228cd5022c94e4ca400b6519d2e07c800a74b994603b808a0259c464949df20499de21088db2520412700280960509c45025c08a0029d2e65180ee102948251f80967788dc636c9dd677c88ee4878d960c7a7464ed409703b800a6519d2e102808a025812677581fa6649df1049c09603b92fa51f9d2e05a9df20c785264ed8186517408b0029d2e65180ee0259aca022812608e9de2108948236c9df232484aa3039cbe3b485162f1945e38f9a665fc8d8a231929d08ec12600281437ed8095049d9466b2808a0029d2e03b9c4610285220499de22f88be640983be3f29245049d94674b9c46102800a0259992237400b74b994607c81260fe9d2e65180ee025800a775823a7788dc60508afa050800a7759d2e08e9de237183fa65180ee10a9bca5f78a05050c09608e800a7759d2e03b994604983fa711845207e9df248b889205084e672f423b10e80960029dd604983fa74b994603b9c4602381fa77c922e224814272f85722cd958a1479db61d081bb08690d9050c08e03b850e17983be4118b3e40ca3d6699400b0499d2e03b809600294ea77c81427788db258d933a0c7834250193a6061818a09f862e81a9649050c126025800a53a9df274b98666178bae30081421589fa606e852e76d866e19a881906ec0ee54a9ff292241430028432030c0ee56b400b04983fa74b99460259c46023800a77884522f980c204b9b6e)) (q (ReplayFast.packedGroup 6 0x3a4828600790e21d3829b03b847e476401f1cd801d082c0ee581401f3a48b26007a6520a1a56a1e6a4f2045a61a3b38ff62c289b66d38efe7d691f6866401f29e8ff626d82821f789b629e828204587e600882867f0a4f22c28ece007820a0a6a6ba3b3a6362c289b63bf91f69b187a23d586a2946401f3a48a7a2c989b60a081161f991720a19fee9868b0a5b1a6461cd8d927b5a19a44a86760078c921a8860e742455703b84570c786d100bcb0a987401f19d8ff61bf93061bf8efe3b681162c2837a00783de7a490d5007c46e11586fe2c2867618381160a18a7a1da801e93c89f22c882ae94f8e6e8b5802e0fb921a4258912441815a47e91fe1559201195c65e19586c11adc0b219843df0dea2950d4c6ce192980904de46a502411729e89b60a18dca3a58b662d88b4a3fd8b0a04d867618383de8608bfe3048a4a30287e204589f69ae824a0ab9f0200f910621986b60d4821a2288eda3d146b72d98b622c289b63c3a6790d4c7c6269918a36b9d6a7968dc679141170a189b629e8e960f78a4a3028c122ff8b0a19d860e04d8f263ce8e020459bae75a9c267569d621018da646241170a189b629e8e960f78a4a30281363c9a0522ff8f3a38087e2304a1822c286761838ff6045918a7989e5236a9e59045c67629e89b60a18dca2d98b6244182ae04583522dd864a49e435338080ee242831e0d443df2c2867618381362f586363bc8a363c98f3a0f789ee2fd989660997b25f2989a2e78daa32184c214983fe33486b60ee49ef51b89ed0f7cc0e3008e0260983de5ec4a372c2867618389f60ab8d5227bcb2a52aa46e0bb93b513cc0ee51741370a18a7a26d8136304865a193a47104dc67613c978629e8b0a04d89ee28d8ec65ba946e0ab882627c4ec713c978619da4aa04d4a375e1a4aa2c296ea51b9ba63418c7927bd79682c889104dc67613c978604d84d627b49eb6f99d5a0ff9c6104dcff613c867626d8a7a0a1a1822ff8e9629287e227a8f123c797862c28a3604d9ba68894a375e18b662d88a7a2c289b628d8ec627c4a370ab91065f3945527ad7862d28b0a26d89f69ae82ae7c0910651584d63419efe5f38a4e35f8fa5213c0fe43644f313c85062c2884d13ccb0a13c884f19d860d0f7d89a28d8e968858c1a62283de106946113ccd1e3428ff62c284f22138f1204d89ea11b948927acb0a3fd8d1e13c884e3c481363c78d0a1238a7a26d8286372829e27189ea268899e06d81021fa97b25d998265c3841603293c63f09876402a1964ac9889213cd1e342828629e8b0a26d89f69ae884e8608ab69168f4d27aca7a26d82863728ff62c28f1e3c4813628d9826626987a619976636d879607b89ea0b9977d27aca7a27aa102078413729e89b60a18dca04e8e962d98b628608a4a2b5a0921f88136827500300e835d3fdcb0a0a1a0c5354cd525b94ec3125998627299f93a2c4c612b9afe2729c81350c64e1b94b731379d612d0c9d21644ae3834a69d29ac4b67254a53834962d0c6c6f60c64a072c1a6b9280c5b280949d30638a01240d682007898624049832c2a11d246c03a4d6460f29e9f228dea57a9ae453b1c88539073e64e29a81ce077997d172dece7d6803e1b2860e172490b1b6835d02fc5ae02f49071859d0d23edaf26c9841a6d748cf241890a1f69fc503cc0f2081821a261a4c5213c07e24646e7233884e8a786e5236d96e65589ca63648cf21398ee0ff98f9213d92a8a79bad20acb52184476f38a9e71009c3ea0f98b5e009466b1bd815118bd49a2d0459f26ca509124c17211c9d290bdc4ce7464267294a135049c2ae086403b00e93ba03b81260d2827e81a9165049c34a00793ba049803a09f80ee81a927e46c41274ee9fd200e80ee281410f0d2803a03b965249f92824ee934628388cd00ec34a04382f64ee803a09f8aea03b8126236879a124826621d862e46a933e299859e4cba56a260a2e63a2867d167e00e8e1891e352a73e4c84267099862e4ca42670998eee46a44932c2879e2368a7e167884e20a8b56092930e4cfa03a7a98e7238d932e247a66d049cf5e03b812649d92262a3926d043c34a0bd89b64ee803a0b38f5e09f8b2a2ba80ee23e850a19a8eda2c297be12488763e9862e4ce933e0228d422998e7248487060c2810e79188e6268462f2c2879e26d81028619001124c0ee3d7876e3e984924ca924228344930b38b2a3b697be3d780ee7f3a0363b08862219a60a8b18d9618b88921229bf273c849275a466b23e850a0bd803a3d793ba03b812649d8fa22d98b7246a92663639cba430866a791924a2648ae249048fb0bd93ba00e8a7e3d78aea03b859e46b8b0a1e788da20a8876213824a5a5a11280e93224cf933a38d8e82022a66d213c59e0b3827e42d819a4c3482b236859e283930e4ca95aa80f459f9b892150bdc34a213403b0d28f5e4ee827e03b88fa00ea14e72e876e46a91ae20aa1b203b93ba72e82ce46a82f62c28a7a09fa0c6167403b4ee827e) (ReplayFast.packedGroup 0 0x6c32b9a555197cfa26e4447f45e8cca082401f)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,2021311946521595429),(1,7017952859361398823),(2,17624447651900),(7,17557479583385),(9,12531015438503),(10,17556679805063),(11,8918856799451309),(12,4566244124846534795),(13,25546276491),(14,81505),(24,26349742085),(34,7187522702844480),(37,6561189210990073899),(39,595813447149213152348541572),(40,4439367419493162631),(42,7261679221546634),(45,249295796524263914777451499652),(47,2182314464700025873),(48,49370276),(50,9293627408785417),(51,14175569224269),(53,1866621937734135915150),(57,8177644760814215),(59,65),(60,13836010201733),(62,13833189533829),(67,66666081),(68,7047339143139972),(69,17417087839897),(70,7048441475699334),(73,27957471889),(77,41480256),(78,27702433451),(80,27952963601),(84,34157412412),(90,8812817401066643),(93,38072863),(96,17555867409097),(100,1968079205579958332047),(101,3735817413582200452),(102,3500961729890296964),(103,1912738515754624294532),(104,16589365534367),(105,34274895007),(106,14179607584911),(107,9024618896928981),(108,8493546444509329),(110,54606984),(111,37294097),(112,1894259597957144077),(114,8881051532552734),(115,34397032465),(116,11765270238502474),(117,17620140565004),(120,32250060816),(122,13378805574179388),(126,10915478740159513),(130,53526604),(136,55399466),(137,28494867076),(140,14661179749011),(142,66940063),(143,14588946967061),(144,10492577332614666),(148,20843670148),(149,28494080651),(150,55652501),(151,1024948944659158147082),(153,8744176233013),(155,12674084645129765),(157,1107159247668909791855770),(160,8986886527348377),(162,3754289208930147460),(163,6838365632402564),(164,2365749697146938036377),(166,83614),(176,16267651637),(180,24602028179),(186,34421688365),(187,61983),(189,3753617053101087245),(191,21381065870),(192,24607800986),(193,32257925166),(194,25543126158),(195,1792762621682010100868),(198,8744182512693),(200,41496720),(201,31720032301),(203,2021311396766043663),(205,3876132708717076),(207,55652436),(209,15146918431385),(211,48021534),(212,8918851288650906),(213,15970754441873),(215,66633788),(217,4602059614053818029),(218,7711229236749),(226,5388982192421737476),(227,20075359784997),(230,23129574020),(231,31317905573),(232,15691170269828),(233,30645766788),(234,30646815364),(237,16315023723145),(238,10351222040580135),(239,482272561390099634069510),(240,10351222039006729),(247,8530454177733291),(249,12530342776454),(250,15829952975015),(251,15828877659782),(252,15829951401615),(253,15829952974470),(256,3908425483557385),(263,20080191621641),(265,9024753371012770),(267,11636049257102),(268,34274891935),(271,3699591022661129),(277,32799),(279,20484589639178),(280,20492643227691),(281,1025688344169342310921),(282,20493045356045),(286,3826243861036171294),(287,16520083456045),(290,16103756617354),(292,4638192930844385931),(296,16243074091053),(297,34404386861),(298,2143575577416088963605),(300,31724753965),(309,31724750893),(316,23397948456),(317,23391656976),(331,3753267889437952524),(334,2291985805798563345),(339,8918235369273498),(340,6633281917992853007),(341,31),(342,1173497822252667522062),(348,8460704583865999),(358,9024753373896354),(359,2309344500497749970052),(362,9019453347225621),(365,2292128880022285849),(369,31998188233),(370,557184369344361138303339652),(373,6133644968100401),(377,1173624031762355088943),(378,2365785831087974996642),(384,55388809),(387,15146917382809),(388,32528492178),(395,1996037799183124351017),(400,4264463243430937),(401,16507723595280),(405,33201155754),(407,4584540198709253156),(408,7825802248416935),(410,17488602775605),(411,32273978056),(428,2183723492344356377),(429,7825802244476551),(431,7826077127370411),(432,2292234779155800126),(433,529828845200978394488836),(439,8881608686645908),(440,93848),(441,17614509248553),(442,27418188301),(444,2183724730905022996),(448,66157101),(450,4257672152195557900),(451,41467968),(452,4582706074240451135),(453,4620674488731786919),(454,17349986081452),(458,4582706074240450623),(466,66930335),(471,11566116536360),(472,26881331216),(475,33199580821),(476,83552),(479,8458432382542400),(480,11406618723912196),(481,22279225379337),(482,2960719208271909),(484,27567411857),(485,16520376848465),(486,34017225417),(487,15146926027397),(489,28642194053),(490,1196994908828661816312965),(491,8354667478227141),(492,15695473642116),(493,11496591528580),(494,15696548432516),(498,16262655541),(501,8670639898832007),(505,15833181032070),(507,77841),(512,4619862287038059068),(513,5911824375046506504),(514,8811239547181722),(515,5318191583411064848),(516,9024755113737870),(518,26885001246),(522,30783661714),(524,2003438081356865037),(525,3754291133480246404),(528,15970888681608),(531,22724293257),(538,16593130987181),(540,16108059989642),(546,8389780305698474),(548,45121580),(549,14183077026368),(551,4511953607518947994),(554,30646815381),(557,31730014916),(560,21244165136),(562,28495620126),(563,2347067285604872574606),(564,11761562876156489),(565,6893260553058295310),(566,4620284494134422024),(567,9023985896399373),(572,7473132524833344),(573,4511353887800238223),(574,9023164223869460),(575,8460704181212815),(576,4294723844675543684),(577,9019439522799637),(578,66681440),(579,64343764),(582,14040151660560),(588,8493269418069137),(600,16519539228689),(602,17209454072986),(603,20218437193225),(604,8354738748100776),(605,4331669437108559565),(608,1211263484088310786251426),(619,61164164),(620,49903779),(622,10351840516657191),(627,33864349726),(628,6168417304649348),(629,6415535482896423),(630,4402422312391178252),(634,9023164496531497),(636,15147331848340),(637,17418832654996),(638,16796599290004),(639,16797136160916),(640,6633282055434427945),(641,16796194539673),(642,8460287827070629),(643,7507624618439313),(644,15828877396617),(647,16386434642598),(659,2337790363848125536427),(660,15147331836069),(661,64087735),(662,2328621563734192657032),(663,17623912847920),(666,9018896208124429),(667,14595398087232),(674,4620001227059780109),(675,8744182530613),(678,8425379550273679),(682,33750620868),(684,32408182473),(694,13393442824825419),(695,17693038444175),(696,8495679029725841),(699,24607800974),(700,2217327442460668109328),(702,21238169664),(708,24202299093072),(709,2183725623458164249),(711,8490311924092958),(716,20484992816653),(717,7191368841854993),(719,1903696626282421065782),(720,2198591449457446429316),(721,7011619336587609122),(725,4348978146439934609),(731,22590070824),(732,9023425251138061),(734,28476211231),(759,14525085546541),(760,20217631886863),(762,4265433113081929),(763,8177296181584425),(764,4403830237036587568),(772,8142874722520726),(782,2165675699791482383),(785,4258834878076049933),(786,213845),(789,8425382101751980),(792,4367733621030212258),(796,32252157976),(797,41467934),(798,32273436840),(799,8458015786717726),(805,2365785796453772675276),(811,27291900075),(812,1210847814781397852246053),(814,3626842835252187268130),(815,27560583819),(816,32399237765),(819,14389804357263),(821,34132786206),(823,4348555454684144785),(824,45953174),(827,4620674420414973099),(830,8918858414271164),(836,47759414),(842,99936),(843,17349582624940),(845,41756302),(848,9019798987018281),(853,8531211577286306),(856,2217796243513519710344),(860,4602202692574348450),(861,4620673727438872226),(862,9023993152580144),(863,66965167),(869,17487022103726),(870,8984958751294623),(880,1035019521534734376969),(883,27296102578),(885,16317296233608),(898,27961674385),(908,17212950832818),(911,16378768211601),(917,32677941928),(919,66185940),(922,27017947271),(929,16593123096209),(930,1810848582308820441613),(931,4620674553679009439),(934,16271321653),(935,8495681051632267),(936,32273436837),(937,13766483055238),(938,8330921683509),(939,28479629388),(940,3887010409665836392521),(941,8918858810620077),(943,2021310365301480973),(944,927154474142116067170828),(946,32400826001),(948,3607952928158285840),(951,17556413734078),(952,10491890137583117),(955,16588961297041),(957,16588957899428),(958,26130208839740),(959,34020895415),(961,34291707055),(966,1197032019511655051650210),(978,17626207213756),(980,17626205108397),(982,16174627774106),(984,4186672297880359484),(985,8495889458930191),(986,26267917806654),(987,3529349403372005657662),(988,26267916753982),(991,32273419941),(992,34426711278),(993,17626477227198),(994,1894048284620626441),(995,17626476174526),(996,17557085609150),(1003,27960615557),(1004,8706511870202504),(1005,208749),(1006,16383072353937),(1009,203529),(1010,207625),(1012,4241209726852490394),(1013,1034912703361480397316),(1015,207629),(1017,16383181627453),(1018,207631),(1019,16383072362129),(1020,4758337235311401481),(1022,8458012549489216),(1023,8989227832695505),(1024,66666044),(1027,203557),(1030,524607676662008246438916),(1032,16524813650088),(1035,34422185021),(1036,199467),(1037,5390250208644323344),(1040,4618383303241661493),(1042,2217814469082141242006),(1045,4406374607908405),(1046,215861),(1047,2039503990657671209),(1048,8326480947748),(1049,211767),(1050,215863),(1051,208745),(1052,17486879217319),(1053,1163698193149439382459524),(1054,16524813619365),(1055,4330711332547756049),(1056,20217631100425),(1058,201541),(1059,203589),(1060,207685),(1062,215881),(1063,9018889765673485),(1064,81048),(1065,213837),(1066,8881053681117742),(1068,14110350187659),(1070,217935),(1071,195425),(1073,21237908032),(1074,4006951489757084331),(1076,298876484633130354230061245060),(1078,81040),(1079,9023973933206037),(1082,1118157381129707490326),(1083,215929),(1088,220001),(1089,15965241806889),(1090,62976112),(1091,276136600307031751799606276),(1092,7155734524663464994),(1093,27019256457),(1094,7335878509758284834),(1095,14321488055943),(1099,24206058494537),(1100,22586347536),(1102,39922315),(1103,30646816933),(1105,45662254),(1106,217969),(1107,8495816743920270),(1109,4367979984651125922),(1111,8670293209736358),(1112,10915890115400217),(1115,16588416037521),(1117,3970782161138690185),(1118,62972000),(1119,4406377165410364),(1120,8495405637407428),(1124,34288791215),(1128,26332602867273),(1129,4602273061310914210),(1133,32265789516),(1135,20709452942),(1137,11980319314085),(1138,31724750892),(1139,16245767637147),(1140,4620282295089391124),(1145,44121128),(1146,7191379176620078),(1147,79512),(1148,7048432327872537),(1153,66185959),(1154,17350254514888),(1155,4330717661055984144),(1160,77968),(1162,8177090298945577),(1165,20574446222),(1167,9023988832691733),(1171,20493046666767),(1172,32122162831),(1173,13378805572876348),(1175,4566454059484138133),(1178,2678969353654309),(1185,15898807721622),(1187,8987161403160715),(1188,8494579525966481),(1189,64309897),(1190,33887742697),(1192,4620674625356528802),(1195,13766353039497),(1196,20080192932365),(1199,17349582608037),(1209,4259153482142014085),(1223,12048903512712),(1228,28491950096),(1242,41759374),(1247,31859231381),(1252,1211143742593697291271330),(1253,2273100658112838574729),(1254,7258439050362911),(1255,14252499099295),(1259,26745981390345),(1262,81560),(1264,34290130095),(1265,2960444330364965),(1286,2310120247737570400922),(1287,16524007542981),(1293,21381067406),(1294,14321487273631),(1299,10351220562611727),(1300,152),(1302,13393442825106005),(1306,77855),(1314,32275021486),(1316,13765127213120),(1318,12530342776457),(1319,15828877659785),(1323,2310066204542032763051),(1324,8706509853766289),(1325,1007656318752479142023302),(1326,17487425035950),(1328,1135558100242104391389334),(1329,16524007526565),(1330,8494579525980845),(1331,16313948932740),(1334,34272269471),(1335,8598475693645836),(1336,33888791268),(1338,16455819415183),(1340,17623904444973),(1341,23129574025),(1345,55650955),(1346,17349576026736),(1348,31854512772),(1359,22860061229),(1360,63023188),(1362,16589230005905),(1365,3826349694823768708),(1372,33878501952),(1388,13237654147853849),(1398,4295532332011313832),(1402,4331669437093847689),(1404,22279223282185),(1408,28507678796),(1417,32267886676),(1418,11760318273576465),(1434,16868949742280),(1446,6836922120737924),(1448,4602589856089602210),(1450,34291966623),(1451,6020791612624900655),(1455,41451572),(1456,66928270),(1459,4620673727434933407),(1461,16237672551956),(1467,8601227433630250),(1468,29970737288),(1471,5991528379208724),(1472,2021521471400058893),(1478,29979920429),(1481,17418832677012),(1482,29979923501),(1484,16792829880365),(1499,27835839121),(1505,17414661163673),(1510,11842341905038),(1511,7297240422642094598),(1518,17338547094080),(1519,8918855859934362),(1523,34409105453),(1524,17626206939836),(1525,17624594501328),(1526,4349893427200612523),(1529,2236405538076710489250),(1530,9020278815875631),(1531,4619897058296942639),(1532,17617463566893),(1533,4185966812435077645),(1534,6909079025901613),(1535,8175716430536749),(1536,34418283565),(1540,4263986241497620),(1542,32123213455),(1550,34415143986),(1562,2365081049073910316070),(1563,8744182524478),(1586,8882986311865036),(1592,4620602260527876796),(1593,26267915415087),(1596,17416687291012),(1597,4265433519931981),(1641,4403828994702846476),(1643,17350252662952),(1644,4457805617201508002),(1660,12530342776465),(1709,4186037186293948975),(1715,26267914632247),(1733,4402422312391178288),(1741,1381121138841382933264404),(1747,17557083487415),(1754,4401779703401171477),(1755,16524537583269),(1756,17623916054605),(1761,7331290688813101),(1763,17487963212982),(1776,15968194580525),(1781,3681984076846471689),(1798,4265295674120759),(1810,4264468891607095),(1836,9023988854482985),(1838,27824829073),(1840,54353567),(1885,17556547165374),(1922,17617730960425),(1947,10280714513697284),(1948,32528492181),(1949,32945579709),(1950,31586339477),(1952,7612351890663569),(1953,25854794034713),(1955,49888918),(1956,4566173758381447842),(1957,2051487103508289498246),(1959,17418838718652),(1960,34426707134),(1961,16589229743775),(1962,34003049119),(1963,16379843271310),(1964,27836912270),(1966,13237654154154551),(1967,8318033647131149),(1968,32936921749),(1969,6838846670838916),(1970,14252498304657),(1971,17279518606498),(1972,4439155489700871180),(1974,16524806543015),(1975,3983406228347465),(1976,23129574037),(1977,26486067365),(1978,8177095005516424),(1980,28506688165),(1981,34556993215),(1982,27432946341),(1984,15695473642133),(1985,17693852422845),(1986,33887209651),(1990,8354875116201114),(1991,1721931883831507511695373),(1992,51728549),(1993,199463),(1994,32928518309),(1995,529828537933653616107524),(1996,15828877659791),(1998,4439367835572841607),(2003,27567403665),(2004,1913118077396995599),(2005,32931145365),(2006,13353362459780),(2007,32935062162),(2008,8882986311588008),(2009,2291987043023354927),(2010,11759150178277958),(2011,4511425704497871539),(2012,8495820638098089),(2013,11407790846519817),(2017,32945568428),(2019,8178677569393288),(2020,153381),(2021,7825802242117799),(2022,34019040941),(2023,5912705221567730184),(2024,310080851722995022222109253775),(2026,50155687),(2028,16868545252520),(2030,33887193749),(2032,67239607),(2034,5316783586016496644),(2035,28642218644),(2036,66928281),(2037,13378805574973500),(2039,4265431905122384),(2040,17626477220583),(2044,93855),(2045,213885),(2046,14589760940096),(2048,7825797408706203),(2049,4830535838628321796),(2052,17557486934716),(2053,211839),(2055,16309915047562),(2056,21380014731),(2059,16797136956100),(2062,16797136956052),(2064,14252096437905),(2065,34287992462),(2066,34289608370),(2067,16731107859630),(2069,29703875726),(2071,24204447889481),(2076,24607800977),(2078,8989020060222626),(2081,25855600667189),(2082,3500503712831706249),(2083,17413864512145),(2086,17557355065007),(2089,25549422222),(2090,4348766559171064465),(2091,49888921),(2094,9024618900871373),(2095,9024618900873933),(2096,86175),(2097,15146913442949),(2100,51730597),(2101,211791),(2102,26749511816),(2103,27970056849),(2104,14865995737224),(2105,3735817411837107844),(2107,4565996803046603418),(2108,34275683992),(2109,1211282129203047132136610),(2111,9024618894555245),(2113,17205417301151),(2114,55388804),(2117,32399241873),(2120,31316855428),(2121,25854794568233),(2124,8744182526005),(2125,8744173873717),(2126,25854794051639),(2127,61164169),(2128,8460701360267407),(2129,6838846670840452),(2132,4330647021609628305),(2133,8599498025885717),(2134,8670227180917398),(2137,17555741306527),(2138,45956750),(2139,45956753),(2140,34426666638),(2141,5984586550283639364),(2142,8177645567419016),(2143,44121752),(2144,4169151857939541654),(2145,28628559496),(2146,48053902),(2147,25543128217),(2151,23932512403),(2152,4406374609231892),(2153,16592452820682),(2155,16863704746628),(2156,41757838),(2157,26267918564407),(2160,6677217972756),(2162,8988395661241998),(2163,12942122764932),(2164,27970065041),(2166,290681581417453893118873634),(2168,7508385767961233),(2169,45956758),(2172,17617463572525),(2179,34426711230),(2180,4367838968524921506),(2181,8389854532038313),(2183,33201667738),(2184,34556992189),(2186,4620075868245515337),(2189,27965076113),(2190,12942525406859),(2192,3589949276530274239522),(2193,2217796243169519673480),(2194,22967089928777),(2196,28507736741),(2197,32399250065),(2200,3500820990655270020),(2201,2292093695651249166),(2202,9023792376795793),(2204,8178677567555720),(2206,33191962760),(2207,8460704180426383),(2208,1985003053085659662),(2210,14866129954951),(2211,16383207118025),(2212,8495405637407368),(2218,3771846210603000457),(2220,10278584881795109),(2221,8600133716494996),(2222,984109663875323186975876),(2223,15696548432533),(2224,32928516740),(2225,32928516757),(2228,25277581357),(2230,16588423123601),(2231,26130210396717),(2232,4620285322802012213),(2233,16589229740697),(2235,8811378326978195),(2241,49888915),(2242,14321487258247),(2243,8177439140557457),(2244,15969947823752),(2246,2143972039743123820678),(2255,16314218419850),(2256,8493823476189841),(2257,4439931887864602281),(2262,33887216877),(2263,33887214259),(2267,8495405234754184),(2269,8460704186473646),(2271,24202298038857),(2272,24204447887437),(2273,24202298039885),(2277,7046782928591424),(2278,31854776485),(2280,8949980403936398),(2282,32946890917),(2284,16588959996561),(2287,8495820645179025),(2289,24202299088457),(2290,8882986581084364),(2291,11758256689549838),(2292,13449173906783279),(2295,8460567284127789),(2298,1035018993425958576138),(2299,14389802781321),(2300,10280714513697293),(2301,15691170269833),(2305,16103487917711),(2306,29975465615),(2307,2021521471535075341),(2309,11566103953448),(2312,185127),(2313,1967268544432590345),(2314,10351427123695110),(2318,34124365855),(2319,16034633436815),(2320,20218434833935),(2321,17480428375710),(2322,16866927020693),(2323,6489096157701104168),(2325,7259959083209865),(2326,67494111),(2328,16447352950406),(2330,31490079),(2333,4476193597595150),(2337,33864349760),(2338,11978420813870),(2339,23395336238),(2341,15829951401609),(2342,31317904009),(2347,16036111405223),(2353,14179607584389),(2354,16513910227520),(2355,32253730880),(2356,16314620021413),(2358,7191375154029120),(2363,1201717293819268169297046),(2366,17414267180191),(2367,2310156276534588028047),(2368,11759152459977801),(2369,25854790888985),(2372,13837082635412),(2373,1996074744839839223940),(2375,13835203586193),(2376,6977933679333511),(2377,8317003665267213),(2379,28360124552),(2380,17556658530449),(2381,9023990711732748),(2382,16589473763376),(2385,34274890911),(2386,11979775302696),(2387,33887216805),(2388,16315023723157),(2392,4367980190405057186),(2393,16380782795430),(2397,17350255041236),(2398,32927468164),(2399,8953355317894287),(2400,27971640977),(2401,8388202044153489),(2402,31854774916),(2403,16451657373322),(2404,17349986081484),(2405,6697629893874318),(2408,5921439236297348),(2409,17350254516940),(2410,66185963),(2411,17349582638796),(2412,8882986311588040),(2413,31853726340),(2415,27961668241),(2416,2356363878522562372770),(2418,16232983321105),(2419,4006810749039628455),(2420,4566349675407170210),(2421,31854774933),(2422,16524002021513),(2423,30645766805),(2425,9022547631876149),(2426,4330823221704991375),(2430,4638191761939833480),(2431,32132375176),(2432,8811378329097375),(2433,4186954599251923601),(2434,34426165933),(2437,2291987044768715311),(2442,16524545215688),(2446,2309561166894157870218),(2448,8175373521340552),(2449,66968759),(2452,8670639898833543),(2453,34288803511),(2454,9059940174256830),(2455,8809172580248211),(2456,31721347748),(2457,9023792384938641),(2459,4265433515735120),(2465,8458418553920064),(2466,17626206419117),(2467,25854794043945),(2470,32400286350),(2471,16593123117201),(2472,32400286344),(2474,16313948932745),(2475,44116617),(2476,7755227079218309),(2478,16797136160921),(2480,13237930103434805),(2484,9024610560463013),(2485,16593392080073),(2488,45956761),(2494,8918854247750298),(2495,2183901753897950761),(2497,17418833472196),(2498,16309646347919),(2500,17281662946454),(2501,15146924716692),(2502,9024618093459611),(2505,31332584085),(2508,66968735),(2513,67239583),(2514,34291670687)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27236,get4 s27236 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27236 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5bb9d5e12d9a311e4dc7a2e784b6684476b3428bf1172d0fe0bf42cb05a8fa50b1c2ca42c416b26582122658e0a05a8d0e2f189964b3821905ac2c605a8b06265a69e47fa1d27bc439703b803a58f42c705a8b0649e9ef21e4839505ac16a0b183977c892790b1c16a0e5801617282c6270818a06189960dc8b2a47f83a21da8b4a2ee8e06384929243045cb2f183a23434397265837205e816e3eb803d05ad2fe05a89961118e0505ac9964bf816e0dc88ae2af8ae20e4816a5f58c0a3568c0641d927a4bf88ae2b287923e79ef22778f561b6900105ad2fe26588ae2b38ae20e583922b2816a384a13e9a8416b0dc89963298b7e061818a367816e05e803e3de85ca13881694a4cf7a36748af265929249988ad329c16e05e8ca632888b14bfcd0e2658fae48b52fb3e48dde46a48b32caa2ee0dc803e02088b14bccb8e1fe8fd54bbda4a66786266ac52eb6c99d0e1899d6d4b9c31e24b52e324b831e08252df0c793f53fed63e00e97b9224cb06262885e9ac8ff9130c0ee45e810e932448f12384c110cc48e10c46cf123889100bc02e1b352db4b986cd1f7c7de1b343df0f786cd2b8c48e2b8449312486cd294c48e29452d753286cd172c5ca1b352934a486cd167c59e1b352d399886cd0d9c3661b34a4f1238a4d4b3c48e8fd471b123871924cc48e24c48ab12388a90d1c48e0d152cb1239785315c48e315486b21a86cd4b1d5da1b352c39a286cd46cd1b21b345eb17a86cd4aec48e80752b712394f506cc1b21b352ab12397d94a9c48e5e652a312394ad4a7e08e1b3528b7e686cd462d18a1b352831239ee10e7c48e0e7527f123a70949ee3b21b352771239f2949cc48e9b4526f1239f85499c48e834526398286cd3d4cf521b3525f7aa86cd492e23a1b3524795986cd32bc48e32b4ef73bd86cd490c48e497523f123a2c148edeae1b3523397e86cd48bc48e9625227123a5d5434d0d21b3521f123a499486c48e90152176cd86cd484c48e606520f123a399480c48e8b14d9b1238d9947fc48e7b9500b40286cd33dccf61b34cf333c86cd47ec48e79e44ef13b86cd0e4c3921b343ab12383a91bfc6fe1b344eb13a86cd139c4e61b344e313886cd11cc4721b3513f123913d0e8c48e0e8439b123839933accea1b34d0f34386cd34bc48e34b4d331238d31122c48e12244fb13e86cd346cd1a1b34d1734586cd0e5c3961b34d0334086cd349c48e349446f11b86cd11dc4761b34eb73ad86cd347cd1e1b3488f0a5a181214c8522b2a0fe22351f72b59f1a21c51e303b9406474c03a45e51c7147a4253a2ce8a131849662a4ec36319a82679843e6a84e8b62b84ae63f49832608ec213184ca69e9aa62729999276d7323a29b16276849a6c089ca72a4ec32fc84de5374e8b3a28ec253740077c98005260db1627684ce6ce9dc22729de9130d1c622444bf12f84c11f7c7de26043df1f783dd172c7de17241971f7819502dc7de02d459f1f7859d283c7de2834cdf1f78cdd0d9c7de0d94cef1f78ced41dc7de41d430f1f7830d470c7de52d51bb1f796cd1eac7de1ea409f1f7809d064c7de06451b31f7a211035c7de03545eb1f785e9067c7de06751af1f7a5c13c6c7de3c6419b1f7819946ac7de4a84d771f78d75463c7de66c518b1f7a56145cc7de82a51671f796a1455c7de839512b1f7a2a943fc7de5a6459b1f78599439c7de8ae50e31f7a0f5435c7de45542771f78275434c7de974428f1f7828d433c7de7d650c31f7a14542dc7de7b14c631f78c6135cc7de35c50af1f7a089427c7de81e50971f79ecd402c7de7a44b7f1f78b7d00fc7de00f4ffb1f789962c189b64344af32bc968d3fde1862744fa37549d1e1379a25141cf2e3e844d714184d524bc0ee4fd477f1df95ee584892e58d445f0489f921174f8b07b9701258cffa258933529bc0ee3ab831e29b940e84d8cd53b1c0ee9054e6f16297ee13c4e033ea9ea1372d80e8559771202cad62028b263624daf6ac9a82272999d364c222608849a5d84d532c1a35a27f472b03b95ed1c4c7121ca4d2b8c1868e8674d0b34296ee2d989ca5bf4d0b12784b65374cd363184ce64a4bff1fe8f892e7dd02690849a728470b07987fa1478f89136d78a7af971512fc4be1369d5e1889d01130cb9e1c286221309a112e7daa61309a312bcc03a0c79429033c0ce2bc8b9e249893a5a14b9f48380cf0338b9e24d893e4d64b9f033935625996792bcd69e2bc895259f4a3f2888a3e21188a22124b776fe84ce6734b6794999f92d8c49e12d9a211d3cd0a1b3429b1dc803a0a6437f3a483760df874e0a5867128dd23e474453b3a0853927bcb4a8dd49131f7837a89848df03b957600e96bd224e39a12c48671bb835d151dc9675a854674c48632379ab113fc4fe87c47df03b927234a803a0bb91e11f1c88658047a3298a37d13fd7f24279a35135c4d61b344b312c84fe1b345036e59baa1899ae1128c50212886cd1dac8627c688ad1b4c9d208146cf03b8891) (ReplayFast.packedGroup 6 0x14bc95606e44ab03384ee23784aa2589b9d12ac4ee033826612a99b60b69ae912ac0ce237850a13a852e348861e7268b3240e900e12a8df27614d23033850a13a86da6c18b3240e900e4858df26d5496373e861e6c644ab23786da4ac84aa485495b4628eea38c45970ab90a1160c05a07985ee413900e79b92b2256426709986fe258895603384ee237a5a616590a20ab81b90f6c8de141a2e1099cb3a25590da0f686fe96c83da2eb86fe96b95ea160895613a84ee0a6881e0998d223fd858e10e9f61348c24e02142678888bae0a6859a2378d3e2738c76232826633543db16086fe258895613b88de0f68b3a3eaa5a634885ea0ad82ae9548452358a15208194b2261815a15d8f8e2308d3e31d88ca335a4763254d230a688de96985ea0ab824e0928c831b490d92cec95642843db16084ea0f68a371639faa16443db1bf896213b88de0f68faa96985e90f6c9564288e0216086fe25584ee0f690da23782ae0a9a5920a6817205f91c295da55252c93c21419bf634f81c90f6c6fe0ab82a616088c2380a5ae25584ee2ce8a360f681724364b3b013805a62b98ba36c98c10f6c29a237910643683f20f691c23978faa34f81ca72c4a370ab829e1fa850a13a8a5a28d9e6e0e38b822ce8b922e9834a2a6846240e8fc60329952912995d2a6dcca9129ce128dca5a1bf8582230829e1fa896214284ea401901240c8fca28d8d2232084622a6834a0324a9b63f990636c990d28dca7e0a787ea2378bc22efa24606d94b203293c21419932188996d160c6fe96b896213a8c928f298ca2f08a3653a858238088ee2a682023628d6e8c4867e3b4ce9219c4a371bfa3ca2ef89622558a363a98d8626789a219f868204282053a9c4ee1418e3f23785ea43692364284a371bfa3ca2ef8c9296b896225584ea13b88de1cb858696583da38f850636285ea43682062618ea517aca3617a4e3f1998f0517adbba17a9da5380e5ea26a4dd72fd8c021624d8f7869bce18a9b4535bc58a375a3c9258c6fe96b86a61a3895613a896219385861628c928268d8a06390d9258c6fe964895679c861208b90a2944867e85490d9165c5966f69bb21899ae9165c596760861e6d4495b2e99e39255e16a061a6e2488493b6f79e4a18a9b5517ac62a6cc4597188862a6ca43330cc8d0e165935224d934d165c95a24a93650ccd35624a9349033c0ee1658332033a3962548ed1033c332033859617a8d0233a893a0a6891a242493b17a8952247932e7a990d90ccc0ce16585ea34396064ca8b3624e95fe7a983324fd45eb24f85ea258493f24f9336255917924fc952253933917ac5ea24f85c6022c08a582493f24f907e4ce45eb45e9606171893d165c0ce0a686da16585ea46e80ee5818d1a33d891a05445eb03b85e9259ce3e31d45eb24585ea960889517ac596033891617a917a248a58658445eb16580ce2458cb61d38cea340963e17a8e0e0a6891a3e745eb23786da307963a390917d165c0ce17a896616588c1259c4ea0338e3e2458966247a582325c0ee42c496734392e5246d09e4f048c3130873e3804597033891636885963fb877e2308186368877e245911608648c3083923a3f5459717a8da203389161e5a5ae063820e165923a10da49517ac0ce0a68d1e3cb85ea42b894e1d8c03a4b940cf4a48d8e3258d6e03389161308966256a5821d8891a0c788c1246d39e246529336380ce1b6815246ecd1e0824d8f033890a3258d6e033894e1304c970338c9636390ae1b681521b691ba24790024b951bb03b86da40090b30c793f942bc74e1304d8f242879736880ee1e54c970338d0e1308c9603b893d325cd0e0338c923628c0a2fd89161df8c960868a7e0418689325cd8e21240cf35aa2220334a5b03b947d24fca5a584893e4cd4a5b25989364cb47979a1893657f40cf35a8d8632489163258d1a29687960338d8f0418d170408689325cd6a3618c920a6909e46e8d761608d16325877e03b902e363917a0cc832a7d39339363c91642b8fae24f821236350af245896624d932e08381024e6502f50093fa24d94053f5c10204186791dfc0ee1df4d172458d1e08480cd296cd1a3458a5a1e54fbb08692f53ebc0ee5844e0b85f90a1363c0ee4cd41f72e181f61ff8dba3f54d5b4f987ca5024d3f03b8d3705da46932fd10a0bb91e1329c536909432b45e832a31c4ca37298c071889cf52fccd6a1644b9f37c85052b3c65a1634a43092803d233dc766df862270d45971638692165488b0a684ea22291891f6d26622f45b72e18be61048c3d0b1cfd24a8410f05a8b9e043897e062885e7b2a30a29087da50e88ce36382c6328a05622c430f34d90ad043c16a2e78d96061810e03b96122b396423ae890a13083720b3873a32fa6e281c830a3d6830e4e88d122898d8a020807216d8bf689c95ed2e7c2ca05a84c203b810e5908b9e242902e77c4b9f34e8d3e3ee96112b3c39603b82ca00e957621992612b2c4424b349df5d884c660848af)) (q (ReplayFast.packedGroup 6 0x40190121fa90323f782420559e6a06da142218422b237950a55c85ba42a954e3929561066ce5e75b817303b9571033ce5e23783fa1a2867e0339bae75b862a1889b2674382ae35040cf39780ce54285da55c40cf0fe9bf672c841a9769e5d01fcd1e22988a221d806213b89c601f8a1a60997b20f1a02e10583fe0fe92065c3949e5f2407f26d88a6228806213b807e0fe868a29e89f27e582ae1b9407f26d89c622988a233d8d1a34781721a2a6ba538808601f80cd05cc9b6271889a22988a233d8d1a347829a01f80ce2b582761a686a65388a0680b86822888a260f48671033cd1e2288d1a21d806213a84ee1a886960b380ce05c878a74f9cd278b9dfe14681931d6a48d05cc65e6eb99ca6fc9bce04881e61d6825d033e57e52e8e5a38f407f0a6909e8838ee61a58085018c07e35b806203388a601f829a08a82a605ca0c6092819a320417308b817213b81920f3845219f419305c81920188d0e34788c208b836614184ee13a850a10783da08aa6e2033889a2298cf6346829a46c909609d86a209943db6268db2622426739788762378e324368d3e28f8a6e259422f01f822a0a981920188d1e13a829a1928e5e4a18a5646c422b1a0817213ba6421a2419308a868a13b817208a826644180623478d1a33d822e06443c75ec878a61d422f0a6822d099c07e0ad80ce0188cf63468d0e0a6857a30391b2099a2224e4426726f8b2223a866219f422b05c80ce01f806233d8d1a3478d0e13b829a990845215e8c0e15f91b226f86820ad82a63ea830a1c593922c888ea2928e2a3878ea5064c6da40091e505cc0623438d1e3468cf601fa22205c80ce13a83c60648266192868e19f843a16241930a69206397920a7ec899210e858e162822a06490d908ac22a1a042670188d0e3468cf6033a22205c83c613a82661a0868a10e872e162426723784ee0188d0e8888d1a33d807e05c83ca03383c60a9826619d928631b43cb60f97b218898a10f1cbf625d8d89099c67e10e88de0188d0e8888d1e03388a228184ea162a6e21a68696436808634f81ca62741730a68599033c06233d8d1a3478d0e033850a13a84ee0a68172099807e0188d1a3478d0e21d80ce13b829a888859a0f69bde3968e5e3959fba27183fa32c42670188cf63468d1e3438876033850a13a84ee0a686a21a386a6099a2223758d7646c84c226f987a6f79a927369d4e227805a0488b32787903a40f900e3f7838e1778155099c50a0a6817305c822f4278f0505cc5066f79a927369d4e78f92b27e48b3101fc062343a22201f4087229941901fc06233d8d1a3478d0e13b807e229889a05c82660218b5e26f8e2e1a88809021c06201f88a62288d1e34684ee13a8d0e33d81720999f0a226829a46c868e3038bf63608586021822e194a1e508bcd2a184408702186121a086a21a9822e25a83c5021c9fe19480860f1868a358a6410f1c2be08090d9021c29a0f182ba29f808626982d227443c71a28a8220ba641099c8a6228829a23785ea3968b5e3878e5e27c8a2629e868a1a084260f18d8a19c897e08ac7460c84173018807e22688a62288d1a3478d0e13a84ee237817217aa5e679d8e5a3888ad63979fce27c966a29e868a1a083c62b3a64216282fa3584173018807e22688a613a81722d789be38b864a1a3858a16483f21a084365bc9f6d05cc06213a829a46c864a1a383ce162407f0188d1a34780ce13b88de6f79b5618a861e7929f0a76140630188266340829a01f8d563898de23778dda36880ce14284ee78f9bde6a49d4e106858101fc062099895614284ea15d8b5e192868e49192c610d807e11781b901fc4ea018864a15d8b5e16a868e4b1826649183ca10d8956164829a08a850a14b8dfa25890da05c8b4201f8d2114bc4ea018864a15d8b5e1a392c6491843614b464b193864a16245ab018868e19f806215d8e2a3898e2e099874e255850a13a84ee237858a3e4843a10d8f9e363841e4368d3e1d689ce31d8cd62a3940915dc0620998d0213a829a462868e5f9888a0f3c3ce19f44ab16a9b25118c1328cf406325590da0998a3615d84aa37e8df63788da214284ea13b88de06d899a11880425338061118c41e3808eea17b904e411900e40c84621879e6e2e49b5d118c4626e44eeb23e861e6f9842263b4e036929ca664c9da276584225c04a3709984aa378895613a8b3a436820203f8a352b3cace164457709984aa14285761178d6f0ab8b39117cdfa37d84ea13b841f7569bae68d9c9664a845e1074d63080832115dc95643684aa25882663788d0237e8df6368895614284ea13b81b62669f02428923605c817e0808d2215d910617b904e411900e40c838e7348b326a0457748d817e05c829a1d3857619f888a0a18a564708e5d348d0a206d874e368829a23783fa17b82a641391c234f900e39781ca0e39e31258c266255850a4368dfa3788da213a84ee06d9b92118903241180ee17c44632cc846232399c112ac4aa2558596) (ReplayFast.packedGroup 6 0x3e742b301a80f613b802230782b211482ae1d38d02538868213a85a90acc0ae09dc41e19f422f0e3a3f268740af01a80f679d8022307806213a84ee0fe83fe0fe874e1649f9618b8ab62ae865a1b5402303d806a1d3806213a827600880ae0fe822e79d85861649f9508bc3fa237822e188983260b850108bc3fa61f9d5662084167e5995e0ac868902bc276008806a23780ae08b86221629e3a37e9e5d162c27600880ae237822e1889a9e75584ea738806a36881ee5c09e563779e5d08bc0ae09d802201a84ea7649a3e73f9c9e2e9805a0489e6e40190320909d8e3779d95073c74e08b40af79d827600880f601a874e01884ea0a681ce161858a02c80ae0f5918a3878a4a164c9e2397458f0a6865a53892f9162c06209d806a1d38592163865a162459301a8d021d394e1163c4ea841806209d802203d81ce01a874e1628676428458b48183f5161cb2a2c98ab62aea4461b541cf01a874e01881ce48183ed073c06a340874e396809a029806a3439ec2368806213a8cb62d783ea19685863788dfa94e9e5a6a89ce60739701161c06a343806213a820e1619ab606f8fb9161c8427509a2674d9bd6647402301a829a300918a26f8df203d806213b88de00883ca10e85037e582b61a2402301a874e3008df603d8d0e018829a7b0843a39799ae1a2949e0fb89e61e7a18600890e509dc0f601a806213a84ee140891609d8dda37c8586162858e01a874e4a69e7603d8d0201884ea5388e5e27989e2164859a1a085ab42882ce1cc86d5166c2a696f90da2caa1b20b39fa1164c06a1d3929a66b867e1a2828684586721cc90d9163c8de23383ce0d982ae1138526519945e0d6938d161c586162c06a37c80f613b83fa9ab86e5161c06a37c8dda03d8d0e13a84ee2379c967099d6a0f680067b090060e39d3d09dc50203d806a34384ea237827673f9a26722862201681227559ec274d887e161838e49a90121fa80ee3f7820a2cd8155161c4ee15e427714080f601a8d0e36884ee237827670a99da1889c5e7b09c4e161857b0fe83ff9ab910509dc50203d806a3408d0e36884ea23783fe15e81ee161858a14385ee4139046403903209d458b72786222a6458707b805a2ea857f03b9f2d15ec3fe03d806a34384ea2379a3e67f86226a79ec269da2b240180066a68dde6a8450301a857a1409a8637e9aa115ec06a37d8df27539c5a01a8df23768df603d8d0e13a84ee23783fe8b89e467369ec20019e1e401a2b1140c06a32d850294e9d41140c06a1409c5637e9c61140c06a13a83fe368850278f9ce63788122079a3ea79645033688dfa3779cd69039e350b4c5d651f419f580933225489265a440f70b4850279d806a1d392068d68e5e387a19e2ca9ff21a0867e09f8a7a8a282be292827e0a69ff286c867e94480f606787e50b4c50279d806a1d3806213b82d237d92068d68e5e1608e1e4288a7a436898a4e5a0e219da28a8c642d3428850279d806a15e82d215f90d9160c8de2c98f9e979457f0a18d0e1d3829a086821284580d203a9156481a35a39787e63878a7a45d8a9e292457b19f857796f90d9140c06a3408cea1d384ea13b829a14091ae42794da3b9a64642890da3ffa2350ccc332250891e4d345032378f9e17a41bb14081ba6c486226c841bb1879b6901ac1ba01a852f13a86da536900106ee22206e45076e49b0e18a9cf506ec06a0668e2e38a868e1b68f86400419b1a3a3067fc861101ad0a2888819a01884ee01a81ba21391e506ec2ba0aa88de0fe850617a84aa06e9e76436810215d45070fe8506436810214b457715d99ca0b69af115dc3fa10683fe5f294c2718452f43683fa34f8c7a31f89e9141c64e526445f193802506ec8de17aa5e63ce9e767e58a7a397406b06e80690fcdbae4379b2501ac19a0af8a7e29ea22223790da0868d3e01a8c7624b881a232827b091a1c106eca3228e828609e83f21a886121bf86a606ea5910fce22206684ee237845e17a419b06686e206686760fc841f7fc91e50fcc19a88882b60ab86760a9806213b86e6193865a0fc90da2caa00286343f313ba2221b98062237821a081841e7cc83ca0f68c022fb8c11066e22201884ea32d819a3ce9f5614194da0fc45071a082ae066845f436821a107cf3a01aa5a5100c20686c90d9066c6820ad82ae0a9806232d86fe066868e1dba20e0fc41bb02181b9066c4ee099806213a88de0f283da10094da38f90da08680ee923819a109841e1438c066e444270299e95107dc761889b7d066dca6144850e146819a70d4267237826660e440332d83f313086da03b890a4008aea0c7a48e2738cd617993e50f6dbae75b862274343cf0d983ce1889ca669299321009c350f3dcf66ac9c76100996d0d9dda21889e6909dcee28fc42675eb8622627425f25195ed08bce1e8d6422b44783f5066d4ea785868e76840cf03b807f3ab962101ac8a2347887601884ea13b807e39780ce066822a78c9cf66fd9ab20e3812201a926a))) (q (q (ReplayFast.packedGroup 6 0x33a874e0a680263e7806e03d80ae003800201884ea13b8112064867679c8b5e00182ae0a983f60298401064c8de0fc85063638512054c0ee923411342880f701b80b37fca0ae1a040af01b80ae02ca0ae19e40b37fc80af00384ee0188002117806a1d3829a33a8d0201b8026479910602b922a4368d0e1b681520c7892e2508d162064027427802502bc00e13b8062000845e13a806a01b8de237e80ae4418e0a0ab88de78280f606483f102bc0f613c405b29ea6ba7c0a039009e65a46a400f000868e01a829a016918a00080621828682003843a009400f13a806a3768df2018874e000800e0a6805a46280f637d8da202b80b218286a22378e6e319a18e1c480ee2428a6254d953a84c953103dd7ea15140b374c9e027859a6e3e29cc502bc3fa182867d01bc68e000405b00084ee018806a1d38df22d78c523408e5a1a38c4e3008df634384ea1a2805a0ab812606686e62db405b237893a0fc8d8e5fa875a47a400f01a8df23768d0233a829a0164003003806213a800216180ad000c06e003800203d806a36884ea13b829a26f822218096e25c5918a0778c0e30097aa2fb970102bc00e03d806a1d380620a6811214080b23e7a04a46280ae0f4868102cc00e01880f614084360fe84ee01a8cea3438d02000806e04481ce36884ea02c41cf0a688de3768dde3788c0e46b8d9e672a2e26fd9be607b8b8a16288c66f98da263b80461ff81ce6f4a5528db9f01073c87e1b14113003800203d823601a8d0e1d3806213b8cb623786da38d9ec216486320ac9f96416843a46181123778de221099ca6f998ee6f48efa6f787fe21f9661044c3fa01a874e34081ce01b800e00080f6368806213a84ee08b80b36e499ca63b9bf204881de8fa406f000806a1d384ee6eb8f9e01b84ee01a80f6000978e5e2800e0a6a04a46280ae1a083d21a240af0a982b6304406f13b806a03d80026eb800e340874e01881ce08b400f003800203d806a36884ea13b806e6e89b7666e9b8a14381e62cc9032411857a17b406f01a800203d8da201884ea13b8df63768df26df99ca6e49bae6f79bf2079850e3e284f60fe81261a2405b4278f81008c2961cc8671003c00e18d8c1e00080f601a874e36884ea13b805a0ab91061078021016c6e200340236df99ca6e49bae2f9850e079880e0ee400f30780f613b800719f86820ab8451000c4ee0088c1e000800e114867e13b8022307800200384521a280ae01a829a0018a56462400713b80223078002003845201a874e44180f60ad806201680060b480ae13a88de3a5806e30283fe0d8406f3068dde3788d5e94da2e221281e60cc400f01680ae00880f601a874e01884ea13b88de01b82a60ad800e02c83e691883ee199865a305a7126d38f9e0f68ca20d9841a146a54902cc00e03d806e0ad82a602b806a0a680b219f86660f8a71238c9189003c0f601b82a601680ae01a80620a68676044800e02983d6462a04a8e890b6436411301b867603d82b60a9805a02b806a1d3806213b88de0448f9e0f282667a541137f490d901bc0ae01a829a1a2868219983d2256400301680f601b82ae1ed80f60ab806e016802201a8da213a88de001841a0e386220f382422f9840669199ee32380027d487ea0449975101cbe61068b924ac8ebe40190167c9906e1a08c3e18d87ea26e81126b0424370c9bfe09099d50f3c06a3779c3601a80ae3778006237840694d438f008800603d82ae01680ae01a8d023438da213a838e37783ce6ac84070088be610680ae13a88de4ac90067c9868218d8ca214383b90f3c0ae13b88ce237438f0e39c066789c72090c12209092b10e3c41a0ab806e2e483ce0e3a3f269f9a0a7c087ea00043cf2f990064059f2641b8be230f87ea1a0811218d89ba6b6400702b80222e484ea237852e0f386227249a32759800670843cf2e49c0e7419a1271e80071018006401a3f1016c05a0f3852f02b806a13b88de37783d90f3c05a02b806a13b88de0f38dfa0f643cf0088c1e03d806a13a84ee383852e1659231016c06a1d3805a0f38dfa3778f9e991857f19fa5be1a043eb2ca888d0f3c0ae94d88dd0d8c3ce23742b310d9f95016c05a06d80222e4841a01a8da215f40af01a80ae0ac81ce03d8d021d3806208bcf9e2c98e5e278920679d858e1a083f60a99f3902bc0ae01a80f63439ec20088b920d8874e13a83ea08b90068d68e161669c9674f9d6a3238766890459b01a874e3439ec239789c6378859a4f19d3d166dd3e1fc9d4d0fac06a0fa80ae03d8d0e7b080222e48da213a859a78b8de22e49a82787805a07b857d166dcd26a081228fc82437e482410fac2b202b806a0088b920d8874e01884ea1d9838e405906e0fa8bda91387fa481a35a385911a3239912162c43652743eb02b838e40490920ac806a03d9e760088cea1d380624818e5e16289c60fa93c61e1859a1fc8de210d9959166c43665a458b2c98b2236798990fac74e0fb83ea16486b5107cdde0ffe646) (ReplayFast.packedGroup 6 0xdbd4f20909aaa36a8c861329a6623780424999ab26a08b961d985e20fe85de0ea8bba1a79aa26928bda0db8e1a8768b461108e46421878663145df237807a17745e32379282177c69e4bb43d731f83d605d91090f5cc7e05d83d630c851303b875d0f0d6d66bf405708783fa111842a177805614499627939c6a78983c278345df6d69b4a6d098d61c29af5144c0561899d7a7629c2e75c992e0f0c51e073421f7579b1e1899d01019d26601088de0d6821e5b5849e6699a7a1a3806669a851204498be0f099de10281ce6a58413111839d0f0c64e10a84ed087c0420d692662379a025bb998618999ee1a381120f0839e13b864e08743c3111842a087435b237849a1338359053c7fa2f9814e310435b73a83c26c292667338ba24a0926673381120d699090f0d2667338ba21899ca2044990a0d6839e13b9cde18d864e7dd9c024218be61049f260f0435b01783fa111842a7379c0272387fa2f981ce05385a630f432b31c917a0ca835a501443f10f9c25176ce5239381162df45d708190d9174c8de03b954200987ca02b45cf08181bf06f80e50b1c6921a786aa0b144a317485ce146437b0dc837a12845bb98e8ad514bc52e68845b71ef90e916adea23e18c9242744870de8486246459b1f8a521165cb36936459376786266d945477299b0e1899cf5134d9a666644af00e947d0ccdb7a6f8841263a42ff40a906e407908a1fe95f233285b5053c7fa44891264228fca57c814e3fc42232e38b8a2e19e25078dd166459d1e10f9c1104fc5462f784c61349789039c0ee146409f2378ac62b08abe26f89c228a8a2e28c8aa2285974a16a83325d4869e1a3861219382227b48ca65c7407f02780822f4813e3bc89b689488762af89be28a8aa228592667c88e6626b8442039884a4b588a20bf807e2378e4a623975e5c1987e0778dbe078407f4cc9626178807d0bfcef23ea982104fc9c226d82fe027808249982628948abe2a8800222e882228c8a160af813e02742ff0bf89b626fa3a90bfc09e02089ae027926602789b68948ac23ad82fe0dac4427c842ff02789b68948abe2a892d602789b68948a2a285884a26488a23ea988662498225c2976236f81de4e0413f26d859289440e728a8a16264a605038c0e25ce975a132972d038c0e23119805038c4c61379815036cdf66db409f16e81120dc85ba01c8a2a285a13e20e80e213880da088929615e8596000922223789be2708a2e28590da027819a26884ae16a859a3688369036cac62af89c2036820204f803d038c5ba01c80e2110a5b5038c5ba01c837227084b203980e211d803d039c5ba84f8ac628a8a1620e807228c80e642882fe080a5a1039c4b22b18a1616ea13e01c89c228c80e624491bd16ec57a94b8a1628a8846111868916ad7125d786265cd459b5de988e189983512bd8725dd862660a449708884ae5ce84965cb44af12b849a601459715e8abe2a888be28c8a1616482be03e810a96d45932b18ac22af8a322a89222428899280882fe05e88b1161c586514458f076858b2ff85a60fc458794b857b01ea109151c5462f744f767f84f6695457315c84966958db269745736818db267f45475cb84ba5c5452f74684d26e7451b01b90d9141ccae13a87d900dde8e00d90fd140cbc601e83a113dc49668944ef0e6913e005882913ad2ba0049511117dd2e2dc9a35116c03a55d441f247a175106c12e4ae4407450915283591025ab8a8681743533b68351100e1ce03043f301492f1070c522070401b2d480190dfc37e36643ef33a88690f9cdea15c43270c984f90f8c72e26c90961b28f5a1828b7d006c01a1ea43d703b95f50f4c4b2489a2d10f3d27a7bc8ef50b2c2ca3bd43bb50288ca0b093dd0e4c39247243676a284ca68843630239fca25b42b358e802643140430108701073d08240a906e4098fca2f9808e2e387fa10f8c3e97280c5010cf2649b923e01c9276073842a1118f163cf82b2758926e48f807249d81ce10a84463c58f263cf82b201084b6725836248f807249d81ce49b842a1118f163c98f3e0ac92666099d5a74f9c266088ad6909850a32b436348f807249d81ce49b842a1118f163c98f3e64a82b30ac869e0d88cd2659436349982b21a483626aa81de7849c6e1479e522ff9e290d8c3620d98fd24a884ce6a89a8214284ce0e3e426679436713397525d2971e47197410d8c4ce5d197225d391c65d543335b696de2b542d342287850acc2421338a89090da0e1279aa908bca22457421f1278b762d999f667f91c662a41cf47b82ce2ab9276237834619d81ce0b390d9073cd3e064c8ca03dc0ee356404348f807262b9202662804200492764999a1e1d99a2a2e681922da8e163899a120db821e111842a68999d203d808e2f9850a12299ea322845a44341939538f2668d411311092b503dd29649998ae9099a1d02bc03a570406f00e933501ac8e296340634848211009c03a58e400f7f093e5000c06a1d380028d7806e01a8d02)) (q (ReplayFast.packedGroup 6 0x8888de08781ba13382c1087d2663c980b25c9822223786da07380ee41882b1073c8ca03b8b79019d53e42892664b281ce019876a08783c1073c07a089a65e098413702c80fa0158f2e3c988de1a4868e54f825242892664a092ca03f8d3e04d88ca0868c7626581ce09e92e102cc0fa0158f2e3c38f323c9829a2ca82ce85b9ff22b582c654f80b21a38742043825201e91fa09290fe21c818a8e84253237806622b879218983c108fd10611491e5087c0ee08f41f70a690a2094913a17241cf8b6821d03ec0560d682d203e414f01481cd03ec0223c98f2e01582220c99282499814e07d849e2d999fe0fe811210a98aa67381f203e41f701580223c98f2e08883264a083fa499814e6899a1e67a811210a98ae67480522f981ce0bf81f6513853e14d8b6265c9a2e2b79a19053c0223c98f2e01582220c984ce12d8332499928222a8b820b488ae7228b660fe88de044842a63f9bfa076814d0ccc35a01543270c983320d6c2d254f433349997260b4926612d84ce3429332076811263f432723782c20b480660939a32662868e1899a110b4c69209342c323799c654f9982189869e66a42230e08056088869e54f42233cb83823c984be23740573cb8f26237805608882c21a784bd0b0c0563cb8325088c0563cb83260158f2e0089be266f97a25e98f0e3cc8f26237869e0b18692088850a09381b685b90a20a782ae63a931e6de833202384ae420424f436a0ae488423f237823e588a0ae7fe4223088824e766861e6d8424f18a86226cb42236fa9aee1899bb5087cd3e20640fb02387fa01483f203185a64eb8fbd015c24e06d821e03e83fa4998f2e110842a088805619d86e1088da2a6779a7a62f83f201485a607340573c98f2e499821e09381b603e844210a82c2081821a0fe829a23782d208886921a7838e015807a43090a24b28d3e03d93e9088d26608888de0d6a52605399210e3d26608888de0e3814e648994a0d6863a1a7992d0e3e52677e869e18e9d790b4c42a4998f2e3c38f323c997c25f19c1e0d686aa4848ad67198cce36ca69e32f414f1fe814e3fc8e460b48fc10b0daa67899d5e658858a71a424f4368f263cc8f2e0938f0e22a8b522d2807a0b38b2a0a6824a488a10a7fc90fe50d9fd29b882b623da4ed093c8de488a0ae1a386920b084d1092d13a4b29505087cf263cb8022087807a3cb80226a58f260a69d520d6869200d9e0643690a21d692ca180421f6a59e4e2379b5a1899d8a754869e0d640fb3cb80224a0821e03e9a960b69b59087c1b683090d903ec21e13b9ff2194839a4a090a203e90da34f85122068c360cf421f44f8b4e4ad92824998f2e3c988de134824a093838e1428bfe0ff821e019842248692a644c43ff0b69af50e3c8de4a084d244f8b4e0e6801212282c30d6821d093de266d2862675e424b65898d6189992d08bc11e05941373e99fd23ea8f323c9822e9ae87763e9801e06d9ef60a7802223780ee04d81764788c7647791d64f98aea2998e762fa881a0d5a30e040902e4fe892e712a66e2c4a6fe3088e3a43d90a61078da636f8cba6498fc2032422f03b822e93382b208b88de55085560918c7635686f219d875d08bdfd23e941ff00e93a1066c03a27541430938a4102dc1fe050402302d8df200840b78888023008838e178402300890da02d86da049dfd240040b7488802315f80223e980b61a2868210ea0f206640b70088fa6888838e08b80b631a8bf62fe860a75d40b708b80223e98faa04982c219d843a0a982ae3cc85ee30780ee02d86029ae881e83740b70a685d2808a0c609280b50b0cc1e408867e007a16603b8601049c0223ea85ee27d8c1e0b09541008c5ee0e3822e3798df20088f961c083fe19f8c5217784f9008cdfe15f822e3e78f3200890a208b85ee15f8dfe3e78f32008812630789f603b84560ee460334f83b9008cb2a0a686021a2868210e8c522df82ce1cc802228b8fd1180e5be830457f17b838e08b829a2daa04a2e78f9e3e98f0e37f8e32463857e180460b1a48325180c6820c9869282b90d917bc38e7c18f261c08faa3e780023798ede1a484f9179d1a612145df0f7869e812459331d894e24b44af5e790250e3c4461a2867e0a1838e37983fe10486fd0e3c44631e807e111a45a412433f03b82b108bcc1e08b82c327188de03b82c2009838d066d0a206682963b4422f12b8bb62ec8bae2ee85921a28c5e10e8fa63ea8f321779ef60cfa02e08b85e31a78325177e166428459312b8bb62ec86da307859237983fe3cc8f969ae80ee0d790020c783b9164cfa63ea801e55044af2ed8bb2307867e1a08c5e3ea8f329ae954223780ee0b085d20e3e46a0ee40f723790da34f80f50dbca5a12b8ec5090d4f216382426aa836e1329aae69992121a4804265f9a6e49985e2177852a6a083aa2ee9aa2044842a0e398c5163c4ce131849a77b9cee2378042799858e01e869e164458f133926678a83aa0e68bba794811210a99661639c6d) (ReplayFast.packedGroup 6 0x9d1400303b833e2be833e00080ee025805e00888de1b68aea299831e08689162c490f643e9ff643b86fe2738e427f5a6c20038cd5001e13a4f9400302980064898001001c0a602886a20108702025805e00180223649802086820683b88e611840a31c080a63ce80a103dd0fe86c404300080961c080223b6805e00180a63649802010922602886a203e40a3001802202888dd017c122017802203d800201c929696d9f226ac868a0ae812627e823e05c41270178122008999e03d80027c89a824a59ab227288de4bb868e0aea18e27e81cd000c0060088001048c2ae1a280f7001802211080031298001017c05e00180f6000c00213e40f7017800600884a5017c05e025c0e61b687ee04990d9017c19201c84420e98b827c8a57a03d800284f829a00881b60258da20178a5e6dc8252080888679482da6d981f644a81020f5405f03b8122000802206b825201781563f68fe24238fb61e081ca7948c320db41cb00888de3228dbe7c79e5d06bc0020018022092409706d80ee1109f2201c80f6000a13e00881ca07789960258a5e0914097008a13e01c80f600084427c880ee072820206d81920259e2a06b9ad1077c0ee45e803a1919405072ce1222d9b7258241af493851640d409706d80ee064807211083a62e08b4a7c880f6000802201780962219b7208082da6d982ae07d409704881563f88fde3ed905217c850a143949e0259c6d064c07211083a62d29f2203d800284f80060089ce673b9c960649cd236f805e06b81ca03b851a0809aba0cba0067028fde284905214285f1072c00600881e672541af00880067259ce60009cee36f8e1222d91b5064c006008807203d800273b88762208886736a3ee73440f748b80a700180220909d6229a9a35028c5464bb849a4ba406b35e88da0778dad00dcb0a45d400701a86fe00d80064ee4037428800701a80363978476138829a008800602881427fc86760ab91e617380a61b940a30019ff201a80361a4869e001828639789b611b84e2160802229e86767e586724a682fe47982da23e40071a4806a11b869e1388022237819206b800641082fe12a80f609f80ee242a48a0b6851e6be400701a803639792060649b8e19f81ae001844e0fe86aa1a7823226d89c611d84e2000829a0089f5e05085ce02898965d983c6221987506bc06a00d920619f846e10d83f602985cd001c06a19f84e200184520aa80f5064c06a00d80221a4a20e4a68a463978a7a26d846e138830203dc0361a48e5e29e9e8e7a090d9027c52a0bc875a4f4406b00d926e00d804200882e900dc6ae008809e138803601a937e82e870101ad45200d809e13892661ab869e1a4829a00888de281a0ae01aa0ba82f8bc648385aa4ba8676130819234f84a101ac09e1c084e100dc09e13886ae1aa869e0a6870200d9226483922e13a9b6e3d0801201c858610494525bca27a8368ad64328f1a8d1806a4aa403706b809e138870200886ae3d18b0a1a4829a072928222a807a096867600d82b603d41cb02784e21a78022237858e4ba41af02784e2008824268d409f1a7869206b809e1bf846e1b8802223783ca17a86760ab82b682b91e60939cb21b98d3e07289b67e5409f00888de1a783ca17a86ae1aa8702099825a26d8b0a0b1809e428426706b80221a788de17a869219d82ae82b91e60e197ae0c341af1a7802223785ea09982a61a082ae0c340f7008870206b80f6073430f1a7802223783da0f286ae1aa86921c0824e0c3a0ee08682060218ccd0c3c02253c42a71a7869211b867e1a082a6113843a1a7869200888de0f688ce82b824e081821a0f98152147852678542a71a08022237826617a83ca0ab80060ad82a6109820609343032c9868200882ae001a74610985d50bfc0222379a4a672861e66741eb07a90be8e042d32888fb10b0cbbe3278d250a0c0ee2254263090845d097dd3e1319a81094de2a36f9e21092dd6268d9d3e725805e048846a2218389091c762082423f2aba719089ce4e3948b7d088c4c662f421f13284de62b41d37489dda36c9de506ec4f65fd97fd04dc5721268db21319cb5044cdba3719d2103ec08608640630188e05015c07248b4023015802242840574ee80231b681260158f9e436802234f8c75008d0da0158702000802203e8112359a3bd044c0563ea40fb0158faa0c780ee4fe805627390da1c0829a237940a390811223280fa1cf846e3c18bf2124a53205f8141044c8de091a1a224a8b1d03eca664fe90da00089b629e80fa4b88856247a38643c90fa83590ee84e93e6991828234e81d103ee69a9a88b063a7a455015c0561bf40b309f8186808830e081409f0c08681019c94e097405708880563cb8f323c980220198abe26d84da49988be15e811202784ce37287c6603406702c90a206e80223c98f323c38f2e03e80b20158136019821e08888de1b692ca03b82b205d9062232421f42882ae081823e4c7a40a0b141bb3c98f0e3cb805602c8136019869e)))) (q (q (q (ReplayFast.packedGroup 6 0x3978b0e141850a0df800a111842a097c25e3b084c664a843e756437f48092661048e5e2c385062f38f1e22f8e623898fa61cf837d104c37a0138f1e1c68d5295d440f22184de133826d102c90e1668141100d1fe4a092760f040030008f6104dc00204d426300082610ffc00212541bb00081b904fc00204f43f700085b90fcc0025ca439300083910f3c0020f343e300083e10f4c0020f442cb00082c90f9c00249043db00088510f5c00227643cb00097f90f1c00220043c300089810efc00212343a700086cd00bc00200b439b00092d90d4c0020d4438f00086550e2c0021f7438700091c90e0c002167400b00080090dfc002373437b00084fd0ddc0025f4436f0008401069c002069436700092710d8c002459435b00092490ccc0027a7432f000854d0cac002804432700089b10c3c00263843070008cf90c0c0024a342ff00097190bdc0026f042f3000837d0bac00269542db000984d0b1c00261242bb0008f4d0adc00270e42b300098450aac00269342a70009dc50a8c00272a426f0009d15099c002610425b0008f55094c0023d2424f0009dd1092c00274942470009ddd090c00276a423f00096f508cc002617422f00096f9081c0021b241f70009d1d079c00270441e30009d19077c00262c41d30009a15073c00264541cb0009c7d070c00264041b30009a6506bc00277541930009de105cc00265141670009df5055c0026b241270009d2d048c9066c9411f13184ce011411b087992103ec0020118cca03e8dbe0784113044800204682f6694411b1378365044c04675184c66a240e300080e103ec00269584ce3e840cb00e95ed031c0ee00e9611030c00203040b334d8d59026c5da19f409303b8459014c0025f3404b000a545011c0ee0128046146404b000804a748404f00084b1012c1e66964047000804a71080460fe804d012c04610a8041011c00202480466b19d220149de614c804a02681d20c1409b00080920119ac67488052779853201280b271080c6650809a0c1404f01384d5031c0020119ac60249d220149de614c840a13c40b300080920119ac6748805277985320128c025278f7e6509bc610584f1024c00213580027488092710804e102840e650a13e776409b0008db69769dcd013c0027488052779804a0268db60749dce111a5da013409b0009d220119ac60149de69109f2641181b614c80ee17d40930009d2201284b21579db2024809a02c875a52040b3011842d026c002014804a026409300080520128092026cf7e074409300083fa748837a01280922829dda10899424ab80b20f5409300084b21579d22012809265084223df9dd9024c0020de8046012807204090b60ca405300080420149c4201284b230385667b68a1297f405300084d60118206014804a1129079014c00212c8002776800274880466b18be24098fea148809201281b6696811e070816623182f276c856e3658f7a77b404f0818047000804a06d9d22014820265084b203e804623f83e62b7921223b9eda2f59dda76c9c42108875a023851e0ef40470008052080994269680461359d2201281b6779804e0748bba3df9c4202682a29c99b39026c40a0238526406405300080527739d220128cbe36d81127799dda2fd941e0008052773804a32f8112776882608640530009dce01381127769d2236d9de62fd80fa01298523e98faa7bd8f7676c875a0ac8176014818a89f84b1014d02e16491ce9be404f32f804b01380520838052013804a04992520268e05014c0020149dc2013994204981b6266815677b9dda37b87fa2e39d227798422523a44e4498fca47c80c9014c002014409b00084b290f820d013c00204984d601c839a000804a0dd80c6049899a02684d6046912a74882026b1804e67c809e1969db1013c00201283760318126266809a135811a44a81220139dc20809ac612c9d22157847276c875a0bc847a29e81424a589f9031c0020318e0684f84d5031c002012809a049a46215984b1012c0020129dc2014c1267c884d5013c0028fb84d5012c002710804e0009dda01299420498122748840e0149ac60809a5a773887e03b9475014c0022e38da206d80921488be230e90263fa9a5a05d822d013c0021358002710804a84f9941012c002012840a748404b0008126048804a03187ea0139dc27be84d5013c00236881b60fc87f67768156773404b0008052013804a7709bc66ce8bd297740c7000808e0498da206d80c63f3906e05c9dda0fc826e7709f226f1417300081b677b80023799de60d89d21049c00204984d5055c00237f9ded049c00204980020488da206d844610a9dda71083f2770a2567be41271109941048c002135800205a9d2242880020a789967738da206d8ae206c83fa03f99421119dda1ff80ca3f2905203b85f903ec00277b40a70008431025c0020259b85028c41a0844097000852e12e84c666d405f1be8395010c0021354023588960e2479601000c0021b690020008022) (ReplayFast.packedGroup 6 0x92846607441bf4c7856206f426f1fe826d090c01a3e941e307881f61fc826d066c426066423336a8da607d4003210800203242171fe80c907bc0c20bf813e29341eb24589460c9408b24f808a58141a703b93f9033c7363b982960c2a0ae06982f20e08689027ccbe033803a0c790a20018eee32f803a0c780060ca8ffa2658aea032a656464873699193fa34e88de24a83621bd81e20278241033ccbe07180ce0ca82ee00140cf3fe81c629981764f9800603390fa43ba6c223741c70718019033c1762b98cbe42891da4f98eee032a3c64fe887622480ce075c7ca23741c71d08cbe0038cc243041b307581b207181ee6af41b33d99ad502dc0b604441933819212013416777f87f67804117441845209d40eb03a8126341926610c40eb0a6811647f80420a6811647f80ea2f08ce606480c1045c1663538ce603a9f723a18115059c16633f8bd2010416703a8166064cad22ae8ac62ab92a235a8919059d26603040eb499843603a41572879f8d049d266010411700690d903ac2fe010813e22740b326d807e7bc40ab468a3d1003c03a1dc400700990a24368c765af800e02a800609d80b20328a621e890fa43b827a4ff8b0a19d93e603a8cbe0cfa13a38d8eda0c1805903acb0a29e80ca1e890fa2508eb20cf40b343690a202a827603f802600380065af8a7e19d93e645b8cbe1648d5a4ff8b0a31d8aea0cf8fa62998e763b3a38263d9c4a43d8e3630790a69c1825a85e877632d841e4fe40ab31d90da42880265af800e00180aa0038aea3e5833e3358e723a693fe2c280b27f78c3684580c902cd1da24789424fe80ca0d581021e78de6861890102ac02642890da003800632f859232f8c762ba90a20cf8fa630b9c4a0ee801e4f9400743690a23fe8faa0018276845833e31d8026032912e43e90ee5af8e429a3400731d833e29990a200980aa032912e43e96be19d90ee390800502ad0a231d80268b986764fe93e624790565af402f00e9641009c762581400f237829a00380260b786ee00b80aa85b9fd272ea0ae115964258487063529ff23448e824da815a72e96120cf8a0e89996223aa917a0cd8c1e1d3a66603240ab1c3802f23780261bb82de00388760a6803a0c78eda00b80aa32f894e02c93fe2c2879a0ae838a38d81160cf9c1a4f940b3604833d02ac10229f899a1d392c23308e12085a26a2c29556945a1224b480a900bc0ca2988eda21d87a287090fa4ff90ee2c2802e0a492c238d843a001833d009c00e03a803a0c7802633580b2032833e1e890fa43b90f2835894206b8e72849827603f800a262812502cc8760a68a7e040800a26681ae24793fa2ac83568b987ce31690d6947883e0dda2bd009c2322378ee60558a7e040800a009899a23281ae02c891e0a18e9285693f9055c8760328a621e890fa43b815600782924f98e3684e833d055c2a623240eb0d79fd21c3406704080c9003c8de0a68ffa1bd8066003835e0cf8e420bb816631d8e5e2d58019003c0662378ffa1bd829a00e831e03a94120cf8a66390816696a9206003a3861e893fa03290e22ec8355003ce4243e90ee84e800d03ac31e00e86f62bf8eba03a8156032899a06b8b2e84c833d055c6f600e89421e881ae43c898a835812723493f903ac0ba04080ca2508a621e881ae43c90f643e898a080a0d67fd909a4fe815606c81263c0a24a20c8805019c8de3fe86f60198cbe0d7800a400831e0408cd627380ca29881e9019ccbe2378ee6113800a03f80ea0408276032806630c81ae0649fe225c8359113c6f67f4a48510ec01e0458fa60e2436324aa2810c9e28e032426b19d8275066c3c637e800101bc44e064404b00e88f1009c29a0d8401b03b804a1d2819a01b83965aa80267f481fe06985fe1d080ca4748c2a0c98d3a10e8d86062801a115a18a0c2841602b826a0198e7656c8642456916a419914a18f851e374443b032832634e91d20099fd207f80c62c5845d0c9d1d20099fd207f82ce3b9a166811843a02b818a11586b2031419b1d0a0ae0ce81fd012c04a11640bf09d819a02f404b3bca74a3bc804a1d083269d1a7324308dee377843e086404b0128faa85c818a3a3445f7fc80ad116c2ce1d0a18e4884383181839205e8381065cd4624a8a0241791422a1a0d65ab401b1d082ce3b9a6fa21796c228b89c226f9d760658d7223b8019032c0ee1ca80ca524430f7f0a6563ea42a71fa88761de830e0a9442737c8df610942eb1fe82e9115c03a54a444b3ea800910fc072010443b1d4a21e3e444373b98eda10ccf9e014442f71887fa714417364c98da1858171048c12204944270a981721fd81ad0d6e12201040ab0d680a9104c042104804d108c0ee108820a10992dd108c04221d8421109c04205a8416108c882103a342044441700e8209104c21a48780610d1caee1a142c30b0834649d42c301480c20108f1e0b0437f27782310d1d20249984120df8b0629483461418a26338437f4809266104923e01c8876)) (q (ReplayFast.packedGroup 6 0x23c04a2f1829a2ca807a37ea3de6db899e326818a03592ce173407b008837e293837901cc0160128bc60a68022086821202880724b3810601a83f20de83fe4288f0a062816e430801a0be810e47d40632f19b6e8f7866e06e401785b804a2f1804601880160de90a23c792ca01a821a37e83d249983d655040632858a3227090a2018806b03f92cd018c29a0af807a1b440470088a1a28e8ab601583e60114017012920e0128bc60088056173921212181be086829a06d83fa48b8016020807a03b84460188cce6db86be3688cde37e88de032814688a81223708171018c04a48b8082000850a21d8d063e9825d012c02204f82fe01080c2293895601480c2010813e00882fe29390a2012a1163b28d0637e80ca4b881c2025404b0308042428813e0bf80222938cbe012806a014833e3e98d7e018406b0308042327810207c81be045406301080ca98a8c2a0bd404b086809696081021df40470af90a1008cb0e011806a00880b62a9804e2458062084804a32f402301a8b0a2c380da89480464878022032800202387f6046821e088408f023811e1379d39008c0da02d8b0a2c3a2520118aa6008a2da32f833e049a0420764023036921e0008bba02d806a2c28b0e894804624582760e88262013820e01e8f2203e83c204d8022580808e16f887a68a40b701a8b0a2c380da011891603980f648780b503dc0e604480ca245a2524888a7e210883a04287ce100819d01acb0a2c380da0118aa63ca8f3603d80e604480ca039a252245837a6db814e383a6d64878c66140806a067414f0de921206c4113257894a08240f70368f2a2c28b0e89480462ab8aa603d814e11080ca2f1837a6db8916083824a484841a33b8c52552818615a83e20708112059414f0368f2a0d94113082892e2bc87262cf40f72c380da3ca837a6db8b0a894a2da0d940db0108f2a014404b049921206281ea4b8404703680422c28b0e01280da0448aae098814e3c8843e1ba82028948372011840e4b8960203d943609583c1011c2e2011414f01282e2000413713184de0b99b1d036cf2a04d80da015805104dcf2a2c28b0e8948051036cf2a014804a00084c63ca81122c39d3e04d80da0de413701280021318f2a0448b0e0de992a7569b6e1fe80ca2668135044c04a0448f2a06b84c6753404b0538b0e2c280ee010a252023804a32f817601186ee55d81d300e81c905dccca009408f6879a7a13282a9012c33e2c2808e053811226680ee2c3804a05d8479053c08e2c28b0e3ca9a920de8052036a2526db8bc66a89a8226680ca1fe8aca631408f2c28b0e039814e68d9a92098837a01485c21688f36036a2526db82766ac9aa26a08de22e29aae110842a63199e61fe808e90aa422913414f0398b0a2c38f2a0108112488a25205389aa07492b629f839e89141d329f810a111a245053cb0a2c38f2a010a25237f81d268a9a7a6a585c21688276110842a62f814e67741d301081d217084ca09d844200041d307486ee237421769c98b66a1884208541cb03b81c908cc0ee3fe422f90e8cd507dc0ee06641e722483cd059c16665341df03b93e5076ccbe05d8591073e4fa43641cb0c78005070c7ea0a0419b027833d064c6fa273414710b98f9002cf9a002413707680e5049c79608289223eb401307f9385000c1460008046064812600480ca066826204da69e1088dfe0ba82a904dc002049804632f8cc604d8aaa0b0815607080ee58f41c3000804633183960c789cd055cb0e096413700080460518cbe332819a004899e11f85ce06292e503ed2128a3818e32b4013051821a051899a32f8146261899a0498002010804e01180120ef839e14282327b680f9004c146261899a0498002010804e011844610a823203e8caa142848a27b80120ea41270008125021c01a043400300080c206681369348136032800207081ba07d80861fe815504dc002066814626680c22f1899231587ea07081ba06d8cbe04d81ce07781c9029c0a63e941df030842a0e941c30668002030814637d81c207c8b5a11194c5070c19a37d80023a880c1066c21a0514157077849a07040870aa849a0a8400305181e60218002083927e4998115021c15607981460a6819a09b88a622889920b080ca0918bc64af8f0a08f822e29380861ae85e63e9422f0b682b21fe822d08fc23e09987fa0b14247051815609b81e611288a6091426f051815606681e634b9b6e3ca824707b931e045419b00281570798146055824a266824603280527be8199092c20e4848e0d055c1e60518dfa000820e03a927e05541f32eb8df6264a3dd079c5ce051821a1068bae484848637d8fa60024147039814607c81e6039414705181dd091c8a237d8dfa26383c6032423308c824a36f824507dc1ce09b81f5079c1da074419307384ce077415708381922f087ae3778c9e1068d320638eda3c78f2a04e81567be8115055c20e0648c9e0a682d20558b7e38c893244f86ba0bf8ad5072c1f607981ca) (ReplayFast.packedGroup 6 0x6cef20058cd9003c0ee003801a1c380029919fc237780cd006c00e36881f5003c00e00c8aea00a80ca8f190f2805a0d624a87c22318d4a235a5027da81622a5801a02a8996008403303b870e00bdff2000402b000802a0cf82ee0d3402b03b803a0d0831e4e19f4e072402314a85421529d4a7219072705401b105892d003c0ee00b822d000c03203b801a000801a00e90d9000c33e027855600d8e760068aea00e800e000802a0188cd67d9a61624b8eee032401b19f802a1558c7609f80ee496803600680e603fa1b2808833e05e91c20759621006c002155803603b80225908722006919e42e8c76003802a14e962a10580ca263810a31988421e3805658840231558c767f48029006cd4a6b3400f00c8cbd000c03232f8002032801a01c855600aa2e609d8a7e14280ee00d83b20038756018986a3e78016436929e001400f00aa2e609d83b203b800e00b91723a0872203985ae01180220cf4047171805234e8559008c02a8b9827603b800e45c80e616b802e00e83b22c88a7e14284160528046008a4ae674402346080228a4404709d85ae1c883b214280ee08c8f9e61b962226da5ce709401b00a8002032801a06085567f4804500dc0ee02b81dd006c0323eb80c6010400300087ea00680ee00d870d012c0fe039403700080361fa801a00c804303b819a43640371fa801a03b822d006c0ee006802d000c07200c8f5e130804a03b80ae00a800e45c8002039803a2c887ea14282ce0108eda0cb833e02f805a03780921f2962229e97be00d886e050405b03b800e45c80e60b3832e105814a165833e3b6874e0fb80ae09f803a2c880921f2962226d8a7a0c18b0a5ef805a089839a1eca71621b8c52304804e0858cce10240433d7804a00e806a08c40030398722005805e168800208c8b023aea1b64659ff68b792561058cb625e80ea010921e078404b1fa855631d8a6201281ca01dc0164a790d9012c1de1c88e8231d80ee4768f5e142875600c84c200a82321b08006436891621781e6869804a064822a03f82b60ec827501ccfae0318c9500ac02a428803203b802e071922100ad0a200c80ee2c68f5e130802a02b81fe00380c609c8e821c887ee039818a01c8232005874e0cf8a7201d919a3dc8f6a34e8a928ef914e30785b501dc0323d784c2005874e262818a142906a45882760e488360a2a3a100ad0a203b81fe428803a3448d4a00c8f5e13090a23a087223dc919a46790ee41a90ba458827601c8232005874e0cf833a7a1a50607e80e638d8c1e0eb82520b2841689280ca8b6810600a811501cd0a23d78ef200e806b19a88dd018c7221c78cd5014c15a0579eb20314033014823a00c405703b833e00e87ca55d403303b8052015803200b98e6466906a43b91964298722368806203b84162bf8fa600b833e00e800e2ca80920c6a0860b382325888eda2838b0a5ef80e6022814a0f640630cf8e7600e80ee4e882727a1863e024861a0d7405700c805203b802e0cf87223688fa603b802e00e80920c688664988231014c5564288c760cf8a660118aea00c80522458b1243e90ee43689927ae80c9014c03231d8aea011833e15d8051012c016012405339d8c7636882762faa6fe43680ca069805204085c629f87ce7ba883e2ed9021014c5b225f89920698196032404b0648001011c0ee001403303b8d1202b831e077402b020a2522f498f226b9f2200a9efa29d80b20dc80221a08efe00c838e0d48aba0b590ce0a387d500cc37200584e60f7847611b8f521f49f8e885828e37b948a860402b008808202ca2527be8bd263c802a00c8e6a861804e24485cd00ce2b6393860e0dc801633c8f124028c621f496f239aa18689e85ce00f842a04aa4fe306402b8949ec20208bd263c9efa00580323b6825a0ae8cf21d3a45a994802a3e9403389480822f498f27b08372008814200585ce04b812a04c804e1d38eda0aea45a5ef402301d802200c8bd28949efa63c810a1834033008807600580462f2a1ae1ee810a0a6803233c8099011c02200c83b60ab89f5008c0220da80330058385008e6aa20580760ed80220058cf20a6822629d89b61a2868204183ea0c840230a68a7626d80161a090d200c9076428401701180160108aca00580220108bce0cc40170118056005804a0298051005c016030802207b84820bf813e3b68d0601282ce1ce81a20fd40170058dfa014401700881ee00580622689cc20124063226813e00581cd012d0da005c01601380e200880622ca8eda096804a0b0806a0b38ad632b813a5db8b3901ac01601280620908261012ceda0188b2a005804e038804a008841205a898a04ea601018c01601280220cc90a22f3806a011c8de1bb8001005c04a0058072011899225f80862f190a201a85ce931922d011c072005804a2f18022011899a01fa3de6db8ed632683f22b582ce03c922d011c072005804a2f180ca7be808e011807a37e8cbe6db90a2054806a16980020f28e8a1fe8061))) (q (q (ReplayFast.packedGroup 4 0xce80620c48c7600d8812400406301a831231d802201840670ce831231d806a0a780360d140633ea8f9e35a8065008c31231d802201a401b006806101ac002451406700d80661d4a1c900cc03217340671d480360c2406308680e5017c212039401b00680e5003c00e039405b01980e5015c996039405325f80e5011c18e039403706180e500cc17e039402f03480e5005c0164a2402b0008151008c016497401f0058d1d006c992032400f04180c9000c0ee155802e4f7801a08c940200381a6000833e0c38a6684c8cd5006c01a155802e0038076069401b03b855600b8005003c00e0008732006400f00390da007a0a6000401f142800e231802e06a401b436800f00c803a072803200e80ee0038cbe0c791da24d8d4600090a2006823200780ca1018a0209a401f0a1810229fa1e20af95420cf8236868401b00c803a42888c6003850a008a04e27b801a00080163b38d1e0078e620554023006a646000401b00c803a0038cbe24d8d46231850a365801a03281ca2648fe6093401b0038cbe00c831e00e8cd6231850a36580ee47791d624d8aea3519ede1f0a3c60d8840698590f239f8e7a835a0169408f6e216852a1548dd2309911244d801a3e69d69) (ReplayFast.packedGroup 3 0x4fe401b21d81d200840130048021005c3160074013000803a00581c9003c05a006400b00380ee002946a004402b1558c75002c00a008c0020cf82ee007c95631d400b03b803a0028a7a7fe400b00e831e23289b600e81ca2c187a603b831e476834a000800a1cf8302007a18600c803d007cb0626d873e0c08ee600587a600b90ce05086de081400b00080162c1800a2948431002c00200587a611b804e3438232237836e1bd804a00240170078015000c00203b845600a400f0d0831231d802208c800e1bd8091003c0660cf80220ce806201a8cbe112800e30a806d01ac06a)) (q (ReplayFast.packedGroup 2 0x8f190f243da0d63129ff62b6a3cd005c0020d28015006c002255802a03b801208c800a2bd803a0c7801e5048eba0068cbe81790f63129ff6516833d006c34a03b801a0098056017401f0d2831e00e80ee0068026010945200e800a2bd80ee81790fa42685ce01780ba012805209d9f9e) (ReplayFast.packedGroup 1 0x33e00082ee255800a51480ee31d80060d2800d002c33e000801a005804600d815a00482320028af603b82ee31d93fa))))) (ReplayFast.packedGroup 0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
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
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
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
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z622:=zu 12 0 [13,14,44] (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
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
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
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
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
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
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2333:=zu 45 0 [44,47,13] (by decide)
  have Z2336:=zu 45 0 [44,41,13] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2339:=zu 45 0 [44,61,13] (by decide)
  have Z2453:=zu 47 0 [43,39,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  intro h14 h16 h64 h70 h78 h88 h90 h92 h93 h96 h112 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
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
  have good : Claims4 f s27236 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 14 3 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z992,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z992,Z992⟩,⟨Z1858,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),Z1858,Z1858⟩,⟨bk113.2.1.2.1.1,(zp false [18,20,53] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z185,(zb 47 4 (by decide)),Z185,Z185⟩,⟨(R Z1146 u70 70),(R (R (zp true [21,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2043,(zp false [3,20,29] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z2773,(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z386,(zp true [19,62] [32] 0 1 (by decide)),Z386,Z386⟩,⟨Z1278,(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),Z1278,Z1278⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R Z2888 u88 88),(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [7,19,59] [] 0 0 (by decide)) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R Z1571 u78 78) u90 90) u96 96),(zp false [3,51] [46] 0 1 (by decide)),(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96)⟩,⟨(R u45 (R u14 Z2339 14) 45),(zp false [9,20,29] [] 0 0 (by decide)),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u64 64)⟩⟩,⟨⟨⟨Z35,(zb 22 3 (by decide)),Z35,Z35⟩,⟨(R u92 Z1029 92),(R (R (zp true [14,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1886,(zp false [29,33] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨Z2652,(zp false [18,29,53] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨(R u14 Z255 14),(zb 55 0 (by decide)),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1162,(zp true [22,38,41] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z2060,(zp false [3,29,53] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2796,(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),Z2796,Z2796⟩⟩,⟨⟨Z475,(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),Z475,Z475⟩,⟨(R Z1384 u28 28),(R (R (zp true [31,47,62] [] 0 0 (by decide)) u96 96) u112 112),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z2959,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z2959,Z2959⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R (zp true [7,31,61] [] 0 0 (by decide)) u96 96),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u93 Z1614 93),(R (zp false [5,30] [40] 1 0 (by decide)) u70 70),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨bk49.1.1.2.1.2.2,(zp false [9,30,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zu 61 1 [53,45,29] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 11 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u93 Z1082 93),(R (zp true [19,31,55] [] 0 0 (by decide)) u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1959,(zp false [51,57] [46] 0 1 (by decide)),Z1959,Z1959⟩,⟨Z2681,(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),Z2681,Z2681⟩⟩,⟨⟨Z333,(m.conC 7 (by decide)),Z333,Z333⟩,⟨Z1194,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u90 90) u96 96),Z1194,Z1194⟩,⟨Z2081,(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),Z2081,Z2081⟩,⟨Z2832,(zp false [24,39,57] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R (R (R u92 (R Z1462 u90 90) 92) u96 96) u124 124),(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),(R (R (R u92 (R Z1462 u90 90) 92) u96 96) u124 124),(R (R (R u92 (R Z1462 u90 90) 92) u96 96) u124 124)⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R (zp false [5,33,63] [] 0 0 (by decide)) u64 64) u70 70),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z883,(zp true [7,55,61] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1754,(zp false [17,18] [46] 0 1 (by decide)),Z1754,Z1754⟩,⟨Z2522,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),Z2522,Z2522⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩⟩,⟨⟨⟨Z162,(zb 39 1 (by decide)),Z162,Z162⟩,⟨Z1108,(R (zp true [21,25,55] [] 0 0 (by decide)) u90 90),Z1108,Z1108⟩,⟨(R Z1995 u70 70),(R (zp false [3,5,54] [] 0 0 (by decide)) u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2748,(zp false [20,30,51] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨Z356,(zp true [11,22] [32] 0 1 (by decide)),Z356,Z356⟩,⟨Z1213,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1213,Z1213⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2856,(zp false [29,33,53] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (zp true [47,61] [16] 1 0 (by decide)) u112 112),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u93 Z1513 93),(zp true [41,55,62] [] 0 0 (by decide)),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨bk109.1.2.2.1.1,(zp false [6,24,54] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,bk45.2.2.2.1.2.1⟩,⟨⟨Z960,(zp true [14,19,55] [] 0 0 (by decide)),Z960,Z960⟩,⟨bk43.1.1.2.1.2.2,(zp false [18,53] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.1,(zp false [17,29,51] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 17 4 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z999,(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),Z999,Z999⟩,⟨Z1864,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),Z1864,Z1864⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z189,(zb 48 2 (by decide)),Z189,Z189⟩,⟨Z1150,(R (zp true [22,25,61] [] 0 0 (by decide)) u90 90),Z1150,Z1150⟩,⟨Z2048,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),Z2048,Z2048⟩,⟨Z2777,(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),Z2777,Z2777⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R (zp true [21,47] [32] 0 1 (by decide)) u112 112),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R Z1304 u90 90),(R (R (zp true [31,38,47] [] 0 0 (by decide)) u96 96) u112 112),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2225 43),(R (R (zp false [5,23,24] [] 0 0 (by decide)) u70 70) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2892 u88 88),(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1580,(R (zp false [5,9] [40] 1 0 (by decide)) u70 70),Z1580,Z1580⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zu 61 1 [60,57,53] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 23 4 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z1038 u88 88),(R (zp true [14,59,61] [] 0 0 (by decide)) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1890,(zp false [29,53] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨Z2661,(R (zp false [18,33,63] [] 0 0 (by decide)) u64 64),Z2661,Z2661⟩⟩,⟨⟨(R u14 Z267 14),(zb 55 4 (by decide)),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1168,(zp true [22,41,61] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z2064,(zp false [3,33,51] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨Z2816,(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),Z2816,Z2816⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u92 Z1389 92),(R (R (zp true [31,59,62] [] 0 0 (by decide)) u96 96) u124 124),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z2989,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u16 Z794 16),(zp true [7,35,55] [] 0 0 (by decide)),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1618,(R (zp false [5,51] [40] 1 0 (by decide)) u70 70),Z1618,Z1618⟩,⟨bk113.1.1.1.2.2.2,(zp false [9,39,57] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zl 61 1 [60,63,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 33 4 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1096,(zp true [19,37,41] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1969,(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),Z1969,Z1969⟩,⟨bk113.2.2.1.2.1,(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z340,(m.conC 6 (by decide)),Z340,Z340⟩,⟨(R Z1198 u88 88),(R (R (zp true [25,38,47] [] 0 0 (by decide)) u90 90) u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2088,(R (zp false [5,9,33] [] 0 0 (by decide)) u70 70),Z2088,Z2088⟩,⟨Z2836,(zp false [24,51,57] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u93 Z1494 93),(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk45.1.2.2.1.2.1,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u64 64) u70 70),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,bk107.2.2.2.2.2.1⟩,⟨⟨Z921,(R (zp true [11,21,25] [] 0 0 (by decide)) u90 90),Z921,Z921⟩,⟨Z1769,(zp false [17,29] [40] 1 0 (by decide)),Z1769,Z1769⟩,⟨bk49.1.2.1.2.1,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z172,(zb 41 2 (by decide)),Z172,Z172⟩,⟨Z1112,(R (zp true [21,31,37] [] 0 0 (by decide)) u96 96),Z1112,Z1112⟩,⟨Z2018,(R (zp false [3,6,63] [] 0 0 (by decide)) u64 64),Z2018,Z2018⟩,⟨Z2756,(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),Z2756,Z2756⟩⟩,⟨⟨(R u16 Z361 16),(zp true [11,62] [32] 0 1 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1217,(zp true [26,35,37] [] 0 0 (by decide)),Z1217,Z1217⟩,⟨Z2177,(R (R (zp false [5,18,23] [] 0 0 (by decide)) u70 70) u88 88),Z2177,Z2177⟩,⟨(R Z2865 u64 64),(zp false [29,39,54] [] 0 0 (by decide)),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(zp true [55,61] [32] 0 1 (by decide)),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1517 93),(R (zp true [55,59,61] [] 0 0 (by decide)) u124 124),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨bk109.2.1.2.1.1,(R (zp false [6,33,63] [] 0 0 (by decide)) u64 64),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,bk109.2.2.2.1.2.1⟩,⟨⟨Z971,(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),Z971,Z971⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.1.2.1,(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 18 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1008,(zp true [14,35,62] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1876,(R (R (zp false [23,63] [40] 1 0 (by decide)) u64 64) u88 88),Z1876,Z1876⟩,⟨Z2633,(R (zp false [18,23,57] [] 0 0 (by decide)) u88 88),Z2633,Z2633⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 51 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1154,(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),Z1154,Z1154⟩,⟨Z2052,(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),Z2052,Z2052⟩,⟨Z2781,(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),Z2781,Z2781⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),bk1.2.2.2.1.2.1,bk1.2.2.2.1.2.1⟩,⟨Z1316,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u96 96) u112 112),Z1316,Z1316⟩,⟨bk107.2.1.1.1.1,(R (R (zp false [5,23,39] [] 0 0 (by decide)) u70 70) u88 88),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z782 16),(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1590,(R (zp false [5,18] [46] 0 1 (by decide)) u70 70),Z1590,Z1590⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zu 61 1 [63,57,45] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 25 5 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z1064 u29 29),(zp true [19,22,38] [] 0 0 (by decide)),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨bk109.1.1.2.2.1,(R (zp false [29,63] [46] 0 0 (by decide)) u64 64),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2670,(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),Z2670,Z2670⟩⟩,⟨⟨Z320,(zb 59 2 (by decide)),Z320,Z320⟩,⟨Z1186,(R (zp true [22,59,61] [] 0 0 (by decide)) u124 124),Z1186,Z1186⟩,⟨Z2068,(zp false [3,53,57] [] 0 0 (by decide)),Z2068,Z2068⟩,⟨Z2820,(R (R (zp false [23,53,63] [] 0 0 (by decide)) u64 64) u88 88),Z2820,Z2820⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R (zp true [31,47] [32] 0 1 (by decide)) u96 96) u112 112),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u92 Z1394 92),(zp true [35,37,61] [] 0 0 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [5,29,57] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R (R Z2996 u90 90) u124 124),(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R (zp false [5,63] [40] 1 0 (by decide)) u64 64) u70 70),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨bk113.1.1.2.1.2.1,(zp false [9,53,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zu 62 0 [58,54,30] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 37 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1100,(zp true [19,41,55] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1981,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),Z1981,Z1981⟩,⟨bk113.2.2.2.1.1,(zp false [20,24,53] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z346,(zb 62 4 (by decide)),Z346,Z346⟩,⟨Z1204,(R (R (R (zp true [25,47,59] [] 0 0 (by decide)) u90 90) u112 112) u124 124),Z1204,Z1204⟩,⟨(R Z2099 u112 112),(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2840,(R (zp false [24,54,63] [] 0 0 (by decide)) u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1498 93),(R (R (zp true [38,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u70 70),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(R (R (zl 59 0 [58,57,63,51,27] (by decide)) u28 28) u64 64)⟩,⟨⟨Z932,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z932,Z932⟩,⟨Z1774,(zp false [17,53] [40] 1 0 (by decide)),Z1774,Z1774⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(R (R (zl 63 1 [62,61,55,47,31] (by decide)) u96 96) u112 112)⟩⟩,⟨⟨⟨Z176,(zb 42 1 (by decide)),Z176,Z176⟩,⟨Z1126,(R (zp true [21,31,55] [] 0 0 (by decide)) u96 96),Z1126,Z1126⟩,⟨Z2025,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),Z2025,Z2025⟩,⟨Z2762,(zp false [20,51,57] [] 0 0 (by decide)),Z2762,Z2762⟩⟩,⟨⟨Z366,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),Z366,Z366⟩,⟨Z1221,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),Z1221,Z1221⟩,⟨Z2197,(R (zp false [5,18,57] [] 0 0 (by decide)) u70 70),Z2197,Z2197⟩,⟨Z2869,(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1532,(zp false [3,17] [40] 1 0 (by decide)),Z1532,Z1532⟩,⟨bk45.2.2.1.1.1,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,bk109.2.2.2.2.2.1⟩,⟨⟨Z982,(R (R (zp true [14,25,47] [] 0 0 (by decide)) u90 90) u112 112),Z982,Z982⟩,⟨bk107.1.2.1.1.1,(zp false [20,30] [40] 1 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk49.2.1.2.1.1,(zp false [17,51,53] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,(zb 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 20 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1019,(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),Z1019,Z1019⟩,⟨Z1882,(zp false [24,51] [46] 0 1 (by decide)),Z1882,Z1882⟩,⟨Z2647,(zp false [18,24,54] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 53 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1158,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u96 96) u124 124),Z1158,Z1158⟩,⟨Z2056,(R (zp false [3,24,63] [] 0 0 (by decide)) u64 64),Z2056,Z2056⟩,⟨Z2785,(R (R (zp false [23,30,63] [] 0 0 (by decide)) u64 64) u88 88),Z2785,Z2785⟩⟩,⟨⟨Z455,(R (R (zp true [25,47] [32] 0 1 (by decide)) u90 90) u112 112),Z455,Z455⟩,⟨(R Z1333 u28 28),(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨bk107.1.2.2.1.1,(R (R (zp false [5,23,57] [] 0 0 (by decide)) u70 70) u88 88),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z2942,(R (zp false [33,57,63] [] 0 0 (by decide)) u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z786 16),(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1610 93),(R (R (zp false [5,23] [46] 0 1 (by decide)) u70 70) u88 88),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R Z2456 u64 64),(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(zu 61 1 [63,45,29] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 31 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1071,(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),Z1071,Z1071⟩,⟨Z1939,(zp false [33,57] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨Z2677,(zp false [18,54,57] [] 0 0 (by decide)),Z2677,Z2677⟩⟩,⟨⟨Z329,(m.conC 0 (by decide)),Z329,Z329⟩,⟨Z1190,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u90 90) u96 96),Z1190,Z1190⟩,⟨Z2075,(R (R (zp false [5,6,23] [] 0 0 (by decide)) u70 70) u88 88),Z2075,Z2075⟩,⟨Z2827,(zp false [24,30,53] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [31,59] [32] 0 1 (by decide)) u96 96) u124 124),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1412,(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),Z1412,Z1412⟩,⟨bk43.2.2.1.1.1,(R (zp false [5,33,39] [] 0 0 (by decide)) u70 70),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,bk43.2.2.2.2.1.2⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [7,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,18,39] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 38 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1104,(zp true [19,55,62] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨(R Z1991 u70 70),(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2731,(zp false [20,29,53] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z352,(R (zp true [7,47] [16] 0 0 (by decide)) u112 112),Z352,Z352⟩,⟨Z1208,(R (zp true [25,55,61] [] 0 0 (by decide)) u90 90),Z1208,Z1208⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2847,(zp false [29,30,53] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨Z606,(zp true [41,55] [32] 0 1 (by decide)),Z606,Z606⟩,⟨(R u93 Z1506 93),(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨bk109.2.1.1.2.1,(R (R (zp false [5,57,63] [] 0 0 (by decide)) u64 64) u70 70),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(R (R (zl 59 0 [57,63,51,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨Z941,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z941,Z941⟩,⟨Z1780,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),Z1780,Z1780⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,24,39] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨Z180,(zb 47 0 (by decide)),Z180,Z180⟩,⟨(R (R Z1142 u70 70) u88 88),(zp true [21,35,37] [] 0 0 (by decide)),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2034,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),Z2034,Z2034⟩,⟨Z2769,(R (zp false [20,54,63] [] 0 0 (by decide)) u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u16 Z370 16),(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1225,(R (zp true [31,35,55] [] 0 0 (by decide)) u96 96),Z1225,Z1225⟩,⟨Z2203,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),Z2203,Z2203⟩,⟨Z2877,(R (zp false [29,54,63] [] 0 0 (by decide)) u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1537,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),Z1537,Z1537⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(m.sepC 61 (by decide))⟩,⟨⟨Z986,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z986,Z986⟩,⟨Z1849,(zp false [20,53] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨bk49.2.1.1.1.1,(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 13 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 17 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z993,(R (zp true [14,31,55] [] 0 0 (by decide)) u96 96),Z993,Z993⟩,⟨Z1859,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),Z1859,Z1859⟩,⟨bk113.2.1.1.2.2.1,(zp false [18,20,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z186,(m.conC 10 (by decide)),Z186,Z186⟩,⟨(R (R Z1147 u70 70) u88 88),(R (zp true [21,47,61] [] 0 0 (by decide)) u112 112),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2044,(zp false [3,20,51] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2774,(R (zp false [23,24,54] [] 0 0 (by decide)) u88 88),Z2774,Z2774⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R (zp true [21,31] [16] 1 0 (by decide)) u96 96),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u93 Z1292 93),(R (R (zp true [31,37,47] [] 0 0 (by decide)) u96 96) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨bk43.2.1.1.1.1,(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R Z2889 u88 88),(zp false [30,51,53] [] 0 0 (by decide)),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [7,21,31] [] 0 0 (by decide)) u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1572,(zp false [3,57] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨bk109.2.1.2.2.1,(zp false [9,20,39] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(R (zl 61 0 [63,57,53,45,29] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 23 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u92 Z1030 92),(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1887,(zp false [29,33] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨Z2653,(R (zp false [18,29,63] [] 0 0 (by decide)) u64 64),Z2653,Z2653⟩⟩,⟨⟨(R u14 Z261 14),(zb 55 2 (by decide)),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1163,(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),Z1163,Z1163⟩,⟨Z2061,(R (zp false [3,29,63] [] 0 0 (by decide)) u64 64),Z2061,Z2061⟩,⟨Z2797,(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u14 Z478 14),(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1385 u28 28),(R (R (zp true [31,55,59] [] 0 0 (by decide)) u96 96) u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [5,24,54] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z2962,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z2962,Z2962⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R (zp true [7,31,62] [] 0 0 (by decide)) u96 96),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1615,(R (zp false [5,30] [46] 0 1 (by decide)) u70 70),Z1615,Z1615⟩,⟨(R u49 Z2505 49),(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 33 0 (by decide)),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u93 Z1083 93),(R (R (zp true [19,31,59] [] 0 0 (by decide)) u96 96) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1962,(R (zp false [51,63] [40] 1 0 (by decide)) u64 64),Z1962,Z1962⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z334,(zb 61 2 (by decide)),Z334,Z334⟩,⟨(R Z1195 u88 88),(R (R (zp true [25,35,47] [] 0 0 (by decide)) u90 90) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2082,(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),Z2082,Z2082⟩,⟨Z2833,(R (zp false [24,39,63] [] 0 0 (by decide)) u64 64),Z2833,Z2833⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [35,37] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R (R (R u92 Z1464 92) u96 96) u124 124),(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),(R (R (R u92 Z1464 92) u96 96) u124 124),(R (R (R u92 Z1464 92) u96 96) u124 124)⟩,⟨bk45.1.2.2.2.1,(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,bk107.2.2.2.1.1⟩,⟨⟨Z894,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Z894,Z894⟩,⟨Z1755,(zp false [17,20] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,20,29] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩⟩,⟨⟨⟨Z164,(zb 39 4 (by decide)),Z164,Z164⟩,⟨Z1109,(R (R (zp true [21,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1109,Z1109⟩,⟨Z1996,(R (R (zp false [3,5,63] [] 0 0 (by decide)) u64 64) u70 70),Z1996,Z1996⟩,⟨Z2749,(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),Z2749,Z2749⟩⟩,⟨⟨Z357,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),Z357,Z357⟩,⟨Z1214,(R (R (zp true [26,31,59] [] 0 0 (by decide)) u96 96) u124 124),Z1214,Z1214⟩,⟨Z2155,(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),Z2155,Z2155⟩,⟨Z2859,(R (zp false [29,33,63] [] 0 0 (by decide)) u64 64),Z2859,Z2859⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u93 Z1514 93),(R (R (zp true [47,55,59] [] 0 0 (by decide)) u112 112) u124 124),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨bk109.1.2.1.2.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,bk45.2.2.2.2.2.2⟩,⟨⟨Z967,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z967,Z967⟩,⟨bk43.1.1.2.2.1.2,(zp false [18,53] [46] 0 1 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.1.2.2.1.2.2,(zp false [17,29,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 17 5 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1001,(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),Z1001,Z1001⟩,⟨Z1867,(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),Z1867,Z1867⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z190,(zb 48 4 (by decide)),Z190,Z190⟩,⟨Z1151,(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),Z1151,Z1151⟩,⟨Z2049,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),Z2049,Z2049⟩,⟨Z2778,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),Z2778,Z2778⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (zp true [22,31] [16] 1 0 (by decide)) u96 96),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1313,(R (zp true [31,38,55] [] 0 0 (by decide)) u96 96),Z1313,Z1313⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u88 88),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2893,(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R (R (zp true [7,25,31] [] 0 0 (by decide)) u90 90) u96 96),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1581,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),Z1581,Z1581⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zu 61 1 [60,57,29] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 24 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1042,(R (zp true [19,21,31] [] 0 0 (by decide)) u96 96),Z1042,Z1042⟩,⟨bk45.1.1.2.2.1,(zp false [29,53] [46] 0 1 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2664,(zp false [18,39,51] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨Z270,(m.conC 2 (by decide)),Z270,Z270⟩,⟨Z1172,(zp true [22,41,62] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨Z2065,(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),Z2065,Z2065⟩,⟨Z2817,(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),Z2817,Z2817⟩⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [31,47] [16] 0 0 (by decide)) u96 96) u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 Z1390 92),(zp true [35,37,38] [] 0 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R Z2993 u124 124),(zp false [51,54,57] [] 0 0 (by decide)),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z795 16),(zp true [7,37,38] [] 0 0 (by decide)),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R Z1623 u96 96),(R (zp false [5,51] [46] 0 1 (by decide)) u70 70),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [9,39,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zl 61 1 [60,57,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 33 5 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1097,(zp true [19,37,55] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1970,(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),Z1970,Z1970⟩,⟨bk113.2.2.1.1.2.2,(R (R (zp false [20,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z341,(zb 62 1 (by decide)),Z341,Z341⟩,⟨(R Z1199 u88 88),(R (R (zp true [25,41,47] [] 0 0 (by decide)) u90 90) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2091,(R (zp false [5,9,39] [] 0 0 (by decide)) u70 70),Z2091,Z2091⟩,⟨Z2837,(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),Z2837,Z2837⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [35,61] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u93 Z1495 93),(zp true [38,41,55] [] 0 0 (by decide)),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z922,(R (zp true [11,21,31] [] 0 0 (by decide)) u96 96),Z922,Z922⟩,⟨Z1770,(zp false [17,29] [46] 0 1 (by decide)),Z1770,Z1770⟩,⟨bk49.1.2.2.2.1,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zu 63 1 [62,61,55] (by decide))⟩⟩,⟨⟨⟨Z173,(zb 41 4 (by decide)),Z173,Z173⟩,⟨Z1113,(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),Z1113,Z1113⟩,⟨Z2020,(zp false [3,9,53] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2757,(zp false [20,39,51] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨Z363,(R (zp true [14,31] [16] 0 0 (by decide)) u96 96),Z363,Z363⟩,⟨Z1218,(zp true [26,37,38] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z2178,(R (zp false [5,18,24] [] 0 0 (by decide)) u70 70),Z2178,Z2178⟩,⟨(R Z2866 u64 64),(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(zp true [61,62] [32] 0 1 (by decide)),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1518 93),(zp false [20] [40,46] 1 0 (by decide)),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2328 109),(R (zp false [6,39,63] [] 0 0 (by decide)) u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,bk109.2.2.2.1.1⟩,⟨⟨Z972,(zp true [14,22,35] [] 0 0 (by decide)),Z972,Z972⟩,⟨bk107.1.1.2.2.1.1,(zp false [20,24] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2575,(zp false [17,39,51] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 18 4 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z1014 u28 28),(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1879,(R (R (zp false [23,63] [46] 0 1 (by decide)) u64 64) u88 88),Z1879,Z1879⟩,⟨Z2640,(R (R (zp false [18,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z2640,Z2640⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 51 4 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1155,(R (zp true [22,31,41] [] 0 0 (by decide)) u96 96),Z1155,Z1155⟩,⟨Z2053,(R (zp false [3,23,54] [] 0 0 (by decide)) u88 88),Z2053,Z2053⟩,⟨Z2782,(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),Z2782,Z2782⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [25,31] [16] 1 0 (by decide)) u90 90) u96 96),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1317,(R (zp true [31,41,55] [] 0 0 (by decide)) u96 96),Z1317,Z1317⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [5,23,51] [] 0 0 (by decide)) u70 70) u88 88),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk113.2.2.2.1.2.1,(zp false [33,53,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1591,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),Z1591,Z1591⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (R (zp false [9,23,63] [] 0 0 (by decide)) u64 64) u88 88),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zu 61 1 [63,57,29] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 26 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1065,(R (zp true [19,22,47] [] 0 0 (by decide)) u112 112),Z1065,Z1065⟩,⟨bk109.1.1.2.1.2,(R (zp false [29,63] [46] 0 1 (by decide)) u64 64),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2673,(zp false [18,53,54] [] 0 0 (by decide)),Z2673,Z2673⟩⟩,⟨⟨Z321,(m.conC 8 (by decide)),Z321,Z321⟩,⟨Z1187,(R (R (zp true [25,26,31] [] 0 0 (by decide)) u90 90) u96 96),Z1187,Z1187⟩,⟨Z2069,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),Z2069,Z2069⟩,⟨Z2821,(R (zp false [23,54,57] [] 0 0 (by decide)) u88 88),Z2821,Z2821⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (zp true [31,55] [16] 1 0 (by decide)) u96 96),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u92 Z1395 92),(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk43.2.1.2.2.2.2,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u70 70),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R Z2997 u90 90),(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,38,55] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp false [5,63] [46] 0 1 (by decide)) u64 64) u70 70),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.2.1.1,(R (zp false [9,53,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 37 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1101,(R (zp true [19,47,55] [] 0 0 (by decide)) u112 112),Z1101,Z1101⟩,⟨Z1983,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),Z1983,Z1983⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [20,24,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z349,(zb 62 5 (by decide)),Z349,Z349⟩,⟨Z1205,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u90 90) u112 112),Z1205,Z1205⟩,⟨(R Z2100 u112 112),(R (R (zp false [5,17,23] [] 0 0 (by decide)) u70 70) u88 88),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2841,(R (zp false [24,57,63] [] 0 0 (by decide)) u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u92 Z594 92),(R (zp true [38,47] [16] 1 0 (by decide)) u112 112),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u93 Z1499 93),(R (zp true [38,47,61] [] 0 0 (by decide)) u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨bk109.1.2.2.2.1,(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R (R (zl 59 0 [58,57,63,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨(R Z933 u90 90),(R (zp true [11,31,55] [] 0 0 (by decide)) u96 96),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1775,(zp false [17,53] [46] 0 1 (by decide)),Z1775,Z1775⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(R (R (R (zl 63 1 [62,59,55,47,31] (by decide)) u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨Z177,(zb 42 2 (by decide)),Z177,Z177⟩,⟨Z1128,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u96 96) u124 124),Z1128,Z1128⟩,⟨Z2026,(zp false [3,17,51] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨Z2763,(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u16 Z367 16),(R (zp true [14,47] [16] 0 0 (by decide)) u112 112),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1222,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z1222,Z1222⟩,⟨Z2200,(R (R (zp false [5,18,63] [] 0 0 (by decide)) u64 64) u70 70),Z2200,Z2200⟩,⟨Z2871,(zp false [29,53,54] [] 0 0 (by decide)),Z2871,Z2871⟩⟩,⟨⟨(R u14 Z688 14),(zp true [7,11,55] [] 0 0 (by decide)),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u14 Z1533 14),(zp false [3,17] [46] 0 1 (by decide)),(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨bk45.2.2.1.1.2.2,(zp false [9,17,33] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(R u109 (R u93 (zu 60 1 [62,44,28] (by decide)) 93) 109)⟩,⟨⟨Z983,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z983,Z983⟩,⟨Z1833,(zp false [20,33] [40] 1 0 (by decide)),Z1833,Z1833⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 20 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u92 Z1023 92),(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1883,(zp false [24,53] [40] 1 0 (by decide)),Z1883,Z1883⟩,⟨Z2648,(R (zp false [18,24,63] [] 0 0 (by decide)) u64 64),Z2648,Z2648⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 53 2 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1159,(R (zp true [22,31,61] [] 0 0 (by decide)) u96 96),Z1159,Z1159⟩,⟨Z2057,(zp false [3,29,33] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨Z2786,(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),Z2786,Z2786⟩⟩,⟨⟨Z459,(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),Z459,Z459⟩,⟨Z1360,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u96 96) u112 112),Z1360,Z1360⟩,⟨bk107.2.1.1.1.2.2,(R (R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u70 70) u88 88),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z2946,(zp false [39,51,54] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z787 16),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1611 93),(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨bk49.1.1.1.1.2.2,(zp false [9,29,39] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zu 61 1 [57,53,45] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 31 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u93 Z1076 93),(R (zp true [19,31,37] [] 0 0 (by decide)) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,(R (zp false [33,63] [46] 0 1 (by decide)) u64 64),Z1943,Z1943⟩,⟨(R Z2678 u124 124),(R (zp false [18,57,63] [] 0 0 (by decide)) u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z330,(m.conC 1 (by decide)),Z330,Z330⟩,⟨Z1191,(R (R (R (zp true [25,31,47] [] 0 0 (by decide)) u90 90) u96 96) u112 112),Z1191,Z1191⟩,⟨Z2076,(R (zp false [5,6,24] [] 0 0 (by decide)) u70 70),Z2076,Z2076⟩,⟨Z2828,(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),Z2828,Z2828⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [31,61] [16] 1 0 (by decide)) u96 96),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u92 Z1447 92),(R (R (zp true [35,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [5,33,51] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,47,61] [] 0 0 (by decide)) u112 112),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1731,(zp false [9,33] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,18,51] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zu 62 1 [63,60,54] (by decide))⟩⟩,⟨⟨⟨Z139,(zb 38 2 (by decide)),Z139,Z139⟩,⟨Z1105,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1105,Z1105⟩,⟨(R Z1992 u70 70),(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2734,(zp false [20,29,54] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z353,(R (zp true [7,47] [16] 1 0 (by decide)) u112 112),Z353,Z353⟩,⟨Z1209,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),Z1209,Z1209⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2850,(R (zp false [29,30,63] [] 0 0 (by decide)) u64 64),Z2850,Z2850⟩⟩,⟨⟨(R u92 Z607 92),(zp true [41,62] [32] 0 1 (by decide)),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u93 Z1507 93),(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨bk109.2.1.1.2.2.2,(zp false [6,20,51] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(m.sepC 60 (by decide))⟩,⟨⟨Z957,(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),Z957,Z957⟩,⟨Z1781,(zp false [18,20] [40] 1 0 (by decide)),Z1781,Z1781⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,24,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨Z181,(zb 47 1 (by decide)),Z181,Z181⟩,⟨(R Z1143 u88 88),(zp true [21,35,41] [] 0 0 (by decide)),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2035,(zp false [3,18,51] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨Z2770,(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u16 Z371 16),(R (zp true [19,31] [16] 1 0 (by decide)) u96 96),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1226,(R (R (zp true [31,35,59] [] 0 0 (by decide)) u96 96) u124 124),Z1226,Z1226⟩,⟨Z2204,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),Z2204,Z2204⟩,⟨Z2878,(R (zp false [29,57,63] [] 0 0 (by decide)) u64 64),Z2878,Z2878⟩⟩,⟨⟨Z750,(zp true [7,19,22] [] 0 0 (by decide)),Z750,Z750⟩,⟨(R u14 Z1538 14),(zp false [3,29] [40] 1 0 (by decide)),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u45 (R u14 Z2336 14) 45),(zp false [9,18,53] [] 0 0 (by decide)),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R (zl 61 0 [60,63,57,53,45] (by decide)) u64 64)⟩,⟨⟨Z988,(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),Z988,Z988⟩,⟨Z1850,(zp false [20,54] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 13 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 17 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z995,(R (R (zp true [14,31,59] [] 0 0 (by decide)) u96 96) u124 124),Z995,Z995⟩,⟨Z1861,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),Z1861,Z1861⟩,⟨bk113.2.1.1.2.1,(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z187,(zb 48 0 (by decide)),Z187,Z187⟩,⟨Z1148,(R (zp true [22,25,41] [] 0 0 (by decide)) u90 90),Z1148,Z1148⟩,⟨Z2046,(zp false [3,20,53] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z2775,(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),Z2775,Z2775⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (zp true [21,31] [32] 0 1 (by decide)) u96 96),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u93 Z1293 93),(R (zp true [31,37,55] [] 0 0 (by decide)) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R Z2890 u88 88),(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [7,21,47] [] 0 0 (by decide)) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1577,(R (zp false [3,63] [40] 1 0 (by decide)) u64 64),Z1577,Z1577⟩,⟨bk109.2.1.2.2.2.1,(zp false [9,20,53] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zu 61 1 [60,63,53] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 23 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1031,(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),Z1031,Z1031⟩,⟨Z1888,(zp false [29,51] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨Z2654,(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),Z2654,Z2654⟩⟩,⟨⟨(R u14 Z262 14),(zb 55 3 (by decide)),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1165,(zp true [22,41,55] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z2062,(zp false [3,30,53] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨Z2807,(R (zp false [23,39,54] [] 0 0 (by decide)) u88 88),Z2807,Z2807⟩⟩,⟨⟨Z489,(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),Z489,Z489⟩,⟨(R u92 Z1387 92),(R (zp true [31,55,62] [] 0 0 (by decide)) u96 96),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2241 107),(R (R (zp false [5,24,63] [] 0 0 (by decide)) u64 64) u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2965,(R (zp false [39,57,63] [] 0 0 (by decide)) u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(zp true [7,35,37] [] 0 0 (by decide)),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1616,(R (zp false [5,33] [40] 1 0 (by decide)) u70 70),Z1616,Z1616⟩,⟨bk113.1.1.1.2.1,(zp false [9,33,53] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zl 61 1 [60,63,57,53,29] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 33 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1091,(zp true [19,35,41] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨Z1964,(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),Z1964,Z1964⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z335,(zb 61 4 (by decide)),Z335,Z335⟩,⟨(R Z1196 u88 88),(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2085,(R (R (zp false [5,9,23] [] 0 0 (by decide)) u70 70) u88 88),Z2085,Z2085⟩,⟨Z2834,(zp false [24,51,53] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [35,38] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R (R (R u92 (R Z1465 u90 90) 92) u96 96) u124 124),(R (R (zp true [37,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R (R (R u92 (R Z1465 u90 90) 92) u96 96) u124 124),(R (R (R u92 (R Z1465 u90 90) 92) u96 96) u124 124)⟩,⟨bk45.2.1.1.1.1,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z905,(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),Z905,Z905⟩,⟨Z1756,(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),Z1756,Z1756⟩,⟨bk49.1.2.2.1.1,(zp false [17,20,51] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z166,(zb 41 0 (by decide)),Z166,Z166⟩,⟨Z1110,(R (zp true [21,26,31] [] 0 0 (by decide)) u96 96),Z1110,Z1110⟩,⟨Z2006,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),Z2006,Z2006⟩,⟨Z2750,(zp false [20,33,51] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨(R u16 Z358 16),(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1215,(R (zp true [26,31,61] [] 0 0 (by decide)) u96 96),Z1215,Z1215⟩,⟨Z2175,(R (R (zp false [5,17,63] [] 0 0 (by decide)) u64 64) u70 70),Z2175,Z2175⟩,⟨(R Z2861 u64 64),(zp false [29,39,51] [] 0 0 (by decide)),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [47,62] [16] 1 0 (by decide)) u112 112),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u93 Z1515 93),(R (R (zp true [47,59,61] [] 0 0 (by decide)) u112 112) u124 124),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨bk109.1.2.1.2.1,(R (zp false [6,29,63] [] 0 0 (by decide)) u64 64),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,bk45.2.2.2.2.2.1⟩,⟨⟨Z968,(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),Z968,Z968⟩,⟨bk43.1.1.2.2.1.1,(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.2.1.1.1.1,(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 18 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1002,(zp true [14,35,55] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1869,(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),Z1869,Z1869⟩,⟨Z2626,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),Z2626,Z2626⟩⟩,⟨⟨Z191,(zb 48 5 (by decide)),Z191,Z191⟩,⟨Z1152,(R (zp true [22,31,35] [] 0 0 (by decide)) u96 96),Z1152,Z1152⟩,⟨Z2050,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),Z2050,Z2050⟩,⟨Z2779,(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),Z2779,Z2779⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(R (zp true [22,31] [32] 0 1 (by decide)) u96 96),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1314,(R (R (zp true [31,38,59] [] 0 0 (by decide)) u96 96) u124 124),Z1314,Z1314⟩,⟨bk107.1.2.2.2.2.2,(R (R (zp false [5,23,30] [] 0 0 (by decide)) u70 70) u88 88),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk49.2.2.2.1.1,(R (zp false [30,57,63] [] 0 0 (by decide)) u64 64),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R (R (zp true [7,25,47] [] 0 0 (by decide)) u90 90) u112 112),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1582,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),Z1582,Z1582⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [9,23,39] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zu 61 1 [60,53,29] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 25 2 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1045,(R (zp true [19,21,47] [] 0 0 (by decide)) u112 112),Z1045,Z1045⟩,⟨bk45.1.2.1.1.2.1,(R (zp false [29,63] [40] 0 0 (by decide)) u64 64),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨Z2666,(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),Z2666,Z2666⟩⟩,⟨⟨Z300,(zb 59 0 (by decide)),Z300,Z300⟩,⟨Z1173,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1173,Z1173⟩,⟨Z2066,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),Z2066,Z2066⟩,⟨Z2818,(R (R (zp false [23,51,63] [] 0 0 (by decide)) u64 64) u88 88),Z2818,Z2818⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R (zp true [31,47] [16] 1 0 (by decide)) u96 96) u112 112),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u92 Z1391 92),(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R (R Z2994 u90 90) u124 124),(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩,⟨⟨(R u16 Z796 16),(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u16 Z1633 16),(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.1.2.1.2.2,(zp false [9,51,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zl 61 1 [63,57,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 35 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1098,(zp true [19,38,55] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1972,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),Z1972,Z1972⟩,⟨bk113.2.2.1.1.2.1,(zp false [20,24,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z343,(zb 62 2 (by decide)),Z343,Z343⟩,⟨Z1202,(R (zp true [25,41,55] [] 0 0 (by decide)) u90 90),Z1202,Z1202⟩,⟨Z2094,(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),Z2094,Z2094⟩,⟨Z2838,(zp false [24,53,57] [] 0 0 (by decide)),Z2838,Z2838⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [35,62] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u93 Z1496 93),(zp true [38,41,62] [] 0 0 (by decide)),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [5,51,54] [] 0 0 (by decide)) u70 70),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨(R Z930 u90 90),(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1771,(zp false [17,51] [40] 1 0 (by decide)),Z1771,Z1771⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(R (R (zl 63 1 [62,61,59,55,31] (by decide)) u96 96) u124 124)⟩⟩,⟨⟨⟨Z174,(zb 41 5 (by decide)),Z174,Z174⟩,⟨Z1114,(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),Z1114,Z1114⟩,⟨Z2021,(R (zp false [3,9,63] [] 0 0 (by decide)) u64 64),Z2021,Z2021⟩,⟨Z2759,(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),Z2759,Z2759⟩⟩,⟨⟨(R u16 Z364 16),(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1219,(R (R (zp true [26,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1219,Z1219⟩,⟨Z2180,(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),Z2180,Z2180⟩,⟨Z2867,(zp false [29,51,53] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(zp true [7,11,14] [] 0 0 (by decide)),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1519,(R (zp false [3,5] [40] 1 0 (by decide)) u70 70),Z1519,Z1519⟩,⟨Z2329,(zp false [6,54,57] [] 0 0 (by decide)),Z2329,Z2329⟩,(R u109 (R u93 (zu 60 1 [61,44,28] (by decide)) 93) 109)⟩,⟨⟨Z979,(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),Z979,Z979⟩,⟨bk107.1.1.2.2.2.2,(zp false [20,29] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.2.1.2.1.2.1,(zp false [17,39,57] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 5 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 18 5 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u92 Z1017 92),(zp true [14,37,62] [] 0 0 (by decide)),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1880,(zp false [24,33] [40] 1 0 (by decide)),Z1880,Z1880⟩,⟨Z2645,(zp false [18,24,51] [] 0 0 (by decide)),Z2645,Z2645⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 51 5 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1156,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1156,Z1156⟩,⟨Z2054,(R (R (zp false [3,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z2054,Z2054⟩,⟨Z2783,(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),Z2783,Z2783⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [25,31] [32] 0 1 (by decide)) u90 90) u96 96),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1327,(R (R (zp true [31,41,59] [] 0 0 (by decide)) u96 96) u124 124),Z1327,Z1327⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [5,23,53] [] 0 0 (by decide)) u70 70) u88 88),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1592,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),Z1592,Z1592⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [9,24,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zu 61 1 [63,53,45] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 26 2 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R Z1067 u29 29),(zp true [19,22,55] [] 0 0 (by decide)),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [30,63] [40] 1 0 (by decide)) u64 64),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2675 u124 124),(zp false [18,53,57] [] 0 0 (by decide)),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z323,(zb 59 3 (by decide)),Z323,Z323⟩,⟨Z1188,(R (R (zp true [25,31,35] [] 0 0 (by decide)) u90 90) u96 96),Z1188,Z1188⟩,⟨Z2072,(R (zp false [3,54,63] [] 0 0 (by decide)) u64 64),Z2072,Z2072⟩,⟨Z2822,(R (R (zp false [23,54,63] [] 0 0 (by decide)) u64 64) u88 88),Z2822,Z2822⟩⟩,⟨⟨Z512,(R (zp true [31,55] [32] 0 1 (by decide)) u96 96),Z512,Z512⟩,⟨Z1403,(zp true [35,38,55] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R (R Z2998 u90 90) u124 124),(R (zp false [54,57,63] [] 0 0 (by decide)) u64 64),(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [6,20] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.1.1.1,(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 37 2 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1102,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1102,Z1102⟩,⟨Z1986,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),Z1986,Z1986⟩,⟨bk113.2.2.1.2.2.1,(zp false [20,29,33] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z350,(R (zp true [7,31] [16] 1 0 (by decide)) u96 96),Z350,Z350⟩,⟨Z1206,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u90 90) u112 112),Z1206,Z1206⟩,⟨(R Z2101 u112 112),(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2844,(zp false [29,30,39] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨(R u92 Z599 92),(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u93 Z1500 93),(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨bk109.2.1.1.1.1,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u64 64) u70 70),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩,⟨⟨(R Z934 u90 90),(zp true [11,37,41] [] 0 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1776,(zp false [17,54] [40] 1 0 (by decide)),Z1776,Z1776⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(R (R (R (zl 63 1 [61,59,55,47,31] (by decide)) u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨Z178,(zb 42 4 (by decide)),Z178,Z178⟩,⟨Z1130,(R (zp true [21,31,61] [] 0 0 (by decide)) u96 96),Z1130,Z1130⟩,⟨Z2028,(zp false [3,17,53] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨Z2764,(zp false [20,53,57] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨(R u16 Z368 16),(R (zp true [14,47] [16] 1 0 (by decide)) u112 112),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1223,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),Z1223,Z1223⟩,⟨Z2201,(R (R (zp false [5,20,23] [] 0 0 (by decide)) u70 70) u88 88),Z2201,Z2201⟩,⟨Z2872,(zp false [29,53,57] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨(R u14 Z696 14),(zp true [7,14,19] [] 0 0 (by decide)),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨(R u14 Z1535 14),(zp false [3,18] [46] 0 1 (by decide)),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u45 (R u14 Z2333 14) 45),(zp false [9,17,39] [] 0 0 (by decide)),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R u109 (R u93 (zu 60 1 [56,44,28] (by decide)) 93) 109)⟩,⟨⟨Z984,(zp true [14,26,41] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1837,(zp false [20,39] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,53,57] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 20 2 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u92 Z1024 92),(zp true [14,41,61] [] 0 0 (by decide)),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1884,(R (zp false [24,63] [40] 1 0 (by decide)) u64 64),Z1884,Z1884⟩,⟨Z2650,(zp false [18,29,30] [] 0 0 (by decide)),Z2650,Z2650⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 53 4 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1160,(R (zp true [22,31,62] [] 0 0 (by decide)) u96 96),Z1160,Z1160⟩,⟨Z2058,(zp false [3,29,39] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨Z2787,(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u14 Z460 14),(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1371,(R (R (R (zp true [31,47,59] [] 0 0 (by decide)) u96 96) u112 112) u124 124),Z1371,Z1371⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [5,24,39] [] 0 0 (by decide)) u70 70),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z2950,(zp false [39,51,57] [] 0 0 (by decide)),Z2950,Z2950⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R (zp true [7,31,55] [] 0 0 (by decide)) u96 96),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u93 Z1612 93),(R (zp false [5,29] [40] 1 0 (by decide)) u70 70),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨bk49.1.1.1.2.1,(zp false [9,29,53] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zu 61 1 [57,53,29] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 31 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u93 Z1077 93),(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1955,(R (zp false [39,63] [46] 0 1 (by decide)) u64 64),Z1955,Z1955⟩,⟨(R Z2679 u124 124),(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z331,(zb 61 0 (by decide)),Z331,Z331⟩,⟨Z1192,(R (R (R (zp true [25,31,59] [] 0 0 (by decide)) u90 90) u96 96) u124 124),Z1192,Z1192⟩,⟨Z2078,(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),Z2078,Z2078⟩,⟨Z2830,(zp false [24,33,53] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [31,61] [32] 0 1 (by decide)) u96 96),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R (R u92 (R Z1460 u90 90) 92) u96 96),(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),(R (R u92 (R Z1460 u90 90) 92) u96 96),(R (R u92 (R Z1460 u90 90) 92) u96 96)⟩,⟨bk107.2.1.2.1.1,(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,bk43.2.2.2.1.1⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1742,(zp false [9,53] [40] 1 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.2.1.1.2.1,(zp false [17,18,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zu 62 1 [63,54,30] (by decide))⟩⟩,⟨⟨⟨Z141,(zb 38 3 (by decide)),Z141,Z141⟩,⟨Z1106,(R (zp true [21,25,41] [] 0 0 (by decide)) u90 90),Z1106,Z1106⟩,⟨(R Z1993 u70 70),(R (zp false [3,5,51] [] 0 0 (by decide)) u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2737,(zp false [20,29,57] [] 0 0 (by decide)),Z2737,Z2737⟩⟩,⟨⟨Z354,(R (zp true [7,47] [32] 0 0 (by decide)) u112 112),Z354,Z354⟩,⟨Z1210,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),Z1210,Z1210⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2852,(zp false [29,33,39] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R u92 Z611 92),(R (R (zp true [47,59] [16] 1 0 (by decide)) u112 112) u124 124),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u93 Z1509 93),(R (zp true [41,55,59] [] 0 0 (by decide)) u124 124),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨bk109.2.1.1.1.2,(R (zp false [6,20,63] [] 0 0 (by decide)) u64 64),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,bk45.2.2.2.2.1.1⟩,⟨⟨Z958,(zp true [14,19,35] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1782,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),Z1782,Z1782⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨Z182,(zb 47 2 (by decide)),Z182,Z182⟩,⟨(R (R Z1144 u70 70) u88 88),(R (zp true [21,41,47] [] 0 0 (by decide)) u112 112),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2038,(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),Z2038,Z2038⟩,⟨Z2771,(R (zp false [23,24,39] [] 0 0 (by decide)) u88 88),Z2771,Z2771⟩⟩,⟨⟨Z372,(R (zp true [19,31] [32] 0 1 (by decide)) u96 96),Z372,Z372⟩,⟨Z1227,(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),Z1227,Z1227⟩,⟨Z2205,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),Z2205,Z2205⟩,⟨Z2880,(zp false [30,33,53] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨Z764,(R (zp true [7,19,31] [] 0 0 (by decide)) u96 96),Z764,Z764⟩,⟨(R u14 Z1539 14),(zp false [3,29] [46] 0 1 (by decide)),(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [9,18,63] [] 0 0 (by decide)) u64 64),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(R (zl 61 0 [60,63,57,53,29] (by decide)) u64 64)⟩,⟨⟨Z989,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z989,Z989⟩,⟨Z1853,(zp false [20,57] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.1.2.2.1,(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 17 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z996,(R (zp true [14,31,61] [] 0 0 (by decide)) u96 96),Z996,Z996⟩,⟨Z1862,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),Z1862,Z1862⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [18,23,24] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z188,(zb 48 1 (by decide)),Z188,Z188⟩,⟨Z1149,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u90 90) u112 112),Z1149,Z1149⟩,⟨Z2047,(zp false [3,20,54] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨Z2776,(R (R (zp false [23,24,63] [] 0 0 (by decide)) u64 64) u88 88),Z2776,Z2776⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (zp true [21,47] [16] 1 0 (by decide)) u112 112),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u93 Z1299 93),(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨bk43.1.2.1.2.2.2,(R (R (zp false [5,20,63] [] 0 0 (by decide)) u64 64) u70 70),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R Z2891 u88 88),(zp false [30,53,57] [] 0 0 (by decide)),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z776,(R (zp true [7,22,31] [] 0 0 (by decide)) u96 96),Z776,Z776⟩,⟨Z1579,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),Z1579,Z1579⟩,⟨bk109.2.1.2.1.2,(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zu 61 1 [60,63,29] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 23 2 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u92 Z1035 92),(R (zp true [14,55,59] [] 0 0 (by decide)) u124 124),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1889,(zp false [29,51] [46] 0 1 (by decide)),Z1889,Z1889⟩,⟨Z2660,(zp false [18,33,51] [] 0 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨Z263,(m.conC 9 (by decide)),Z263,Z263⟩,⟨Z1167,(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),Z1167,Z1167⟩,⟨Z2063,(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),Z2063,Z2063⟩,⟨Z2815,(R (R (zp false [23,39,63] [] 0 0 (by decide)) u64 64) u88 88),Z2815,Z2815⟩⟩,⟨⟨Z500,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),Z500,Z500⟩,⟨(R u92 Z1388 92),(R (R (zp true [31,59,61] [] 0 0 (by decide)) u96 96) u124 124),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2242,(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),Z2242,Z2242⟩,⟨Z2978,(zp false [51,53,57] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(zp true [7,35,38] [] 0 0 (by decide)),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1617,(R (zp false [5,33] [46] 0 1 (by decide)) u70 70),Z1617,Z1617⟩,⟨bk113.1.1.1.2.2.1,(zp false [9,39,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zl 61 1 [60,63,57,45,29] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 33 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1095,(R (zp true [19,35,47] [] 0 0 (by decide)) u112 112),Z1095,Z1095⟩,⟨Z1967,(zp false [53,57] [40] 1 0 (by decide)),Z1967,Z1967⟩,⟨bk49.2.2.1.2.1,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z336,(zb 62 0 (by decide)),Z336,Z336⟩,⟨(R Z1197 u88 88),(R (R (zp true [25,37,47] [] 0 0 (by decide)) u90 90) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2087,(R (zp false [5,9,29] [] 0 0 (by decide)) u70 70),Z2087,Z2087⟩,⟨Z2835,(zp false [24,51,54] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [35,41] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u93 Z1493 93),(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk45.1.2.2.1.1,(R (zp false [5,39,54] [] 0 0 (by decide)) u70 70),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z906,(zp true [11,19,22] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1768,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z1768,Z1768⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z167,(zb 41 1 (by decide)),Z167,Z167⟩,⟨Z1111,(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),Z1111,Z1111⟩,⟨Z2017,(zp false [3,6,29] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2754,(zp false [20,33,53] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨Z359,(zp true [11,55] [32] 0 1 (by decide)),Z359,Z359⟩,⟨Z1216,(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),Z1216,Z1216⟩,⟨Z2176,(R (zp false [5,18,20] [] 0 0 (by decide)) u70 70),Z2176,Z2176⟩,⟨(R Z2864 u64 64),(zp false [29,39,53] [] 0 0 (by decide)),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1516 93),(R (R (zp true [47,59,62] [] 0 0 (by decide)) u112 112) u124 124),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨bk109.1.2.1.1.2,(zp false [6,30,51] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,bk109.2.2.2.1.2.2⟩,⟨⟨Z969,(R (zp true [14,21,47] [] 0 0 (by decide)) u112 112),Z969,Z969⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 18 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1005,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1005,Z1005⟩,⟨Z1875,(R (zp false [23,57] [40] 1 0 (by decide)) u88 88),Z1875,Z1875⟩,⟨Z2628,(R (zp false [18,23,53] [] 0 0 (by decide)) u88 88),Z2628,Z2628⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 51 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1153,(R (zp true [22,31,37] [] 0 0 (by decide)) u96 96),Z1153,Z1153⟩,⟨Z2051,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),Z2051,Z2051⟩,⟨Z2780,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),Z2780,Z2780⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [22,47] [16] 1 0 (by decide)) u112 112),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1315,(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),Z1315,Z1315⟩,⟨bk107.1.2.2.2.1.2,(R (R (zp false [5,23,33] [] 0 0 (by decide)) u70 70) u88 88),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R (zp true [7,25,55] [] 0 0 (by decide)) u90 90),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨Z1589,(R (zp false [5,18] [40] 1 0 (by decide)) u70 70),Z1589,Z1589⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zu 61 1 [63,57,53] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 25 4 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R Z1063 u29 29),(R (zp true [19,22,31] [] 0 0 (by decide)) u96 96),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨bk109.1.1.2.1.1,(R (zp false [29,63] [40] 1 0 (by decide)) u64 64),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2667,(zp false [18,51,57] [] 0 0 (by decide)),Z2667,Z2667⟩⟩,⟨⟨Z310,(zb 59 1 (by decide)),Z310,Z310⟩,⟨Z1185,(R (zp true [22,47,61] [] 0 0 (by decide)) u112 112),Z1185,Z1185⟩,⟨Z2067,(zp false [3,51,57] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨Z2819,(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),Z2819,Z2819⟩⟩,⟨⟨(R Z509 u90 90),(R (R (zp true [31,47] [32] 0 0 (by decide)) u96 96) u112 112),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u92 Z1393 92),(zp true [35,37,55] [] 0 0 (by decide)),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk43.2.1.2.1.1,(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R (R Z2995 u90 90) u124 124),(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩,⟨⟨(R u16 Z797 16),(zp true [7,37,55] [] 0 0 (by decide)),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u16 Z1639 16),(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.1.2.2.1,(R (zp false [9,51,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(m.sepC 62 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 35 3 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1099,(zp true [19,38,62] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1975,(R (zp false [57,63] [40] 1 0 (by decide)) u64 64),Z1975,Z1975⟩,⟨bk113.2.2.1.1.1,(zp false [20,24,51] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z344,(zb 62 3 (by decide)),Z344,Z344⟩,⟨Z1203,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u90 90) u112 112),Z1203,Z1203⟩,⟨(R Z2096 u112 112),(R (R (zp false [5,9,63] [] 0 0 (by decide)) u64 64) u70 70),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2839,(R (zp false [24,53,63] [] 0 0 (by decide)) u64 64),Z2839,Z2839⟩⟩,⟨⟨Z565,(zp true [37,38] [32] 0 1 (by decide)),Z565,Z565⟩,⟨(R u93 Z1497 93),(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [5,51,57] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(R (zl 59 0 [58,57,63,51,43] (by decide)) u64 64)⟩,⟨⟨(R Z931 u90 90),(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1772,(zp false [17,51] [46] 0 1 (by decide)),Z1772,Z1772⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(R (R (R (zl 63 1 [62,61,59,47,31] (by decide)) u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨Z175,(zb 42 0 (by decide)),Z175,Z175⟩,⟨Z1115,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1115,Z1115⟩,⟨Z2022,(zp false [3,17,18] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨Z2760,(zp false [20,51,53] [] 0 0 (by decide)),Z2760,Z2760⟩⟩,⟨⟨Z365,(R (zp true [14,31] [32] 0 0 (by decide)) u96 96),Z365,Z365⟩,⟨Z1220,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z1220,Z1220⟩,⟨Z2195,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),Z2195,Z2195⟩,⟨Z2868,(zp false [29,51,54] [] 0 0 (by decide)),Z2868,Z2868⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨(R u14 Z1531 14),(R (zp false [3,5] [46] 0 1 (by decide)) u70 70),(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [6,57,63] [] 0 0 (by decide)) u64 64),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨Z980,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z980,Z980⟩,⟨bk107.1.1.2.2.2.1,(zp false [20,29] [46] 0 1 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.1.2.1.2.2,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩,(zb 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 19 3 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1018,(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),Z1018,Z1018⟩,⟨Z1881,(zp false [24,51] [40] 1 0 (by decide)),Z1881,Z1881⟩,⟨Z2646,(zp false [18,24,53] [] 0 0 (by decide)),Z2646,Z2646⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 53 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1157,(R (zp true [22,31,55] [] 0 0 (by decide)) u96 96),Z1157,Z1157⟩,⟨Z2055,(zp false [3,24,53] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨Z2784,(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u88 88),Z2784,Z2784⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [25,47] [16] 1 0 (by decide)) u90 90) u112 112),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R Z1330 u28 28),(R (zp true [31,41,61] [] 0 0 (by decide)) u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [5,23,54] [] 0 0 (by decide)) u70 70) u88 88),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [33,54,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z785 16),(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1609 93),(R (R (zp false [5,23] [40] 1 0 (by decide)) u70 70) u88 88),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u16 Z2453 16),(zp false [9,24,53] [] 0 0 (by decide)),(R u16 Z2453 16),(R u16 Z2453 16)⟩,(zu 61 1 [63,53,29] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 5 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u93 Z1070 93),(zp true [19,22,62] [] 0 0 (by decide)),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R Z2676 u124 124),(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z328,(zb 59 4 (by decide)),Z328,Z328⟩,⟨Z1189,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u90 90) u96 96),Z1189,Z1189⟩,⟨Z2074,(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),Z2074,Z2074⟩,⟨Z2823,(R (R (zp false [23,57,63] [] 0 0 (by decide)) u64 64) u88 88),Z2823,Z2823⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(R (R (zp true [31,59] [16] 1 0 (by decide)) u96 96) u124 124),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1404,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),Z1404,Z1404⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp false [5,30,63] [] 0 0 (by decide)) u64 64) u70 70),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [9,20] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 37 4 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1103,(R (zp true [19,55,59] [] 0 0 (by decide)) u124 124),Z1103,Z1103⟩,⟨Z1990,(R (R (zp false [3,5,23] [] 0 0 (by decide)) u70 70) u88 88),Z1990,Z1990⟩,⟨bk113.2.1.2.2.2.1,(zp false [20,29,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z351,(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),Z351,Z351⟩,⟨Z1207,(R (R (zp true [25,55,59] [] 0 0 (by decide)) u90 90) u124 124),Z1207,Z1207⟩,⟨Z2102,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),Z2102,Z2102⟩,⟨Z2846,(zp false [29,30,51] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R u92 Z605 92),(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u93 Z1501 93),(R (R (zp true [41,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨bk109.1.2.2.1.2,(R (R (zp false [5,54,63] [] 0 0 (by decide)) u64 64) u70 70),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(R (R (zl 59 0 [58,63,51,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨Z936,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z936,Z936⟩,⟨Z1778,(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),Z1778,Z1778⟩,⟨bk113.1.2.2.1.1,(R (R (zp false [17,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨Z179,(m.conC 4 (by decide)),Z179,Z179⟩,⟨Z1139,(R (zp true [21,31,62] [] 0 0 (by decide)) u96 96),Z1139,Z1139⟩,⟨Z2032,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),Z2032,Z2032⟩,⟨Z2768,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),Z2768,Z2768⟩⟩,⟨⟨Z369,(R (zp true [14,47] [32] 0 0 (by decide)) u112 112),Z369,Z369⟩,⟨Z1224,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u96 96) u112 112),Z1224,Z1224⟩,⟨Z2202,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),Z2202,Z2202⟩,⟨Z2874,(R (zp false [29,53,63] [] 0 0 (by decide)) u64 64),Z2874,Z2874⟩⟩,⟨⟨Z724,(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),Z724,Z724⟩,⟨(R u14 Z1536 14),(zp false [3,20] [40] 1 0 (by decide)),(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨bk45.2.1.2.2.1,(zp false [9,17,53] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(R u109 (R u93 (zu 60 1 [52,44,28] (by decide)) 93) 109)⟩,⟨⟨Z985,(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),Z985,Z985⟩,⟨Z1847,(zp false [20,51] [40] 1 0 (by decide)),Z1847,Z1847⟩,⟨bk49.2.1.1.2.2.1,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,(zb 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(zb 20 4 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1025,(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),Z1025,Z1025⟩,⟨Z1885,(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),Z1885,Z1885⟩,⟨Z2651,(zp false [18,29,51] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨(R Z244 u70 70),(zb 53 5 (by decide)),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1161,(zp true [22,35,62] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z2059,(zp false [3,29,51] [] 0 0 (by decide)),Z2059,Z2059⟩,⟨Z2795,(R (R (zp false [23,33,63] [] 0 0 (by decide)) u64 64) u88 88),Z2795,Z2795⟩⟩,⟨⟨(R u14 Z471 14),(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R Z1383 u28 28),(R (R (zp true [31,47,61] [] 0 0 (by decide)) u96 96) u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [5,24,51] [] 0 0 (by decide)) u70 70),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z2958,(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),Z2958,Z2958⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R (R (zp true [7,31,59] [] 0 0 (by decide)) u96 96) u124 124),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u93 Z1613 93),(R (zp false [5,29] [46] 0 1 (by decide)) u70 70),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [9,29,63] [] 0 0 (by decide)) u64 64),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zu 61 1 [57,45,29] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 31 5 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1078,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1078,Z1078⟩,⟨Z1956,(zp false [51,57] [40] 1 0 (by decide)),Z1956,Z1956⟩,⟨(R Z2680 u124 124),(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z332,(zb 61 1 (by decide)),Z332,Z332⟩,⟨Z1193,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u90 90) u96 96),Z1193,Z1193⟩,⟨Z2079,(R (R (zp false [5,6,63] [] 0 0 (by decide)) u64 64) u70 70),Z2079,Z2079⟩,⟨Z2831,(zp false [24,39,51] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R (R (R u92 (R Z1461 u90 90) 92) u96 96) u124 124),(zp true [37,38,55] [] 0 0 (by decide)),(R (R (R u92 (R Z1461 u90 90) 92) u96 96) u124 124),(R (R (R u92 (R Z1461 u90 90) 92) u96 96) u124 124)⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [5,33,57] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,bk43.2.2.2.2.2.2⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,55,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1743,(R (zp false [9,63] [46] 0 1 (by decide)) u64 64),Z1743,Z1743⟩,⟨(R u113 Z2521 113),(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zu 62 1 [58,54,30] (by decide))⟩⟩,⟨⟨⟨Z160,(zb 38 4 (by decide)),Z160,Z160⟩,⟨Z1107,(R (R (zp true [21,25,47] [] 0 0 (by decide)) u90 90) u112 112),Z1107,Z1107⟩,⟨(R Z1994 u70 70),(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2746,(R (zp false [20,29,63] [] 0 0 (by decide)) u64 64),Z2746,Z2746⟩⟩,⟨⟨(R u16 Z355 16),(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1212,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z1212,Z1212⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2853,(zp false [29,33,51] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [47,59] [32] 0 1 (by decide)) u112 112) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1510 93),(zp true [41,55,61] [] 0 0 (by decide)),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨bk109.1.2.1.2.2.2,(R (R (zp false [6,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,bk45.2.2.2.1.2.2⟩,⟨⟨Z959,(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),Z959,Z959⟩,⟨Z1784,(zp false [18,51] [46] 0 1 (by decide)),Z1784,Z1784⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,29,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨Z184,(zb 47 3 (by decide)),Z184,Z184⟩,⟨(R (R Z1145 u70 70) u88 88),(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2041,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),Z2041,Z2041⟩,⟨Z2772,(R (zp false [23,24,51] [] 0 0 (by decide)) u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u16 Z373 16),(zp true [19,55] [32] 0 1 (by decide)),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1254,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),Z1254,Z1254⟩,⟨Z2206,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),Z2206,Z2206⟩,⟨Z2883,(R (zp false [30,33,63] [] 0 0 (by decide)) u64 64),Z2883,Z2883⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1554 93),(zp false [3,51] [40] 1 0 (by decide)),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R (zl 61 0 [60,63,57,45,29] (by decide)) u64 64)⟩,⟨⟨Z990,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z990,Z990⟩,⟨Z1856,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),Z1856,Z1856⟩,⟨bk113.2.1.2.1.2.1,(zp false [18,20,24] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 14 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
