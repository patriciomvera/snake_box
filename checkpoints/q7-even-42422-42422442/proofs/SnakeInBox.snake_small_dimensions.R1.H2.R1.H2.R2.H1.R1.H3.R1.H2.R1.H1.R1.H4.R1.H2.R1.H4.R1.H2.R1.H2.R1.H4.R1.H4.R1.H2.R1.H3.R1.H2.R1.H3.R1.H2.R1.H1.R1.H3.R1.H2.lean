import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s28147 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 8707664936990316838954) (lf 57349)) (node (lf 12416508069) (lf 1116971880478670864) (lf 12416508069) (lf 12416508069)) (node (lf 4362575921) (lf 1144024264971190318) (lf 4362575921) (lf 4362575921)) (node (lf 16846250155) (lf 8707628889501600137224) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268778629) (lf 89619862355984) (lf 1062977062656868412) (lf 10268778629)) (node (lf 130303739125925) (lf 837753097870065688) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980293) (lf 9371846809433940754486) (lf 13758980293) (lf 13758980293)) (node (lf 16443662515) (lf 9002776796880513089548) (lf 16443662515) (lf 16443662515))) (node (node (lf 97316511015053) (lf 139648916504628) (lf 97316511015053) (lf 97316511015053)) (node (lf 64325255864371) (lf 9150422816960100646942) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777815) (lf 918844283468480584) (lf 1777815) (lf 1777815)) (node (lf 8389566573) (lf 1071934784022216718) (lf 8389566573) (lf 8389566573))) (node (node (lf 3959644171) (lf 684626311284719632) (lf 3959644171) (lf 3959644171)) (node (lf 34638576115755) (lf 837764097012875308) (lf 34638576115755) (lf 34638576115755)) (node (lf 1990819) (lf 116008006680590) (lf 1990819) (lf 1990819)) (node (lf 3178789) (lf 1062950677867495480) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335435) (lf 3309929) (lf 8707691961886615994416) (lf 1335435)) (node (lf 15637881009) (lf 9150539902853831098384) (lf 15637881009) (lf 15637881009)) (node (lf 117111747322053) (lf 1144014369366392884) (lf 117111747322053) (lf 117111747322053)) (node (lf 1080994218402152620) (lf 1062924286098374664) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7453250302387237781643) (lf 1080971123154092056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 9371846792941266337816) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893197967) (lf 1144016568389730362) (lf 13893197967) (lf 13893197967)) (node (lf 1117027414004498644) (lf 1044912086343712780) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12013756563) (lf 1144016570873266234) (lf 12013756563) (lf 12013756563)) (node (lf 64324987297813) (lf 918821193724297246) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711885013) (lf 9150512914241415659596) (lf 16711885013) (lf 16711885013)) (node (lf 140204511772862) (lf 87970862825492) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 10335977612) (lf 711647910256951312) (lf 10335977612) (lf 10335977612)) (node (lf 33539064504365) (lf 8855355984270085161004) (lf 33539064504365) (lf 33539064504365)) (node (lf 16443613413) (lf 116009885728810) (lf 16443613413) (lf 16443613413)) (node (lf 3178801) (lf 792723698397610020) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 7010591508201761865778) (lf 10000343173)) (node (lf 129205167038635) (lf 711652312329994264) (lf 129205167038635) (lf 129205167038635)) (node (lf 1646665) (lf 109959484866612) (lf 1646665) (lf 1646665)) (node (lf 140203773452495) (lf 720657313635139596) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11610988677) (lf 1116999920575774750) (lf 11610988677) (lf 11610988677)) (node (lf 62126769446959) (lf 774706000413687838) (lf 62126769446959) (lf 62126769446959)) (node (lf 1679505) (lf 9372062984415078187066) (lf 1679505) (lf 1679505)) (node (lf 9372063017957968363702) (lf 1098966279539032078) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 3691241495) (lf 10939760704) (lf 3691241495) (lf 3691241495)) (node (lf 105015642841255) (lf 837764092583591980) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056403) (lf 9150666037728258162766) (lf 2056403) (lf 2056403)) (node (lf 3252619) (lf 7010564470111323176980) (lf 3252619) (lf 3252619))) (node (node (lf 1319071) (lf 79168327237648) (lf 1319071) (lf 1319071)) (node (lf 35738356211743) (lf 9372062976718496792620) (lf 35738356211743) (lf 35738356211743)) (node (lf 16040911047) (lf 134154579509308) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 1044925280483246116) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 819734301515366416) (lf 1062950674377441336) (lf 13355786375)) (node (lf 59927477723179) (lf 83567179055128) (lf 59927477723179) (lf 59927477723179)) (node (lf 1663051) (lf 837769590544482358) (lf 1663051) (lf 1663051)) (node (lf 7584161841) (lf 7010501415318493364236) (lf 7584161841) (lf 7584161841))) (node (node (lf 927820697673220230) (lf 107214866432046) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 63225878454323) (lf 1144001175226794014) (lf 63225878454323) (lf 63225878454323)) (node (lf 134704470204565) (lf 1080977167783411776) (lf 134704470204565) (lf 134704470204565)) (node (lf 1121531563521802424) (lf 7010555459613533536270) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 84628054252196339615170568) (lf 113260637421646) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279136281) (lf 94566321913900) (lf 66524279136281) (lf 66524279136281)) (node (lf 876647) (lf 950352988990685192) (lf 876647) (lf 876647)) (node (lf 3440913) (lf 1062940782262845478) (lf 3440913) (lf 3440913))) (node (node (lf 10773348927598900822020) (lf 79173159125008) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 140200551866551) (lf 1116992771199516718) (lf 140200551866551) (lf 140200551866551)) (node (lf 16712016101) (lf 666607515668217864) (lf 16712016101) (lf 16712016101)) (node (lf 3391821) (lf 828753594928267302) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 155659) (lf 3359067) (lf 882798990016872490) (lf 155659)) (node (lf 11879637129) (lf 9150485859658302554128) (lf 11879637129) (lf 11879637129)) (node (lf 614467) (lf 1144027563506122798) (lf 614467) (lf 614467)) (node (lf 68726792478797) (lf 8560081958509419560968) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1006739467) (lf 1143993478645571600) (lf 1099008059235991612) (lf 1006739467)) (node (lf 130304007577741) (lf 9371783742546483036184) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906480325) (lf 9150666024534118629430) (lf 15906480325) (lf 15906480325)) (node (lf 9224480056519836713138) (lf 7231916387398939181068) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 97317584773263) (lf 1080963977066709046) (lf 97317584773263) (lf 97317584773263)) (node (lf 29140480991253) (lf 918821190502973470) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023623) (lf 927851482723237960) (lf 2023623) (lf 2023623)) (node (lf 8389369917) (lf 8707718964792682594318) (lf 8389369917) (lf 8389369917))) (node (node (lf 1532059) (lf 684626312492679184) (lf 1532059) (lf 1532059)) (node (lf 105015911211163) (lf 927836086473326636) (lf 105015911211163) (lf 105015911211163)) (node (lf 7852597349) (lf 116008409333780) (lf 7852597349) (lf 7852597349)) (node (lf 3309861) (lf 129753110380604) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3244397) (lf 1062946276330930224) (lf 7158066364012550996100)) (node (lf 1044936280432230564) (lf 1080943083728535568) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 7822338331541218279556) (lf 1116994970222805044) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1080994217999302828) (lf 8781505937789120135176) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 9887797105876965343236) (lf 1144003925751349272) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34637770743847) (lf 9371864807339775852568) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405532717199) (lf 9371846811632964010042) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121147447) (lf 8707718963693170966540) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801155093) (lf 109955995164736) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638441930803) (lf 9371873817837565493278) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777817) (lf 9150539935839179931724) (lf 1777817) (lf 1777817)) (node (lf 8523849849) (lf 6789140490831622602772) (lf 8523849849) (lf 8523849849))) (node (node (lf 10551960982613777399830) (lf 9371657637358869921808) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 68723839311925) (lf 8855364991469339918380) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443547813) (lf 1062965521945559082) (lf 16443547813) (lf 16443547813)) (node (lf 3227955) (lf 801730897652367396) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11074117765) (lf 3473791) (lf 855781789896507442) (lf 11074117765)) (node (lf 1053936882281627786) (lf 6715389545532692463640) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12101532535098123534344) (lf 112158508154932) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1144046262788374734) (lf 747685508469276684) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1171471) (lf 1144021518340046878) (lf 1171471) (lf 1171471)) (node (lf 62125695672337) (lf 7822194193255813709854) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080977173958426768) (lf 954873077803057216) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 8121131065) (lf 7231862345302922264590) (lf 8121131065) (lf 8121131065))) (node (node (lf 12282159251) (lf 918844288233209928) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322663) (lf 954857684640055340) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056347) (lf 1144027563506499662) (lf 2056347) (lf 2056347)) (node (lf 3514795) (lf 855765297222090772) (lf 3514795) (lf 3514795))) (node (node (lf 303139) (lf 954842291477266448) (lf 303139) (lf 303139)) (node (lf 69823350956063) (lf 4295393326) (lf 69823350956063) (lf 69823350956063)) (node (lf 66528037642313) (lf 1099008065611399276) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506497) (lf 8560145024297365651492) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208417415) (lf 89619861864464) (lf 8707718987882426777656) (lf 11208417415)) (node (lf 59926672416805) (lf 83571205586968) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980235) (lf 9371783759039157452854) (lf 13758980235) (lf 13758980235)) (node (lf 132507192074417) (lf 6272640659568023879692) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1187857) (lf 13087244334) (lf 1187857) (lf 1187857)) (node (lf 92487031319406406334308386) (lf 927828389891833886) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1098995421161226388) (lf 1080980466318344256) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056315) (lf 9002803819577788989454) (lf 2056315) (lf 2056315))) (node (node (lf 101715094462613) (lf 1080980471888609364) (lf 101715094462613) (lf 101715094462613)) (node (lf 66524816023577) (lf 7527091331768779194412) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925349) (lf 950337596096102412) (lf 1925349) (lf 1925349)) (node (lf 3375385) (lf 882798996190953514) (lf 3375385) (lf 3375385))) (node (node (lf 1026915284114751620) (lf 8855256889685120040976) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 139650796044470) (lf 1116994970222805038) (lf 139650796044470) (lf 139650796044470)) (node (lf 9150666052579048063176) (lf 1062937482117349384) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359055) (lf 1044926379994873894) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1098971775351881770) (lf 1204357)) (node (lf 15637733513) (lf 9150503874056812068880) (lf 15637733513) (lf 15637733513)) (node (lf 1613893) (lf 1144046255204073518) (lf 1613893) (lf 1613893)) (node (lf 68726792233005) (lf 7010564463514253410312) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10403029131) (lf 89620398637080) (lf 9003083092232709718120) (lf 10403029131)) (node (lf 8707655931444491223180) (lf 954846689523925016) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062962225558880396) (lf 1144014369366966326) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 66528305913909) (lf 9002803818478277361676) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10805715085) (lf 102265520652346) (lf 10805715085) (lf 10805715085)) (node (lf 33538930286613) (lf 1116979577060065310) (lf 33538930286613) (lf 33538930286613)) (node (lf 5973385289) (lf 9371900862525073948744) (lf 5973385289) (lf 5973385289)) (node (lf 8523800687) (lf 8707908115977032499214) (lf 8523800687) (lf 8523800687))) (node (node (lf 12550627467) (lf 8855121781696298680336) (lf 12550627467) (lf 12550627467)) (node (lf 855786745484361882) (lf 94566322012204) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315693605) (lf 950356289404665892) (lf 7315693605) (lf 7315693605)) (node (lf 3227943) (lf 1062957274937262148) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483101701) (lf 3342703) (lf 8781505959779352690736) (lf 2483101701)) (node (lf 1044936280432214152) (lf 1143993478646038544) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1630279) (lf 113254932676660) (lf 1630279) (lf 1630279)) (node (lf 62129856700463) (lf 9003056017858387312648) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9887797121270329483268) (lf 89620801388574) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 61026049810447) (lf 9150539907251877609496) (lf 61026049810447) (lf 61026049810447)) (node (lf 16174932173) (lf 9150512904345811009594) (lf 16174932173) (lf 16174932173)) (node (lf 17114800375) (lf 9003056020057410568204) (lf 17114800375) (lf 17114800375))) (node (node (lf 14295408787) (lf 113260637044800) (lf 14295408787) (lf 14295408787)) (node (lf 93696104730989123407855638) (lf 9150666011339979096094) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761931) (lf 1080976069077368908) (lf 761931) (lf 761931)) (node (lf 8523817025) (lf 747678906030800916) (lf 8523817025) (lf 8523817025))) (node (node (lf 88521357615247) (lf 6862963493724590800912) (lf 88521357615247) (lf 88521357615247)) (node (lf 95509714830349899919687724) (lf 8855392013067104190508) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7449944167) (lf 950367285326413872) (lf 7449944167) (lf 7449944167)) (node (lf 3359031) (lf 9002812838871671652388) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221798021) (lf 711647910458277904) (lf 7231979458684443410482) (lf 13221798021)) (node (lf 26941055131685) (lf 7527046284777389129752) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490512009) (lf 1144027563506122804) (lf 13490512009) (lf 13490512009)) (node (lf 62129856946281) (lf 87970325954572) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 43432789811215) (lf 878301994438541356) (lf 43432789811215) (lf 43432789811215)) (node (lf 11216124826914795126800) (lf 9371720695450234617886) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1990867) (lf 1144024264971190336) (lf 1990867) (lf 1990867)) (node (lf 136905775554793) (lf 747675607495917582) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6715326495144419672198) (lf 109964250021960) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 1144008871808188460) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369933) (lf 1117009264142909524) (lf 8389369933) (lf 8389369933)) (node (lf 3293449) (lf 1098959680723976212) (lf 3293449) (lf 3293449))) (node (node (lf 1351843) (lf 1143993478645399568) (lf 1351843) (lf 1351843)) (node (lf 34638576082975) (lf 116553870114862) (lf 34638576082975) (lf 34638576082975)) (node (lf 13282196226605860044872) (lf 630578718649188360) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3227973) (lf 8781695104366632828964) (lf 3227973) (lf 3227973)))) (node (node (node (lf 40133315338247) (lf 927820693310562320) (lf 9003074058645175894072) (lf 40133315338247)) (node (lf 33538124849165) (lf 1116976278525083672) (lf 33538124849165) (lf 33538124849165)) (node (lf 8634004080183119200394) (lf 954863182198341686) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175177905) (lf 6567806579146423091212) (lf 16175177905) (lf 16175177905))) (node (node (lf 26939175837705) (lf 102265520603188) (lf 26939175837705) (lf 26939175837705)) (node (lf 837769598262853778) (lf 1144001175226843166) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 680007) (lf 1117024657037197376) (lf 680007) (lf 680007)) (node (lf 17114816755) (lf 8781451897892126474254) (lf 17114816755) (lf 17114816755))) (node (node (lf 101715631349897) (lf 131954482577520) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622839) (lf 819749698503360556) (lf 16711622839) (lf 16711622839)) (node (lf 1925351) (lf 950357387305697292) (lf 1925351) (lf 1925351)) (node (lf 3490073) (lf 96767761154096) (lf 3490073) (lf 3490073))) (node (node (lf 10847144907794593103878) (lf 7822257235954015617040) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 35738356260921) (lf 113254932676654) (lf 35738356260921) (lf 35738356260921)) (node (lf 7449960491) (lf 6567779555349635563528) (lf 7449960491) (lf 7449960491)) (node (lf 3490127) (lf 6567833617236861780010) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 9003074050948594499626) (lf 1204359)) (node (lf 12416491657) (lf 9150512881256066826256) (lf 12416491657) (lf 12416491657)) (node (lf 55531042086981) (lf 100059853537332) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307900154029) (lf 828737102253850632) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11476787339) (lf 107212584779800) (lf 11476787339) (lf 11476787339)) (node (lf 26941189349415) (lf 1143997876692058136) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920488879339945998) (lf 954865381221597242) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 136905641205973) (lf 8707691942095406694412) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3422724115) (lf 1080971125435793466) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864341) (lf 900806795214782494) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973286937) (lf 1117002667073142856) (lf 5973286937) (lf 5973286937)) (node (lf 140204578889919) (lf 9003083042754686468110) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 10805747853) (lf 711647909048991760) (lf 10805747853) (lf 10805747853)) (node (lf 1126002723126591642) (lf 8855337969871575646252) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15906709733) (lf 116009617293350) (lf 15906709733) (lf 15906709733)) (node (lf 3195179) (lf 6494019616045590200356) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483200005) (lf 3408249) (lf 8781695110963702595632) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 711652308303462424) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15503843527) (lf 8322023476) (lf 15503843527) (lf 15503843527)) (node (lf 140203907735787) (lf 6493893502061884063756) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13758472331) (lf 954852741804097566) (lf 13758472331) (lf 13758472331)) (node (lf 91277957943850287122169870) (lf 9372026936926361485336) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679561) (lf 9150666026733141884986) (lf 1679561) (lf 1679561)) (node (lf 16577880247) (lf 7010429358823966933006) (lf 16577880247) (lf 16577880247))) (node (node (lf 954846693886673028) (lf 131952334995520) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135802102669491) (lf 9372062969021915398174) (lf 135802102669491) (lf 135802102669491)) (node (lf 614427) (lf 1144026463994871884) (lf 614427) (lf 614427)) (node (lf 8389533761) (lf 792714902304587796) (lf 8389533761) (lf 8389533761))) (node (node (lf 855771900802187414) (lf 8855211853688846254096) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 35738356244527) (lf 9150666019036560490540) (lf 35738356244527) (lf 35738356244527)) (node (lf 16577798375) (lf 104459175182396) (lf 16577798375) (lf 16577798375)) (node (lf 3277113) (lf 8781478931584518651940) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617368583) (lf 107212047761424) (lf 8781713126461723738162) (lf 2617368583)) (node (lf 33538124898341) (lf 774702707113295896) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595131529) (lf 1144046255204073524) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584210993) (lf 6272631652368769122316) (lf 7584210993) (lf 7584210993))) (node (node (lf 113810124955787) (lf 1080971124496269356) (lf 113810124955787) (lf 113810124955787)) (node (lf 131953275011216) (lf 86865713938462) (lf 131953275011216) (lf 131953275011216)) (node (lf 102762974726248130400632900) (lf 1117004865827602496) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641107641) (lf 765690006005432334) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 31337759285257) (lf 1117004870861127756) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772813337) (lf 900814488306352172) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777825) (lf 9372063014101892137072) (lf 1777825) (lf 1777825)) (node (lf 3293453) (lf 1062939682751217700) (lf 3293453) (lf 3293453))) (node (node (lf 1351717) (lf 918813493921480720) (lf 1351717) (lf 1351717)) (node (lf 69823216672815) (lf 139646432870446) (lf 69823216672815) (lf 69823216672815)) (node (lf 16712016103) (lf 639585917903945736) (lf 16712016103) (lf 16712016103)) (node (lf 3408201) (lf 6567806593440074252326) (lf 3408201) (lf 3408201)))) (node (node (node (lf 9740205138888510980100) (lf 1080971122617221136) (lf 1098982770468175932) (lf 9740205138888510980100)) (node (lf 97318390292645) (lf 8855256894083166552088) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249052438445024641036) (lf 1144014369366474806) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7986913395) (lf 7231889365801174908940) (lf 7986913395) (lf 7986913395))) (node (node (lf 1225005488064806920) (lf 131952334995508) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 8929061901273685835922) (lf 819742001921966110) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038938879508502) (lf 1144050653250650176) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846250171) (lf 855761998687207438) (lf 16846250171) (lf 16846250171))) (node (node (lf 7969822190145161576584) (lf 1144050657881211000) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1531963) (lf 7527109346167288709164) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 950349690858405902) (lf 1990891) (lf 1990891)) (node (lf 3440927) (lf 1062947379332612146) (lf 3440927) (lf 3440927))) (node (node (lf 15503515783) (lf 918813493921579024) (lf 15503515783) (lf 15503515783)) (node (lf 4362592313) (lf 8322023470) (lf 4362592313) (lf 4362592313)) (node (lf 15906726059) (lf 9002749773083725561864) (lf 15906726059) (lf 15906726059)) (node (lf 3424597) (lf 8560081977201117233194) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 90117) (lf 3424599) (lf 828755793951522858) (lf 90117)) (node (lf 11208532105) (lf 79173159223312) (lf 11208532105) (lf 11208532105)) (node (lf 4362543153) (lf 1117004865827602478) (lf 4362543153) (lf 4362543153)) (node (lf 15772246187) (lf 6567833598545164107784) (lf 15772246187) (lf 15772246187))) (node (node (lf 13490135177) (lf 79173159247888) (lf 1071984262045827132) (lf 13490135177)) (node (lf 130303739125901) (lf 8855274908481676066840) (lf 130303739125901) (lf 130303739125901)) (node (lf 15906480331) (lf 8855355989767643299894) (lf 15906480331) (lf 15906480331)) (node (lf 16846348531) (lf 6567833600744187363340) (lf 16846348531) (lf 16846348531))) (node (node (lf 9731956877) (lf 878304194132918326) (lf 9731956877) (lf 9731956877)) (node (lf 33538661834789) (lf 837756400431480862) (lf 33538661834789) (lf 33538661834789)) (node (lf 1728711) (lf 9371864833728054919240) (lf 1728711) (lf 1728711)) (node (lf 8389566525) (lf 1098956382189092878) (lf 8389566525) (lf 8389566525))) (node (node (lf 1302683) (lf 684626311687372816) (lf 1302683) (lf 1302683)) (node (lf 94905178124558541550665754) (lf 9371783753541599313964) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8929278100447367282850) (lf 1062965520066510862) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195173) (lf 1098979474886524984) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597579) (lf 3342697) (lf 855780690384879664) (lf 1597579)) (node (lf 15637815433) (lf 954842294161932304) (lf 15637815433) (lf 15637815433)) (node (lf 117111478853765) (lf 102258876825652) (lf 117111478853765) (lf 117111478853765)) (node (lf 8855504637150434525356) (lf 1071931485487333384) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1155085) (lf 1116999920173121560) (lf 1155085) (lf 1155085)) (node (lf 61026184060967) (lf 7822338305145354944536) (lf 61026184060967) (lf 61026184060967)) (node (lf 16040714439) (lf 8855337977568157040698) (lf 16040714439) (lf 16040714439)) (node (lf 134706416615636) (lf 1062926485121630220) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 7748434236364146507923) (lf 1144021520219095098) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 9371864810638310735902) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564368537) (lf 927853681746493516) (lf 14564368537) (lf 14564368537)) (node (lf 140204511707326) (lf 1062937482922655764) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 10738630796) (lf 7822131135164449013776) (lf 10738630796) (lf 10738630796)) (node (lf 68723570860085) (lf 9150503889449974857772) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906676933) (lf 950363986388828202) (lf 15906676933) (lf 15906676933)) (node (lf 3211569) (lf 8707655926492527198244) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074084997) (lf 3441021) (lf 8707691962986127622194) (lf 11074084997)) (node (lf 129204227498123) (lf 9371657641756916432920) (lf 129204227498123) (lf 129204227498123)) (node (lf 57729259970569) (lf 1144024264971190324) (lf 57729259970569) (lf 57729259970569)) (node (lf 9372026984762366017742) (lf 6272559594774731063308) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13758472325) (lf 89620801880094) (lf 13758472325) (lf 13758472325)) (node (lf 62125695688721) (lf 774706000816341022) (lf 62125695688721) (lf 62125695688721)) (node (lf 1974473) (lf 1144016568390221882) (lf 1974473) (lf 1974473)) (node (lf 2039929) (lf 6272631653468280750094) (lf 2039929) (lf 2039929))) (node (node (lf 10268893319) (lf 13087244352) (lf 10268893319) (lf 10268893319)) (node (lf 105015642841239) (lf 900814488306303020) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728667) (lf 1080977168588996686) (lf 1728667) (lf 1728667)) (node (lf 3293443) (lf 9002812830075578630164) (lf 3293443) (lf 3293443))) (node (node (lf 10805780625) (lf 819734300642885648) (lf 10805780625) (lf 10805780625)) (node (lf 69823350956087) (lf 1144008871808827436) (lf 69823350956087) (lf 69823350956087)) (node (lf 16040911015) (lf 1062965523690389572) (lf 16040911015) (lf 16040911015)) (node (lf 3375425) (lf 1062939679261163556) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134610055) (lf 878301992559493136) (lf 1071957873766400056) (lf 10134610055)) (node (lf 59926403964941) (lf 927825091356901400) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302231115) (lf 8855274924974350483510) (lf 5302231115) (lf 5302231115)) (node (lf 16175194349) (lf 8560027917512914272268) (lf 16175194349) (lf 16175194349))) (node (node (lf 927828394321764490) (lf 10939269166) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 32439284424723) (lf 819741997224329246) (lf 32439284424723) (lf 32439284424723)) (node (lf 1098997070630109380) (lf 1117005965339246656) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9187586568371679461560) (lf 7231916388498450808846) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10330573028832560988168) (lf 113262784905294) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953542169) (lf 1144008871808237612) (lf 35737953542169) (lf 35737953542169)) (node (lf 942183) (lf 950356287525617672) (lf 942183) (lf 942183)) (node (lf 3457297) (lf 792727003643379754) (lf 3457297) (lf 3457297))) (node (node (lf 88255274414894044026257412) (lf 1143993478645448720) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140200551866527) (lf 100063880069166) (lf 140200551866527) (lf 140200551866527)) (node (lf 15638241481) (lf 765699906710355976) (lf 15638241481) (lf 15638241481)) (node (lf 3440973) (lf 8707691956389057855526) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 1044928579018129450) (lf 77978150488493595035746308)) (node (lf 15637815463) (lf 900799098633388048) (lf 15637815463) (lf 15637815463)) (node (lf 1614019) (lf 1080980466318344238) (lf 1614019) (lf 1614019)) (node (lf 68727060930637) (lf 8707655911099364409352) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2885787659) (lf 734173610880778264) (lf 9003056050843736145988) (lf 2885787659)) (node (lf 130303739076749) (lf 900803493190172696) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758931085) (lf 1080963974449463350) (lf 13758931085) (lf 13758931085)) (node (lf 2007157) (lf 8560081960708442816524) (lf 2007157) (lf 2007157))) (node (node (lf 11879456911) (lf 1080971125167358006) (lf 11879456911) (lf 11879456911)) (node (lf 64324987412517) (lf 927828389891932190) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023575) (lf 9371873840927309676616) (lf 2023575) (lf 2023575)) (node (lf 68727329366077) (lf 8781505941087655018510) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10671579283) (lf 7379382255796850196496) (lf 10671579283) (lf 10671579283)) (node (lf 138001528610987) (lf 954857684640202796) (lf 138001528610987) (lf 138001528610987)) (node (lf 7047258181) (lf 1062965520469164052) (lf 7047258181) (lf 7047258181)) (node (lf 3326245) (lf 134151156957244) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1089541) (lf 3342701) (lf 1071953475719888944) (lf 1089541)) (node (lf 1044931881714614408) (lf 9372026932528314974224) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8412634141899923931268) (lf 102262903357492) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1957999) (lf 8707745983091911983112) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 1144021517937393688) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 25841409253391) (lf 9150512885654113337368) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071970524325265550) (lf 9150503897146556252218) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8523800631) (lf 8781505939988143390732) (lf 8523800631) (lf 8523800631))) (node (node (lf 10182836929063844724740) (lf 109964249595968) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772796967) (lf 9150539910550412492830) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885001) (lf 954875279510765644) (lf 16711885001) (lf 16711885001)) (node (lf 8523849841) (lf 738671706776043540) (lf 8523849841) (lf 8523849841))) (node (node (lf 10551960982613777399822) (lf 774698303832293392) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 68723839311917) (lf 9150512896649229615148) (lf 68723839311917) (lf 68723839311917)) (node (lf 15369543845) (lf 1071972721200316458) (lf 15369543845) (lf 15369543845)) (node (lf 3375413) (lf 7010564478907416199204) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221601413) (lf 89619861889040) (lf 1062947375842558002) (lf 13221601413)) (node (lf 8633913990596238000266) (lf 6862963498122637312024) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12101532535098123517960) (lf 1080977167783411764) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1144046262788341966) (lf 765699906978791436) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 43431850270731) (lf 94568939159596) (lf 43431850270731) (lf 43431850270731)) (node (lf 62126769446929) (lf 8855211861385427648542) (lf 62126769446929) (lf 62126769446929)) (node (lf 696403) (lf 1080973869248479296) (lf 696403) (lf 696403)) (node (lf 66528306077753) (lf 8560027918612425900046) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10671546503) (lf 1080973874818842696) (lf 10671546503) (lf 10671546503)) (node (lf 7010591510958326464662) (lf 1080958476085477420) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 137453047988378) (lf 9150666041026793046100) (lf 137453047988378) (lf 137453047988378)) (node (lf 3547567) (lf 882786895388966932) (lf 3547567) (lf 3547567))) (node (node (lf 319523) (lf 1080943082922688528) (lf 319523) (lf 319523)) (node (lf 34638576148527) (lf 109955995041838) (lf 34638576148527) (lf 34638576148527)) (node (lf 13282196226605860044900) (lf 720652915320127496) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3547567) (lf 8707718976887310499876) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 79169334018064) (lf 9002866893062316474424) (lf 7305658333200028598407)) (node (lf 33538393350157) (lf 819738698689445912) (lf 33538393350157) (lf 33538393350157)) (node (lf 15772278987) (lf 900819985864589366) (lf 15772278987) (lf 15772278987)) (node (lf 16175194289) (lf 6494001588452941152268) (lf 16175194289) (lf 16175194289))) (node (node (lf 9346855575561) (lf 139648916504622) (lf 9346855575561) (lf 9346855575561)) (node (lf 92487031301390908245950482) (lf 1080950779504132126) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 729171) (lf 1117009263874179136) (lf 729171) (lf 729171)) (node (lf 8523849851) (lf 801718803024461838) (lf 8523849851) (lf 8523849851))) (node (node (lf 88520954912905) (lf 116561319788628) (lf 88520954912905) (lf 88520954912905)) (node (lf 11511056563710617616408) (lf 7600878308063751618604) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1990885) (lf 950349690724188172) (lf 1990885) (lf 1990885)) (node (lf 3408153) (lf 1044928582776586282) (lf 3408153) (lf 3408153))) (node (node (lf 1368103) (lf 819734305340571664) (lf 1368103) (lf 1368103)) (node (lf 1144019321196298398) (lf 102262903357486) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1925227) (lf 1098966279136378888) (lf 1925227) (lf 1925227)) (node (lf 3408207) (lf 1062940778772791334) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 8560145027595900534826) (lf 1335429)) (node (lf 12416589989) (lf 918813497142902800) (lf 12416589989) (lf 12416589989)) (node (lf 46734412161093) (lf 136347764326446) (lf 46734412161093) (lf 46734412161093)) (node (lf 110016824881924623630630956) (lf 8560090965708674318344) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476770955) (lf 878301993096364056) (lf 9003083094431732973676) (lf 11476770955)) (node (lf 1062946280693907596) (lf 1080947480969347096) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695823) (lf 900822184887844922) (lf 1695823) (lf 1695823)) (node (lf 68727329169461) (lf 801717703512834060) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11879456909) (lf 107214866481210) (lf 11879456909) (lf 11879456909)) (node (lf 64325524332597) (lf 86869740617758) (lf 64325524332597) (lf 64325524332597)) (node (lf 8120901717) (lf 9150666034429723279432) (lf 8120901717) (lf 8120901717)) (node (lf 8523735103) (lf 8781695092272004923406) (lf 8523735103) (lf 8523735103))) (node (node (lf 10805797013) (lf 9150269686876188377104) (lf 10805797013) (lf 10805797013)) (node (lf 1126004372998078634) (lf 1144008871808335916) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852564549) (lf 116009483075620) (lf 7852564549) (lf 7852564549)) (node (lf 3309863) (lf 1062977066146562152) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 9002866888664269963312) (lf 4630585349)) (node (lf 1400875) (lf 6346391613663047041048) (lf 1400875) (lf 1400875)) (node (lf 5302198343) (lf 116553870213172) (lf 5302198343) (lf 5302198343)) (node (lf 69826438094895) (lf 8781713103371979554824) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9731940491) (lf 107212987432990) (lf 9731940491) (lf 9731940491)) (node (lf 34637770711055) (lf 954846692208443416) (lf 34637770711055) (lf 34637770711055)) (node (lf 1695945) (lf 927843786141843514) (lf 1695945) (lf 1695945)) (node (lf 16712130791) (lf 9003074034455920082956) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268876933) (lf 113262784528448) (lf 10268876933) (lf 10268876933)) (node (lf 93696104730989123407757334) (lf 1080950780309930014) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761883) (lf 9372026965513663807564) (lf 761883) (lf 761883)) (node (lf 8523751489) (lf 6494019607249497178132) (lf 8523751489) (lf 8523751489))) (node (node (lf 88521357582479) (lf 774698305040252944) (lf 88521357582479) (lf 88521357582479)) (node (lf 11658900736126696718380) (lf 9150539918246993887276) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 7047274535) (lf 1044951123838697520) (lf 7047274535) (lf 7047274535)) (node (lf 3408183) (lf 828752495416639524) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 774708755769425936) (lf 8560145031993947045938) (lf 1105927)) (node (lf 33538393350187) (lf 7600833261072361553944) (lf 33538393350187) (lf 33538393350187)) (node (lf 14564270277) (lf 116556554731572) (lf 14564270277) (lf 14564270277)) (node (lf 7584211053) (lf 882793497290637324) (lf 7584211053) (lf 7584211053))) (node (node (lf 43433863553039) (lf 837764099630121004) (lf 43433863553039) (lf 43433863553039)) (node (lf 11216124835161333678096) (lf 86864908632094) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1728659) (lf 927853678659469376) (lf 1728659) (lf 1728659)) (node (lf 136905775554745) (lf 7010510423617259749390) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1253401) (lf 954875282128011340) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 819749693805723692) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778319) (lf 9372062998708729348180) (lf 778319) (lf 778319)) (node (lf 3326217) (lf 765702107344224292) (lf 3326217) (lf 3326217))) (node (node (lf 1368227) (lf 819734300642934800) (lf 1368227) (lf 1368227)) (node (lf 69823216705583) (lf 131948911951918) (lf 69823216705583) (lf 69823216705583)) (node (lf 13282196226605860028488) (lf 7010393326728413020168) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3293509) (lf 9003056033251550101540) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13745036271621) (lf 954852740864573456) (lf 882809985133166652) (lf 13745036271621)) (node (lf 59927477723173) (lf 83571205636120) (lf 59927477723173) (lf 59927477723173)) (node (lf 1679437) (lf 1080963973643763766) (lf 1679437) (lf 1679437)) (node (lf 16175145137) (lf 6789167508031340363788) (lf 16175145137) (lf 16175145137))) (node (node (lf 10035244958226898321416) (lf 10939269172) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1089973376620322978) (lf 6863008537417445982238) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 679959) (lf 131949717749824) (lf 679959) (lf 679959)) (node (lf 17114816747) (lf 828740400788733966) (lf 17114816747) (lf 17114816747))) (node (node (lf 119307817394313) (lf 1144046259834699888) (lf 119307817394313) (lf 119307817394313)) (node (lf 136901614297241) (lf 9371765739143089799212) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990887) (lf 116007872462860) (lf 1990887) (lf 1990887)) (node (lf 3522841) (lf 882802294725836848) (lf 3522841) (lf 3522841))) (node (node (lf 10847144912192639614982) (lf 837748703850086416) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 35738356260913) (lf 116553870213166) (lf 35738356260913) (lf 35738356260913)) (node (lf 16040960235) (lf 738665109706276872) (lf 16040960235) (lf 16040960235)) (node (lf 3539279) (lf 792726996932493354) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335431) (lf 3178857) (lf 801737494722134064) (lf 1335431)) (node (lf 15637880997) (lf 927820696397660176) (lf 15637880997) (lf 15637880997)) (node (lf 97926681079912863791333380) (lf 1080963973643681844) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132507057823917) (lf 855758700152324104) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13624270987) (lf 900827138058944536) (lf 13624270987) (lf 13624270987)) (node (lf 26941189349391) (lf 7822320290746845429784) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322920488879339913230) (lf 1080966172667019322) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1117027414004498644) (lf 9002839847275296391180) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10134659219) (lf 1116999922454822970) (lf 10134659219) (lf 10134659219)) (node (lf 33538661720085) (lf 9371846796239801221150) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120901657) (lf 9372062992111659581512) (lf 8120901657) (lf 8120901657)) (node (lf 140204578824383) (lf 738678309751390228) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 87971266199692) (lf 711647909451644944) (lf 87971266199692) (lf 87971266199692)) (node (lf 35738222026805) (lf 9150485875051465343020) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443580645) (lf 950356289807319082) (lf 16443580645) (lf 16443580645)) (node (lf 3244331) (lf 765702100633337892) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 8781713125362212110384) (lf 4630683653)) (node (lf 90068884532266470469812234) (lf 7600770210677578252312) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893165191) (lf 139646432968756) (lf 13893165191) (lf 13893165191)) (node (lf 140203907735783) (lf 639588116927201292) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9731940485) (lf 1080953531370700830) (lf 9731940485) (lf 9731940485)) (node (lf 1450033) (lf 1116976278794076184) (lf 1450033) (lf 1450033)) (node (lf 16174915785) (lf 1080966173472718906) (lf 16174915785) (lf 16174915785)) (node (lf 17114783975) (lf 801728704132038670) (lf 17114783975) (lf 17114783975))) (node (node (lf 1237015) (lf 131954482479168) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 1144001175227432990) (lf 105015777091751) (lf 105015777091751)) (node (lf 1007643) (lf 9150539936938691559502) (lf 1007643) (lf 1007643)) (node (lf 8121098305) (lf 8707655917696434176020) (lf 8121098305) (lf 8121098305))) (node (node (lf 855771900802187406) (lf 9150359758868735950864) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 35738356244511) (lf 1080958476891324460) (lf 35738356244511) (lf 35738356244511)) (node (lf 15638257863) (lf 116011630624828) (lf 15638257863) (lf 15638257863)) (node (lf 3391803) (lf 9002839860469435924516) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597689991) (lf 89619861766160) (lf 855785088431390776) (lf 9597689991)) (node (lf 24741897609229) (lf 9371720692151699734552) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638143177) (lf 136347764326452) (lf 15638143177) (lf 15638143177)) (node (lf 7584194665) (lf 6493992581253686394892) (lf 7584194665) (lf 7584194665))) (node (node (lf 113810124955783) (lf 94568939749420) (lf 113810124955783) (lf 113810124955783)) (node (lf 1466419) (lf 900806791724908574) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 112158508154944) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136904835801273) (lf 7010528438015769264142) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10330428896601853558792) (lf 112163273277516) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524279136309) (lf 918828887084269612) (lf 66524279136309) (lf 66524279136309)) (node (lf 1769632) (lf 1144046255204171888) (lf 1769632) (lf 1769632)) (node (lf 3293455) (lf 1098968479770247204) (lf 3293455) (lf 3293455))) (node (node (lf 10773132750418740527108) (lf 927820693310439440) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 69823216672799) (lf 837769590141796398) (lf 69823216672799) (lf 69823216672799)) (node (lf 15638257865) (lf 7010402333927667777544) (lf 15638257865) (lf 15638257865)) (node (lf 3424585) (lf 765703200144965670) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9740205143286557491204) (lf 1116971880478433296) (lf 1044942872669356092) (lf 9740205143286557491204)) (node (lf 97318390292621) (lf 9150404799263056248856) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124496039062568972) (lf 8855337975369133785142) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7852679219) (lf 8560054939110678544396) (lf 7852679219) (lf 7852679219))) (node (node (lf 1225005488064790536) (lf 131954482479156) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 33538930286643) (lf 9371765731446508404766) (lf 33538930286643) (lf 33538930286643)) (node (lf 1777875) (lf 139646433460288) (lf 1777875) (lf 1777875)) (node (lf 1144052310303654074) (lf 882783596854083598) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 7969822190145161560200) (lf 139648916504700) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 34638710399027) (lf 7822257251347178405932) (lf 34638710399027) (lf 34638710399027)) (node (lf 1925315) (lf 950352989393338382) (lf 1925315) (lf 1925315)) (node (lf 3473695) (lf 101165807665208) (lf 3473695) (lf 3473695))) (node (node (lf 127005875298439) (lf 927820693310537744) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362592305) (lf 139646432968750) (lf 4362592305) (lf 4362592305)) (node (lf 16846282987) (lf 747672308961034248) (lf 16846282987) (lf 16846282987)) (node (lf 3473749) (lf 8707655929791062081578) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 90119) (lf 3473751) (lf 8707691958588081111082) (lf 90119)) (node (lf 15637733541) (lf 1143993478645547024) (lf 15637733541) (lf 15637733541)) (node (lf 11806208975238779568176) (lf 1117005965339246638) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9224444023324234301610) (lf 792708305234821128) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7379382255801213173892) (lf 107212048400400) (lf 1099005860212703292) (lf 7379382255801213173892)) (node (lf 97318390243469) (lf 9150422813661565763608) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980237) (lf 918834387863830582) (lf 13758980237) (lf 13758980237)) (node (lf 16577880243) (lf 792710504258076684) (lf 16577880243) (lf 16577880243))) (node (node (lf 88520417992841) (lf 900827140072210486) (lf 88520417992841) (lf 88520417992841)) (node (lf 33538661834773) (lf 9371783745845017919518) (lf 33538661834773) (lf 33538661834773)) (node (lf 2023635) (lf 8855365006862502707272) (lf 2023635) (lf 2023635)) (node (lf 8389501021) (lf 7231979438893234110478) (lf 8389501021) (lf 8389501021))) (node (node (lf 1269907) (lf 6715299469142098378768) (lf 1269907) (lf 1269907)) (node (lf 105015911276715) (lf 900814488306450476) (lf 105015911276715) (lf 105015911276715)) (node (lf 1876069) (lf 1071972719321268238) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 107762877497404) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 3178861) (lf 882802288551755824) (lf 1335443)) (node (lf 15637880969) (lf 9371900831738748370960) (lf 15637880969) (lf 15637880969)) (node (lf 125908377247941) (lf 927843783054671924) (lf 125908377247941) (lf 125908377247941)) (node (lf 1080994218401956012) (lf 1098953083654209544) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 42334217707533) (lf 89620399226904) (lf 42334217707533) (lf 42334217707533)) (node (lf 61027123601455) (lf 9150503878454858579992) (lf 61027123601455) (lf 61027123601455)) (node (lf 13893165199) (lf 9150485882748046737466) (lf 13893165199) (lf 13893165199)) (node (lf 136355885383892) (lf 1071933684510588940) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 1220629) (lf 109955995140131) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593222676) (lf 9150512888952648220702) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1777865) (lf 9371873843126332932172) (lf 1777865) (lf 1777865)) (node (lf 140204243271870) (lf 1098966279941685268) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1302559) (lf 9150296708473952649232) (lf 1302559) (lf 1302559)) (node (lf 68723570860077) (lf 918828890305691692) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906676901) (lf 950367284923760682) (lf 15906676901) (lf 15906676901)) (node (lf 3244337) (lf 9002803831672416895012) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221568645) (lf 3506557) (lf 8781478939281100046386) (lf 13221568645)) (node (lf 837764100167843978) (lf 774702701878804504) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12101532535098123534404) (lf 1080976068271767604) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1144046262788374758) (lf 6493920523659648335884) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 13758734477) (lf 107212987924510) (lf 13758734477) (lf 13758734477)) (node (lf 35737416605713) (lf 6715389548831227346974) (lf 35737416605713) (lf 35737416605713)) (node (lf 1646737) (lf 918844280247222336) (lf 1646737) (lf 1646737)) (node (lf 8121147497) (lf 738668408241160206) (lf 8121147497) (lf 8121147497))) (node (node (lf 12282175639) (lf 139648916504640) (lf 12282175639) (lf 12282175639)) (node (lf 135802505322675) (lf 918828887084220460) (lf 135802505322675) (lf 135802505322675)) (node (lf 2056395) (lf 9372026966613175435342) (lf 2056395) (lf 2056395)) (node (lf 3326211) (lf 828743699323617300) (lf 3326211) (lf 3326211))) (node (node (lf 1319065) (lf 837748699420803088) (lf 1319065) (lf 1319065)) (node (lf 35738356146207) (lf 100059182432302) (lf 35738356146207) (lf 35738356146207)) (node (lf 9076870068535266164902) (lf 1071984268823871592) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408193) (lf 1071946878650122276) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 837748700024881168) (lf 1098979471933276216) (lf 11208351879)) (node (lf 33538393350181) (lf 1080947480969199640) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893214411) (lf 9150422830154240180278) (lf 13893214411) (lf 13893214411)) (node (lf 132507192107185) (lf 8707601870102859120652) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 927828394321764486) (lf 13086752814) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 63225878470707) (lf 837756396002246686) (lf 63225878470707) (lf 63225878470707)) (node (lf 972894631594852500) (lf 113258019799104) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1121531562716496056) (lf 8560081961807954444302) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10330573028832560971784) (lf 1144027565989544014) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 66524816023605) (lf 819749694476828716) (lf 66524816023605) (lf 66524816023605)) (node (lf 106994141370981130044981282) (lf 950357387037261832) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522833) (lf 828755800662409258) (lf 3522833) (lf 3522833))) (node (node (lf 11611185285) (lf 819734301314039824) (lf 11611185285) (lf 11611185285)) (node (lf 140200551833759) (lf 102258876825646) (lf 140200551833759) (lf 140200551833759)) (node (lf 16712081641) (lf 87970057519112) (lf 16712081641) (lf 16712081641)) (node (lf 3457357) (lf 855775192826740774) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1106053) (lf 3539291) (lf 1062942977796046890) (lf 1106053)) (node (lf 12416508041) (lf 9371846788543219826704) (lf 12416508041) (lf 12416508041)) (node (lf 1630403) (lf 1117024657037197358) (lf 1630403) (lf 1630403)) (node (lf 68727060930605) (lf 8781442887394336833544) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2885804043) (lf 878288798956634136) (lf 8781713156148537688168) (lf 2885804043)) (node (lf 792728653582860428) (lf 918817891968090136) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15906480269) (lf 9372026953419035902006) (lf 15906480269) (lf 15906480269)) (node (lf 68727597867093) (lf 8707655913298387664908) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 88520417976457) (lf 1144014371850010678) (lf 88520417976457) (lf 88520417976457)) (node (lf 64324987412501) (lf 954849988058808350) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108004269683425430) (lf 9150539933640156676168) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 114852565098911132447113276) (lf 8707745986390446866446) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12550660251) (lf 7526956208386795044880) (lf 12550660251) (lf 12550660251)) (node (lf 102816351084699) (lf 1080958476085624876) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258149) (lf 116009886548010) (lf 7047258149) (lf 7047258149)) (node (lf 3162407) (lf 1071961175657136190) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3162479) (lf 1098975073886765104) (lf 872488965)) (node (lf 1044936279761125512) (lf 1116971880747565072) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8412670170696942895236) (lf 109955995140148) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826572574799) (lf 8707908112678497615880) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9887797121270329483274) (lf 89620801290270) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 61026049810471) (lf 927825094444171288) (lf 61026049810471) (lf 61026049810471)) (node (lf 13893214409) (lf 918836586887086138) (lf 13893214409) (lf 13893214409)) (node (lf 7986798647) (lf 8707908114877520871436) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981059645083369476) (lf 112161125400640) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638441930791) (lf 954849990743326750) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564270233) (lf 9371900864724097204300) (lf 14564270233) (lf 14564270233)) (node (lf 8523849793) (lf 7010501419716539875348) (lf 8523849793) (lf 8523849793))) (node (node (lf 10551960982613777367054) (lf 774698304234946576) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 68723570810925) (lf 927836089560449068) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003074085041038983332) (lf 1098994318964588586) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391797) (lf 8707664933691781955620) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074183301) (lf 684626312694005776) (lf 1071954575231516722) (lf 11074183301)) (node (lf 1053944578863022218) (lf 774702703086764056) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13490512069) (lf 1117005965339246644) (lf 13490512069) (lf 13490512069)) (node (lf 1144045712696983758) (lf 792721504743063564) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 43431850270727) (lf 107213926858796) (lf 43431850270727) (lf 43431850270727)) (node (lf 11215908654132681342992) (lf 9150359766565317345310) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1745107) (lf 1117002666804314176) (lf 1745107) (lf 1745107)) (node (lf 8121032761) (lf 8707601871202370748430) (lf 8121032761) (lf 8121032761))) (node (node (lf 12282224791) (lf 1117002671837872200) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925158) (lf 1116987273641312300) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820749) (lf 1080980467123880020) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 1062930883168141332) (lf 3178761) (lf 3178761))) (node (node (lf 352291) (lf 1116971880478523408) (lf 352291) (lf 352291)) (node (lf 34638576148511) (lf 112155286732846) (lf 34638576148511) (lf 34638576148511)) (node (lf 13282160193960349040712) (lf 6272523563778688778248) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178821) (lf 9002866882067200196644) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 107212047908880) (lf 8707908139066776682552) (lf 1122313)) (node (lf 59927477755949) (lf 83567179104280) (lf 59927477755949) (lf 59927477755949)) (node (lf 13893197963) (lf 918834384642506806) (lf 13893197963) (lf 13893197963)) (node (lf 16175177961) (lf 747674507984289804) (lf 16175177961) (lf 16175177961))) (node (node (lf 26939175854093) (lf 139651063988270) (lf 26939175854093) (lf 26939175854093)) (node (lf 102816619585683) (lf 1116979577059967006) (lf 102816619585683) (lf 102816619585683)) (node (lf 729159) (lf 116556554731584) (lf 729159) (lf 729159)) (node (lf 8389615675) (lf 7010564466812788293646) (lf 8389615675) (lf 8389615675))) (node (node (lf 101715631349909) (lf 1117024662070427760) (lf 101715631349909) (lf 101715631349909)) (node (lf 11511308769138242387992) (lf 7822239236948668891180) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1876163) (lf 950352989259120652) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 1062942981286101034) (lf 3424537) (lf 3424537))) (node (node (lf 10846928735012479320070) (lf 9371765723749927010320) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 139650796044446) (lf 1144016568389681198) (lf 139650796044446) (lf 139650796044446)) (node (lf 7449976939) (lf 6272631650169745866760) (lf 7449976939) (lf 7449976939)) (node (lf 3440975) (lf 1071947978161750054) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1597573) (lf 3195235) (lf 8707718980185845383210) (lf 1597573)) (node (lf 11879620745) (lf 9371864802941729341456) (lf 11879620745) (lf 11879620745)) (node (lf 55530505183301) (lf 139646433460270) (lf 55530505183301) (lf 55530505183301)) (node (lf 110016382146554406048989228) (lf 8707664918298619166728) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624254603) (lf 878304192119652376) (lf 13624254603) (lf 13624254603)) (node (lf 1062944631225090188) (lf 1116976278525181976) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12322920488879339946054) (lf 918836583665762362) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 112434676557187077582389300) (lf 828739301277106188) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10805715081) (lf 900827140340645946) (lf 10805715081) (lf 10805715081)) (node (lf 31339638464533) (lf 1144001175226941470) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973385241) (lf 1080973870054113352) (lf 5973385241) (lf 5973385241)) (node (lf 115457101795695841518534718) (lf 9003056021156922195982) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10805797005) (lf 684626316519211024) (lf 10805797005) (lf 10805797005)) (node (lf 1126004372998078618) (lf 7527172396562072010796) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852564517) (lf 1062965521542905892) (lf 7852564517) (lf 7852564517)) (node (lf 3326247) (lf 1099005863165591656) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3277173) (lf 8707746005082144538672) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 711652307095502872) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15503794375) (lf 131948912050228) (lf 15503794375) (lf 15503794375)) (node (lf 110621361578709332567834670) (lf 6051171644292049518604) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 95117487743115) (lf 900809546275553310) (lf 95117487743115) (lf 95117487743115)) (node (lf 61027123585063) (lf 9150666008041444212760) (lf 61027123585063) (lf 61027123585063)) (node (lf 1974479) (lf 9371873833230728282170) (lf 1974479) (lf 1974479)) (node (lf 16712130743) (lf 6493920524759159963662) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295441557) (lf 116553870237760) (lf 14295441557) (lf 14295441557)) (node (lf 105015777091763) (lf 9372026940224896368670) (lf 105015777091763) (lf 105015777091763)) (node (lf 680011) (lf 1117004866096398412) (lf 680011) (lf 680011)) (node (lf 8389599345) (lf 765693304540315668) (lf 8389599345) (lf 8389599345))) (node (node (lf 105014166282383) (lf 7600833256674315042832) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 954857687324721196) (lf 1564735) (lf 1564735)) (node (lf 7449927719) (lf 1062965522348212272) (lf 7449927719) (lf 7449927719)) (node (lf 3424567) (lf 8560118002699601379364) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1006706695) (lf 878296495001272336) (lf 8707718984583891894322) (lf 1006706695)) (node (lf 26941055131661) (lf 8855211858086892765208) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638012101) (lf 1117024657037197364) (lf 15638012101) (lf 15638012101)) (node (lf 7584211049) (lf 1044923083876270092) (lf 7584211049) (lf 7584211049))) (node (node (lf 43433863667727) (lf 878304193461829676) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879686289) (lf 819741997224280094) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 954875276826345536) (lf 1744981) (lf 1744981)) (node (lf 136905641238745) (lf 8707610878401625505806) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 13745439023113) (lf 954875284275494988) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515577) (lf 837764092583641132) (lf 1515577) (lf 1515577)) (node (lf 1040479) (lf 1144030862041382996) (lf 1040479) (lf 1040479)) (node (lf 3195149) (lf 792723705108496420) (lf 3195149) (lf 3195149))) (node (node (lf 1400995) (lf 79169132593168) (lf 1400995) (lf 1400995)) (node (lf 69823216705567) (lf 136347495333934) (lf 69823216705567) (lf 69823216705567)) (node (lf 136905372803303) (lf 6051171642093026263048) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342661) (lf 8781713118765142343716) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40133852274697) (lf 954870333050617872) (lf 1044939574134423612) (lf 40133852274697)) (node (lf 59926403915789) (lf 1143997876691959832) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 1116992771199598646) (lf 59928551661581) (lf 59928551661581)) (node (lf 1085498367919587504) (lf 765688906493804556) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1224988445433233416) (lf 112161125400628) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1089971177395601554) (lf 819741997895434270) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 581655) (lf 1144046255204073536) (lf 581655) (lf 581655)) (node (lf 17114816699) (lf 7010591488410552565774) (lf 17114816699) (lf 17114816699))) (node (node (lf 6789122479188201341064) (lf 136352529088632) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622809) (lf 837764092986343468) (lf 16711622809) (lf 16711622809)) (node (lf 1892547) (lf 1062965519932293132) (lf 1892547) (lf 1892547)) (node (lf 3359007) (lf 1062946279820984368) (lf 3359007) (lf 3359007))) (node (node (lf 12282290311) (lf 9371783738148436525072) (lf 12282290311) (lf 12282290311)) (node (lf 4362592317) (lf 131948912050222) (lf 4362592317) (lf 4362592317)) (node (lf 16846266603) (lf 8560027915313891016712) (lf 16846266603) (lf 16846266603)) (node (lf 3375445) (lf 7010555475006696325162) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597575) (lf 3211625) (lf 9002812845468741419056) (lf 1597575)) (node (lf 15637717129) (lf 9371873810140984098832) (lf 15637717129) (lf 15637717129)) (node (lf 97926681115941660810297348) (lf 1116992771199516724) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307497500845) (lf 882780298319200264) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11476885643) (lf 918841536568459288) (lf 11476885643) (lf 11476885643)) (node (lf 61026184060971) (lf 9150485864056349065240) (lf 61026184060971) (lf 61026184060971)) (node (lf 100949364644899552838074382) (lf 1116994970222854202) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136355885498596) (lf 855760899175579660) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 12013707411) (lf 102265521143866) (lf 12013707411) (lf 12013707411)) (node (lf 64325524299813) (lf 7822338308443889827870) (lf 64325524299813) (lf 64325524299813)) (node (lf 1777877) (lf 1144024264971616328) (lf 1777877) (lf 1777877)) (node (lf 140204310388927) (lf 765699907515662356) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10738679956) (lf 6715326490739862650896) (lf 10738679956) (lf 10738679956)) (node (lf 35738222026797) (lf 900814491796176940) (lf 35738222026797) (lf 35738222026797)) (node (lf 15638241477) (lf 950357389318963242) (lf 15638241477) (lf 15638241477)) (node (lf 3326251) (lf 7010528450110397169700) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 9003074054247129382960) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 8855148807692109463576) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15503777927) (lf 1080973869248479284) (lf 15503777927) (lf 15503777927)) (node (lf 140203907735759) (lf 7010402336126691033100) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 11611021453) (lf 1080971123556745246) (lf 11611021453) (lf 11611021453)) (node (lf 26941189365777) (lf 9372062965723380514840) (lf 26941189365777) (lf 26941189365777)) (node (lf 13758963857) (lf 9372026955618059157562) (lf 13758963857) (lf 13758963857)) (node (lf 17114783927) (lf 828750301896310798) (lf 17114783927) (lf 17114783927))) (node (node (lf 2080579607) (lf 136350381572160) (lf 2080579607) (lf 2080579607)) (node (lf 105015777091735) (lf 94561490026540) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608356753915930) (lf 954876379022393422) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3162371) (lf 6789203541226405904404) (lf 3162371) (lf 3162371))) (node (node (lf 855771350710796430) (lf 774698309066784784) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 69823350956091) (lf 9372026947921477763116) (lf 69823350956091) (lf 69823350956091)) (node (lf 15638257831) (lf 129756532932668) (lf 15638257831) (lf 15638257831)) (node (lf 3244349) (lf 855774093315112996) (lf 3244349) (lf 3244349)))) (node (node (node (lf 10134560903) (lf 79169333919760) (lf 882806686598266936) (lf 10134560903)) (node (lf 59926403964965) (lf 83566373748760) (lf 59926403964965) (lf 59926403964965)) (node (lf 15638012041) (lf 1144050653250650164) (lf 15638012041) (lf 15638012041)) (node (lf 62129722695729) (lf 6789140486433576091660) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 711647915559436422) (lf 107213927448620) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 32439284441139) (lf 1116979577059917854) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762974726248130400632852) (lf 1144026463994478656) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1121531563521933528) (lf 8707628892800135020558) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10330573011789929414664) (lf 1080977173353726030) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737953558553) (lf 927836086473228332) (lf 35737953558553) (lf 35737953558553)) (node (lf 843877) (lf 1144050653250683000) (lf 843877) (lf 843877)) (node (lf 3375377) (lf 765703206855852070) (lf 3375377) (lf 3375377))) (node (node (lf 10773348927599370608674) (lf 1080943082922737680) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 69823216607263) (lf 100059853537326) (lf 69823216607263) (lf 69823216607263)) (node (lf 136905372803301) (lf 8707502788712033533960) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457353) (lf 792724797909237798) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10268778631) (lf 1116971880478695440) (lf 1062957271447273532) (lf 10268778631)) (node (lf 130304007577771) (lf 819738703387082776) (lf 130304007577771) (lf 130304007577771)) (node (lf 12249124504285601153036) (lf 9150485880549023481910) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577896691) (lf 8707628891700623392780) (lf 16577896691) (lf 16577896691))) (node (node (lf 79724190736521) (lf 136350381572148) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638579237) (lf 837756396404949022) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777863) (lf 7822338331533634011208) (lf 1777863) (lf 1777863)) (node (lf 8389615725) (lf 1044913185855340558) (lf 8389615725) (lf 8389615725))) (node (node (lf 1269787) (lf 139651063988348) (lf 1269787) (lf 1269787)) (node (lf 34638710399019) (lf 8855274919476792344620) (lf 34638710399019) (lf 34638710399019)) (node (lf 1925283) (lf 950356287928270862) (lf 1925283) (lf 1925283)) (node (lf 3490079) (lf 882806692772347960) (lf 3490079) (lf 3490079))) (node (node (lf 1035927981061849222) (lf 954842291477413904) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 35738222010417) (lf 1117002666804314158) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040943819) (lf 6494019600652427411464) (lf 16040943819) (lf 16040943819)) (node (lf 3490133) (lf 8781442906086034505770) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 155655) (lf 3539287) (lf 855777391849996330) (lf 155655)) (node (lf 12416589991) (lf 7600959357463881646096) (lf 12416589991) (lf 12416589991)) (node (lf 565315) (lf 113258019799086) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 7010555456314998652936) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 1144003925214478352) (lf 1071986461069115452) (lf 1138699)) (node (lf 130304007577765) (lf 837753101896597528) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871693) (lf 8855364996966898057270) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846315699) (lf 7010555458514021908492) (lf 16846315699) (lf 16846315699))) (node (node (lf 97316511015049) (lf 918841538581725238) (lf 97316511015049) (lf 97316511015049)) (node (lf 64325524299827) (lf 900806791725056030) (lf 64325524299827) (lf 64325524299827)) (node (lf 1728663) (lf 9150512912042392404040) (lf 1728663) (lf 1728663)) (node (lf 8389500989) (lf 8560145012202737745934) (lf 8389500989) (lf 8389500989))) (node (node (lf 1269899) (lf 6862873421732043227152) (lf 1269899) (lf 1269899)) (node (lf 138001528610995) (lf 918828887084367916) (lf 138001528610995) (lf 138001528610995)) (node (lf 7315726437) (lf 950352989795991572) (lf 7315726437) (lf 7315726437)) (node (lf 3260709) (lf 127554087092284) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597587) (lf 3195245) (lf 1044931877553012784) (lf 1597587)) (node (lf 828759099600830600) (lf 9150666003643397701648) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412670172896167502018) (lf 1080966172666970164) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1067481769849749676) (lf 8707718961494147710984) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9887652990688889487364) (lf 107212585271320) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 61026184060943) (lf 918817895189413912) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040714383) (lf 900822188377571386) (lf 16040714383) (lf 16040714383)) (node (lf 2023543) (lf 1098955282677465100) (lf 2023543) (lf 2023543))) (node (node (lf 29138736029715) (lf 109962102112320) (lf 29138736029715) (lf 29138736029715)) (node (lf 1499191) (lf 927828392979054622) (lf 1499191) (lf 1499191)) (node (lf 2040025) (lf 8855392030659290234956) (lf 2040025) (lf 2040025)) (node (lf 1148555360443678910) (lf 6567779561946705330196) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10551960965571011592206) (lf 711647914283483152) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738221977645) (lf 9371864818334892130348) (lf 35738221977645) (lf 35738221977645)) (node (lf 16443547845) (lf 1044951123436044330) (lf 16443547845) (lf 16443547845)) (node (lf 3162419) (lf 6789203550022498926628) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 9002839868166017318962) (lf 10000375941)) (node (lf 1053944578930204834) (lf 774702702281457688) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12101460469257547055112) (lf 1117004865827602484) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1080995317913796814) (lf 666609714691473420) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 7527046280383705464964) (lf 1144003926154002462) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446957) (lf 774706001621647390) (lf 62126769446957) (lf 62126769446957)) (node (lf 1974417) (lf 927851479636181056) (lf 1974417) (lf 1974417)) (node (lf 8121131113) (lf 7010501416418004992014) (lf 8121131113) (lf 8121131113))) (node (node (lf 10671546515) (lf 139651063988288) (lf 10671546515) (lf 10671546515)) (node (lf 105015642742935) (lf 927836086473179180) (lf 105015642742935) (lf 105015642742935)) (node (lf 1663131) (lf 1117005965608026190) (lf 1663131) (lf 1663131)) (node (lf 3350935) (lf 9002839851673342902292) (lf 3350935) (lf 3350935))) (node (node (lf 1319057) (lf 79169132544016) (lf 1319057) (lf 1319057)) (node (lf 69823350956079) (lf 102258474123310) (lf 69823350956079) (lf 69823350956079)) (node (lf 1908841) (lf 1071986467847127148) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 1098968476816998436) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355835527) (lf 878304191582781456) (lf 8560145035292481929272) (lf 13355835527)) (node (lf 26941055082509) (lf 1116976278525034520) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772262603) (lf 837769594571014198) (lf 15772262603) (lf 15772262603)) (node (lf 16175194345) (lf 9002749775282748817420) (lf 16175194345) (lf 16175194345))) (node (node (lf 927828394254614662) (lf 131954482479150) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 92484965266054652776169490) (lf 86865713987614) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1098997070630109332) (lf 1144027563506122816) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1121530463204868280) (lf 8707655914397899292686) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 88520954929301) (lf 1144027568137027662) (lf 88520954929301) (lf 88520954929301)) (node (lf 66524279119897) (lf 7379517379178834346028) (lf 66524279119897) (lf 66524279119897)) (node (lf 1892581) (lf 116007604027400) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 93469226270762) (lf 3277077) (lf 3277077))) (node (node (lf 15369347237) (lf 7822239221555506102288) (lf 15369347237) (lf 15369347237)) (node (lf 105015844192414) (lf 1080966172666970158) (lf 105015844192414) (lf 105015844192414)) (node (lf 16712016073) (lf 882793497022201864) (lf 16712016073) (lf 16712016073)) (node (lf 3539277) (lf 882796790993616934) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1071950177185005610) (lf 1138821)) (node (lf 15637880999) (lf 7822338300747308433424) (lf 15637880999) (lf 15637880999)) (node (lf 1663171) (lf 131949717749806) (lf 1663171) (lf 1663171)) (node (lf 62129722466349) (lf 801715504489578504) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9597722763) (lf 107212584632344) (lf 9003074085033454960744) (lf 9597722763)) (node (lf 1062946280693907620) (lf 927825091357048856) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886822541) (lf 1116992771468492854) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727597867061) (lf 8781442889593360089100) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731940489) (lf 1144021519950659638) (lf 9731940489) (lf 9731940489)) (node (lf 33538930286629) (lf 1080950779504230430) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777753) (lf 954873080487510088) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 8781532962685419290638) (lf 2089087) (lf 2089087))) (node (node (lf 12550627475) (lf 7600743184681767469072) (lf 12550627475) (lf 12550627475)) (node (lf 138001260109995) (lf 1116987273641459756) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315693637) (lf 950352990869733412) (lf 7315693637) (lf 7315693637)) (node (lf 3211559) (lf 1044942876427747396) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 8707718983484380266544) (lf 1409359877)) (node (lf 1044936280432230536) (lf 9372062961325334003728) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 8412670172895966150788) (lf 112155286831156) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826572574767) (lf 8781695088973470040072) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9887797121270128132100) (lf 878304192522305566) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34637770743823) (lf 9371873814539030609944) (lf 34637770743823) (lf 34637770743823)) (node (lf 1695949) (lf 8855364999165921312826) (lf 1695949) (lf 1695949)) (node (lf 16712130803) (lf 8781695091172493295628) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268876947) (lf 112163272884288) (lf 10268876947) (lf 10268876947)) (node (lf 34638307680295) (lf 9371900839435329765406) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711884953) (lf 9150666036628746534988) (lf 16711884953) (lf 16711884953)) (node (lf 8523817073) (lf 9002749779680795328532) (lf 8523817073) (lf 8523817073))) (node (node (lf 86441664369572064459407374) (lf 6715389541134645952528) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11658630518499585720364) (lf 9371873825534146887724) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1892455) (lf 116010288382000) (lf 1892455) (lf 1892455)) (node (lf 3506485) (lf 8781451909986754379812) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221666949) (lf 734173610343907344) (lf 1098976173398392882) (lf 13221666949)) (node (lf 1417261) (lf 7379472332187444281368) (lf 1417261) (lf 1417261)) (node (lf 15638012103) (lf 113258019799092) (lf 15638012103) (lf 15638012103)) (node (lf 1974385) (lf 828750301762093068) (lf 1974385) (lf 1974385))) (node (node (lf 25840603766799) (lf 819749701120606252) (lf 25840603766799) (lf 25840603766799)) (node (lf 11216124835161333678124) (lf 774706005648179230) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1728707) (lf 109959484866624) (lf 1728707) (lf 1728707)) (node (lf 113643491687329514818043960) (lf 8781388847497343172622) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12282159239) (lf 109962102538312) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 94566321864748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369941) (lf 9372026969911710318676) (lf 8389369941) (lf 8389369941)) (node (lf 3211529) (lf 1071938082557100052) (lf 3211529) (lf 3211529))) (node (node (lf 417827) (lf 79173159075856) (lf 417827) (lf 417827)) (node (lf 69823216705591) (lf 113254932578350) (lf 69823216705591) (lf 69823216705591)) (node (lf 13282196222757368004680) (lf 6493884492663606050824) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3195205) (lf 8707908128071660404772) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13745036271623) (lf 918841536031588368) (lf 8781713129760258621496) (lf 13745036271623)) (node (lf 59926672416781) (lf 1080947480969248792) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772246155) (lf 927841584031465526) (lf 15772246155) (lf 15772246155)) (node (lf 132507057856689) (lf 6494019602851450667020) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 26939175854089) (lf 100066497314868) (lf 26939175854089) (lf 26939175854089)) (node (lf 133603213631667) (lf 86869740519454) (lf 133603213631667) (lf 133603213631667)) (node (lf 729111) (lf 1144030862041055296) (lf 729111) (lf 729111)) (node (lf 8523833403) (lf 7231925395697705566222) (lf 8523833403) (lf 8523833403))) (node (node (lf 101715094446217) (lf 131952335093872) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639129) (lf 9150404810258172526636) (lf 12416639129) (lf 12416639129)) (node (lf 1876131) (lf 950356287794053132) (lf 1876131) (lf 1876131)) (node (lf 3473689) (lf 1098971778305130538) (lf 3473689) (lf 3473689))) (node (node (lf 10847144912193109418018) (lf 837748699823554576) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 139650796011678) (lf 109955995140142) (lf 139650796011678) (lf 139650796011678)) (node (lf 7315742763) (lf 6493992579054663139336) (lf 7315742763) (lf 7315742763)) (node (lf 3457359) (lf 8560145025396877279270) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 8707908131370195288106) (lf 1138823)) (node (lf 15637815461) (lf 7822347307946563190800) (lf 15637815461) (lf 15637815461)) (node (lf 42336097181701) (lf 837769590141796404) (lf 42336097181701) (lf 42336097181701)) (node (lf 132507057873069) (lf 9002812823478508863496) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10403045515) (lf 89620398735384) (lf 10403045515) (lf 10403045515)) (node (lf 1062946280693858444) (lf 83571205734424) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12322848423038629232654) (lf 927843783054721082) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 136905641320661) (lf 8560117989505461846028) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11879587985) (lf 1080966176089964602) (lf 11879587985) (lf 11879587985)) (node (lf 64325255864357) (lf 9150485867354883948574) (lf 64325255864357) (lf 64325255864357)) (node (lf 8120901705) (lf 9372026963314640552008) (lf 8120901705) (lf 8120901705)) (node (lf 140204578889967) (lf 8781713106670514438158) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 10403094669) (lf 9371630615761105649680) (lf 10403094669) (lf 10403094669)) (node (lf 1126004372998013082) (lf 7600959372857044434988) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6778560549) (lf 950352991003951142) (lf 6778560549) (lf 6778560549)) (node (lf 3162411) (lf 747687702123823140) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 8707908134668730171440) (lf 4630618117)) (node (lf 90068884532267570048622626) (lf 711652307498156056) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 13490512007) (lf 136347495432244) (lf 13490512007) (lf 13490512007)) (node (lf 110620845065368920025317422) (lf 6272532573176966791180) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11610988683) (lf 918823944785068062) (lf 11610988683) (lf 11610988683)) (node (lf 61026049777679) (lf 1080947481775046680) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695889) (lf 8855392020763685584954) (lf 1695889) (lf 1695889)) (node (lf 17114783987) (lf 666610814203101198) (lf 17114783987) (lf 17114783987))) (node (node (lf 14295408773) (lf 116561319460928) (lf 14295408773) (lf 14295408773)) (node (lf 101717107957911) (lf 1116979577328959518) (lf 101717107957911) (lf 101717107957911)) (node (lf 679963) (lf 9372062994310682837068) (lf 679963) (lf 679963)) (node (lf 8389599297) (lf 8707628896098669903892) (lf 8389599297) (lf 8389599297))) (node (node (lf 720663361889681550) (lf 7822194185559232315408) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 35738356244535) (lf 9371900847131911159852) (lf 35738356244535) (lf 35738356244535)) (node (lf 16040927463) (lf 116010422599730) (lf 16040927463) (lf 16040927463)) (node (lf 3506487) (lf 8707691955289546227748) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617319431) (lf 79169333870608) (lf 9002866889763781591090) (lf 2617319431)) (node (lf 59926672416811) (lf 9150359763266782461976) (lf 59926672416811) (lf 59926672416811)) (node (lf 13490495625) (lf 131949717749812) (lf 13490495625) (lf 13490495625)) (node (lf 62129856913457) (lf 1062937482385784844) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 81605370723237347941498886) (lf 1080958479508570156) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16174686381) (lf 837756396002197534) (lf 16174686381) (lf 16174686381)) (node (lf 64327135043605) (lf 1080976068271767616) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641238713) (lf 6494019603950962294798) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 31337759301641) (lf 1080976073842098252) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558581) (lf 94562295382060) (lf 35737953558581) (lf 35737953558581)) (node (lf 778271) (lf 1117024657305698416) (lf 778271) (lf 778271)) (node (lf 3244301) (lf 90170691387428) (lf 3244301) (lf 3244301))) (node (node (lf 1466531) (lf 900799095143563280) (lf 1466531) (lf 1466531)) (node (lf 34638307647519) (lf 8321925166) (lf 34638307647519) (lf 34638307647519)) (node (lf 136904835915977) (lf 6493893499862860808200) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375433) (lf 9003074047650059616292) (lf 3375433) (lf 3375433)))) (node (node (node (lf 9739988966106397196292) (lf 1080943082922860560) (lf 1062953972912341052) (lf 9739988966106397196292)) (node (lf 59927477723149) (lf 819738699360550936) (lf 59927477723149) (lf 59927477723149)) (node (lf 12249124504285601153092) (lf 100063880151094) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1990771) (lf 7010528436916257636364) (lf 1990771) (lf 1990771))) (node (node (lf 1225005488064806924) (lf 113260637044788) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 1089973376418857106) (lf 8855256897381701435422) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 974871) (lf 136347764326464) (lf 974871) (lf 974871)) (node (lf 16846315707) (lf 8781478919489890746382) (lf 16846315707) (lf 16846315707))) (node (node (lf 7969822186296669536392) (lf 1144050655733727352) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 136351858475160) (lf 7379535393577343860780) (lf 136351858475160) (lf 136351858475160)) (node (lf 1892515) (lf 950340894765252622) (lf 1892515) (lf 1892515)) (node (lf 3408159) (lf 1098975076840013872) (lf 3408159) (lf 3408159))) (node (node (lf 15503646887) (lf 900799095143661584) (lf 15503646887) (lf 15503646887)) (node (lf 35738356228145) (lf 136347495432238) (lf 35738356228145) (lf 35738356228145)) (node (lf 15906726091) (lf 8707601867903835865096) (lf 15906726091) (lf 15906726091)) (node (lf 3391829) (lf 7231916403891613597738) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204363) (lf 3228009) (lf 828759092486406192) (lf 1204363)) (node (lf 12416589961) (lf 8855391997673941401616) (lf 12416589961) (lf 12416589961)) (node (lf 97926681115943859833552900) (lf 100063880069172) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1080994218402152652) (lf 1044909887320457224) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 13624500363) (lf 1080953530968047640) (lf 13624500363) (lf 13624500363)) (node (lf 34637904994343) (lf 900803496679899160) (lf 34637904994343) (lf 34637904994343)) (node (lf 16040714443) (lf 102262903406650) (lf 16040714443) (lf 16040714443)) (node (lf 136355885498580) (lf 882782497342455820) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 12013723795) (lf 107214866972730) (lf 12013723795) (lf 12013723795)) (node (lf 64325524299797) (lf 9150503881753393463326) (lf 64325524299797) (lf 64325524299797)) (node (lf 14564368585) (lf 7822347340931912024140) (lf 14564368585) (lf 14564368585)) (node (lf 140204511772910) (lf 828750302298963988) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 10738679948) (lf 6862900443329807499280) (lf 10738679948) (lf 10738679948)) (node (lf 68723839311931) (lf 9371846803936382615596) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638241445) (lf 950360687853895722) (lf 15638241445) (lf 15638241445)) (node (lf 3506479) (lf 8707628904894762926116) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 828760191998033970) (lf 9463472261)) (node (lf 102815948431499) (lf 9150296712871999160344) (lf 102815948431499) (lf 102815948431499)) (node (lf 8486430125394151096454) (lf 1117002666804314164) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203773485263) (lf 8707502790911056789516) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 13758505101) (lf 1116982328389730334) (lf 13758505101) (lf 13758505101)) (node (lf 35737416622097) (lf 1143997876692549656) (lf 35737416622097) (lf 35737416622097)) (node (lf 1974477) (lf 1116994970491748410) (lf 1974477) (lf 1974477)) (node (lf 16577781943) (lf 87970460172302) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691192343) (lf 136352529055808) (lf 3691192343) (lf 3691192343)) (node (lf 135802505339063) (lf 819749693805674540) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728715) (lf 9371900865823608832078) (lf 1728715) (lf 1728715)) (node (lf 3195139) (lf 801722101559345172) (lf 3195139) (lf 3195139))) (node (node (lf 10805829785) (lf 9371720687753653223440) (lf 10805829785) (lf 10805829785)) (node (lf 35738356211759) (lf 1116987273910353964) (lf 35738356211759) (lf 35738356211759)) (node (lf 16577847527) (lf 130856044576828) (lf 16577847527) (lf 16577847527)) (node (lf 3277117) (lf 882795691481989156) (lf 3277117) (lf 3277117)))) (node (node (node (lf 11208302727) (lf 107212047810576) (lf 1044936275599523896) (lf 11208302727)) (node (lf 33538124898317) (lf 837753097467314200) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560262138234951729288) (lf 139646433460276) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7584194609) (lf 738667308729532428) (lf 7584194609) (lf 7584194609))) (node (node (lf 7600770206283894702214) (lf 102265520603182) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 32439150206995) (lf 86869740470302) (lf 32439150206995) (lf 32439150206995)) (node (lf 119311307415701) (lf 954876376337989696) (lf 119311307415701) (lf 119311307415701)) (node (lf 1121531563521933496) (lf 792711603769704462) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10330573028832560988180) (lf 1117005970372755534) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 66524816023607) (lf 1080958476085526572) (lf 66524816023607) (lf 66524816023607)) (node (lf 876645) (lf 950349690455752712) (lf 876645) (lf 876645)) (node (lf 3408145) (lf 91270203015206) (lf 3408145) (lf 3408145))) (node (node (lf 10773348923200854310916) (lf 1116971880478572560) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 105015911309471) (lf 1080963973643681838) (lf 105015911309471) (lf 105015911309471)) (node (lf 136904835899593) (lf 8781289765007005958152) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375437) (lf 7010555472807673069606) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13490004103) (lf 1116999919636250640) (lf 1071964470836232252) (lf 13490004103)) (node (lf 95119232770189) (lf 9371765728147973521432) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124504285601103884) (lf 900819989354315830) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16846332147) (lf 8781415867995595816972) (lf 16846332147) (lf 16846332147))) (node (node (lf 88520417992845) (lf 10939760692) (lf 88520417992845) (lf 88520417992845)) (node (lf 31339638579221) (lf 8855274911780210950174) (lf 31339638579221) (lf 31339638579221)) (node (lf 2023641) (lf 9150503904843137646664) (lf 2023641) (lf 2023641)) (node (lf 8389615677) (lf 1062927584633257998) (lf 8389615677) (lf 8389615677))) (node (node (lf 3959676955) (lf 5829855753602429288464) (lf 3959676955) (lf 3959676955)) (node (lf 33539064487979) (lf 9150422824656682041388) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990851) (lf 950357387439915022) (lf 1990851) (lf 1990851)) (node (lf 3522847) (lf 1044936279357980728) (lf 3522847) (lf 3522847))) (node (node (lf 11879637157) (lf 1080943082922835984) (lf 11879637157) (lf 11879637157)) (node (lf 4362575929) (lf 109959484866606) (lf 4362575929) (lf 4362575929)) (node (lf 16040943787) (lf 765686707470549000) (lf 16040943787) (lf 16040943787)) (node (lf 3539285) (lf 9002803834970951778346) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p28147 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e3c5c687351721473e36e868b06aa45c40948b56a39b069c29c8496a397006409c51c9827e0cca8b6c6bb22d946ee09491ba816702cc01451c786320c847d951c5827e45c2422c6b10e562e4a3e5c7cb1089470e21987f1088e1f663ec87e0a38345cc22251bf8aae04f40d447f78eda058a3edc83b0fb51df63be87f7080920de3e184048f5320dc3d451bd8fd21f5a26dc4cb09b546ee3489170a37310cc22451b78fd21d728dac6b10dc11d0e005880f0e85204609e815e8ffb1f743b747cb90221ff23b2c7cb0ec946ce0ad910f8eda1d823f4c8470fd105960ea910e82b70594277815aa3631db43e345d58d66175436e51af8d621c821a6c4610a950d2e1a5850b069946b6265868d09b946ae25380e2a1d3133487447b386620e0c3d987bb90821eea8d4c4cb082613628d3c03f018d1ec642387b0a34b14a42ad51a388662006423880109f1468635b86bb0b05212642487ef90661fba8cfc07502c54286354835b2141428e1f190a2a33b028c07b519b89a2152a8ccc07502b91dfe3e5877ea32f1de419887b590761ed23b6c83b0ed9465635986af0b05464e37986f10b05464626886f10d11463e37a83e30e4d139e26684e689c71334271518d838e156a8c5d0a702bd462609e9176a2d710dc28645dd8bba45aa8c3c5c7230b0d54372518380ea111a8c0c2dd209118ee31c863b0b0545fe0e290be8eeb0d8c3ba51718a2a132c8b847f790221f223bac4cb0a2a04f4094815f0ed21dac42388410eea1fdc0d4853309b945f60b1831102b945ee1ef814d214545661f09158a2f305fc376855702820b741e683830f7621043bb81a8825f04cc0978028a2ef155c1dd817f035145d622591738fee1f6642087d88ff320ec3fc517189ba057c8b7c7f710821daa8b6c5b70e3d45ae35885d50b061bcc31c871ea2d3034407c5167899a1a648588582a2cb20443be51638eea211c3e151618a421b820efc03d03bd457e28f84e4a2bb0da428d81628c53024c314478d80f21e3441e874ca2b717fc32251598dea455e35e8720a2ab162436385ca824315e42be812105ed1dc64088770a2a7093c31051518e26195431a514f8bf2024c141824aa26f0cb42da9136a23316f488c514d8d9a172a8a5c6cd229319542e55147813a152a8a2c5b7045943be2e185ff21de07f28a1c5f9048d20ae0eb882aa28317c4158808d04710bc60eb82f0a27f124c07047998cb633ca3c2c059055607243c281f10aba15840ee913322751e160e4878d0f1e20f441f87810f3207742af913a87670ecc3c2513d80c614323dfc82f0f7d44ee04682ab04710ec638383b0a2731ad429585e70dc544de0e482b503dd44d604c8248a2671e5c3c0513183ae1a0417a512f83ae1a1c17a47d3901e1f4a896c5990c3d44ae8858780a25315ac2bc8626890f121c2a551278b361a72892c5b90b05447e328911e902719444095123811602ba890c40709ae107288fc5ed0c254476327861ea167164484a41db8392076a40fc58d21291b9e02790b28dbf1b7c27f86e68f4b1e9441b881ea23717cc310418f8322063c014511980ca07f23aac83f0ea9445e3cd879121c11cf639e800aa22b0a94167511383960cac174473f8e7e002a888c5a50c41443e2fc8248a21b16c484cc6570b952096300854a85a7440c169442f8816123c21747a783a242623b9c83d0f4d1d2e3a58772902717b42d886130aca209441e8812906b102c2174741905e20d21d9c7410f7a0eca415c11d21cd1d1e3a3882aa21720f43c647918e821e4240cc5650e8e2062884c61f220f17d42fb854aa20b0b3c881c78d107a1e82880c40f0a9507ee2c1802903f6160c01486bf029e0d4a0f4c1d10b521a040f4801105e943fe340869ca1fb1e3c87dc83f0f3143e60c48394a1ef07440f450f582120372879c40b00a216ac21550f1881601442d5842c8f2f20f43cb50ef802e0922876c50106a543ae85781a08eb3203c3ac50e98a3e139a3e8c757106e1f42873c68105ed20a641490e5906e1e12871c603013e092a314c5ff0491189631285690c5143860e68059055607c286fc5710c3d43763ae90db908e1dd286cc7350e5e1cec67d50d78b3a17a2072ccf1212633ca071c0e3002e039286ac7371451434e5988a2701a23502868cccb0e6a333a848c7371a29423e8479090a1271cd4394873719e9423e8498653211d42468499090a19f277c5388075187d433602b85b303e1424e32d86552125432e0c390c9813e152a863c6810b361a6a862c4fb0a951f7641987dca1870b2c15f8a64a183133428e850ca17f149c2ad50bd830606da85dc5ff0c8d36c66d8850ca173180412450b7873242d637c86f70b0542ce20584e10b4e10ba51dc0cf147542c62fe85fb0a9528ee51a80d3147542be0c28187005114b629681788ba721043fb45d18ba615742e847f188c611e238cc50d0e32152a3a4c7490fe142b637a868705ed192e2ff824c8c93192c2b88648a157155c28d813d06d206b4854c163214f1dd4423876887271af41f6417b848a09240c486010c06152a0bac17b0a0205d21c8c3930a920e42852c59b0bd1428e0c681b8a1430b74198509f830606e260ed09f183a31d41ac8c36a13f2a5453d835714e130761b1835d1839427604880950a95426e2be8569213301340f45097823a0bd284ac1c903bd) (q (ReplayFast.packedGroup 6 0x6b292ad1930e3d494e0bf925187a206aa927c04921ed49362ed85e30b05492e2d092498be6160a923c00f017243aa8e8c0d123a21262922c5e70dc9490e06880f4a48303440d34b8d82fe2e3291fc7d50f1510ee21d85290ab6071421d46418c8218fc2c1523d8b4610aa919c71f0e4218ac1da9233093548ee06891f0a47313648f2847ea46f15343f891e509b148d63768806a4671fcc3bf81aaa40348040d35231a1b606aa917c59b214a48b62b9869ca457169c213522988d21242913c67f0d3948962318806a4471abc2745221809610a290fc5a7085944ee219913aa43b1ac429785e506ea1b9290dd0af033920c62198830a4331ac437252178d621c7a90ac5e10b05484e2d58834a40313d424b51df879a05fc8eb51d18a72069a8bac5f30c4545462f286de9723104c2a6917509b52e361ea91be9717012c21549b38d0e425a21dc43b1366143c2ad49b393662e2c21d8b858a3a156a5abc13d01a20574563c76d23f5293604780c693672e4421d91d1136629342a78b8d170a2d5c0948693170e45443fd813d23be1d8c56380c901ea060c051819e970b47444d98a4d00ea130c5c24b8d97222e349099200a3fb10cc06891fd23f545468a884dca42710ec85f51fd8fb611228e7c12922a22e1a5c4c5250ab52e1e2a781290d26137221dcb91149a473c5c2851923a226cc03a843b170e2e2c2ac84b503822e24563843301a204f48fd87db0eda111c0ae8b93882204942384b8f89ea058a5c3c54f17262e3c3468a4d239e2e1428c843b23a226cc25f84b503822e1c5c48ac7082610cc068813d09b21fe48fd4b938a9e10ec2f284cb149a473c5c2851923a226cc2ac84b503822e4c5c48ac70d4e154c21980d1027a47f2908c545092147e60fb86bf0b89473e261843a9c571ad43724b93949a473c372813f23f110ee5c68b91087648025bac05b010920c606888308877070421d4b6587c6211637a8720887729348e889b316ca2e1403a8b910ab22e34563813d108a2e242578b870c4a182c2a8872b17261ac47158b8b099a2d5c8f18b750746388442080850876017428651e383121bd48f14e2b970e29345c2851923a226cc03a855909aa104c8e785c70bc247fc213868b1c5608943704845949a04f45b28b850a3247444d98075172215645c6843301a247ec42287db0eda11248c3816296cb2e445c692010382179c2598b8909722e1c2318b910aa22e3430586250ab247444d98a4d158e04f406888450dca1b748e7837117161a5c5b2872b17261bd49074b6596ae2d945c88b7505e60b741d1904aa41f1c8438f83b50c5606b424c920d8fde1dea8b5c06322d5473e52691cf0dc9482e0949170a41345bc0ad5207a13a031a27cc4f90fba1122407c80f103948161c7854aa407010404252018e6a2e3a8ffc44b22e613628fec74523f71de43f68830a3f30dc45b251f789ea111a8fac03f018e005c04244a9a16212a420751f3827e0d840b151f18866125a8f7c809103947b60228428a3d71684310483d829e20f28f4c8490929479e20984db08ee47963f287faa3c71c7c24f854aa383153420991c109b547468f084c723a11f6622287d908ed4786293918c828f051c014511f8a56179c88f845ea3bf04ec09e90bd158d47762d3842a8d4b18c424d469f8d4a15ac34f51db88c6125a8e6c539092d471e0a381228e8742c432345658e8615928b3c59d085545468b7815ca28701442d590f6a277118c24a511f8a121b8a877d16f09b5211e241854a908301040228470907f0184286483d829200a241dc477092a1fa43ef48338d2e459a418c553239905ee0ea817a8eeb155c3ba482f8b624542416c31f238d077e2cb81de904f161c88f482383aa450a40bc1cb227520560ea90ee8357155c0d541ed839607b2175c1cf05d50ba60e782e885cf073c17341f1839607c20f7c1cb03dd08e60e68238846b073411a423b839a08ea11bc1cd046d08f60e6823c8837101c20d441d880e107220fc407083d07760e481dc83c707240f144978aa6125a26ec4cb09b9136626584d8835f155c0d741a78aae069a0d6c55703591c562aa8714893b154c24e449b8aa6126a24ac553092912662a9849883c307240f04809907e202239fc83f0e7d1f3e41f87ce8f0720fc3c1480f907e209a3f2c8330fc91d8e41987628e8b20ec3a24805908220123f0c8410fc11eb642087ac900f211c40347c18f8220c2406c7c110451f563e087d48eb7203c3ad4751901e1d423dcc82f0f711d9e41787668e7b20f439e480b907a20b22b2c8170ac9202640a85648a7b203429e4807901214f2402c80b0a7913e640284f89007201c27c4745900613e2005c745001547662d981f3839607ca8ebc1410353155c0d451d5803e0bda8e9c681023e0cdc17a515f899a457a88cc1d3223145060e69140a26b075489a513986e244e2314c1d50c51439e0eb90e6a173170c85d50ad83aa42e2344c1d72159192e0ea864a884f102c213442d881610b2274c4d10d11048e269812283fb074c0fe424583aa0912272c4cd09d111c626684e4881f103c2384429881610a2215c40b085510fe206843e849b0754126424783aa091a125c1d5049509260ea824885ef075c17b42f983ae0be217ac1d705e90bce0eb82f2a12f075c84b51918d6e46428a7c1d5229d438e0ea90e2a3a3) (ReplayFast.packedGroup 6 0x103620684cf0a19148e00f84d3255104d6970852323ba04d29b8ce9109ae3912236c18708da02829b7c1d703a60d429b6c50509a20bdc1a8536ba04a40b426b8f3895f70eec57d5369899615344024b918b922e4291ac17f24694d9e46188c5005104d609a84e6a2f315a48bc53658d7a1adc17a52818a9a4a020a5c14b023600a257dc3b7077a2bea30ac2750c2945c63499170a6c7026412251cf8a2a473a5c8c5111721470628891c08d9f146c36746238bf2188a97ec31925f94a8612892a0a4b3050492c5295a52a0f3e38783cea3e7146c8f953458b4e4d128dac52723692e1e28a8b8683bf07240ef53618a3a11c29afc1c5234906fe0c181bf0339201e35d86b7232618ec39144a9a1b6155c376917702fe13cc403409b813612a241dc46310751b3e35483610d9d01be03a806ea6ab102c2bf856d26a94d768308e9508ea41729add35b26ba0c4c18e8fb6a6bb418484483171f854d6e8388fd7061e42229acc19725a94d5e28e84e2a6ab1a7427153538c6218b4476535183b24b5413981b0a69f0e242a5534da5c60a3a970c52325c1413629084708a5f14bc267840d0d6a0514286462384fa188a822c1890a953ee60a8850c9f5f3ebc8228fb90606418a822c2fd05f63f127d7cfaf208a0c3c826534b925e104c49b534986d24b1a9a3d2ed0c3e17d438f534589c210b290ac5d92429496e29386b124b54d0e9a18b47019e26d29a1c0d501a226aa9a0c09924e14cfe0068017018d10be02585a3085d4cf60698b268507024c141533b83ae07541cc44e989d2160a99cc6050b0543360e590cca66f4acc2e5533581260912999c10901c54cc60bf91be8f7b1e243a880768f531d443c442e98f7a1ea4174532f961a104c58349f593520eec4fa5319a6322c52996c3d518c14cae3168c06a6530f74650532797e203444e3532581d6029a991c0eb00aa01da990c657059d4c7e895930e8d2b165433d8694a63b0f241e183bd15e54c6e02b930aa6330f346505317865a07ba98ac05703e54c4e89581dca56b163432b85b1256a0772988c6570b621732987c059056e4c2a986c5b503e5184e2f686530e0e184a985c5b503e14c2630c8582a60f023c06f53058132192a981c5cd260320343ca52ff806a076a97ec311062a3f1a3e8c03708361f4405452fb8062425297cc5f904fa44d230ac59125e620a430a52f78b62163495a92f2a5eb17cc2e18663094e191a979c03521294bc622b90f2a5df15742b086149e7b4bbc79e831b1f4d4bbe18283031e514bb62f9861ea5d711642ce8045085948e62889238a5d316642d086dc9027161c40952e7818a0682972ce851f4209d481452e3848e09340498296a5c304d423852df888217a296ec19908e14b5e7d282711d214b5696b92d51cea097472f52d584c64b5296bcea31f86096c80641b18362097c1388f9e836339f412c8e64812f06c404b80dc91974b5c46552db8d9a3a5296cd2d907020dec80552d9a0ea0dfc80952d7919e0b7446952d584ea3e6a969c5ff048d4b4675386c71d41036e39187250d76464a06cc0db01b200a2967c04d00a211c2966c5690c8d4b2e0c481a08a6b1dec3f787790aae14d2964c51b0b9201d40b187fd089514d606884330e8a14d424b52c78a36057a962c189033d4b0e2d0869ca5830bcc34386850e414afe34e85a708e14af60918028a577011c0258470a3d318cc219846323d21c524d9c39713660e4295cd1a10e494a160249284a56f023c07052b58b9a4ace406878aa38f06340dd51798af21a8205dc3a322f102ce05d80b2a14348fc20d418b8316471a3dbc3cd028242840bf87b722ca06ba958c18303394abe2e68079255b1d4441052ab88c612628efd0a1254e477a8b8c12922e12b8e09f813d15c5051e0a581469e830c0c7a051a38aa6468a222c7db0d8e111227cc553086613e2850c141214149b6094926ca5530614207854aa54f45943db52a581aa49be93781aea47315342099238a1430f3485051718a9e45c2760c0ef1d81462e0a0918b23ad4a36219928c8eaf43943ab529fa53e4a9c9528ff304e239ba953c25104ce099473a52a584b2096c742529fa53e3e8472d825f1f314a7e94f8e5904d63e6a951c25104d2099480652a184b20974814529f84aa094c72f529d8236054294dd02d1d22097c7ff51cb801a472a94cc04d252f16a487b5295a52a0f741e98af2a52b2b541ea8bda879f4a541e783db15ad4a561eb83cb07b22c12949c00f003e04e2948c13d231646fa947c04f1069479e2a684632382196c8f3528d80ea2d5a26ec54d09b9116e22d844f0a1916e62dd85b90a194a2e2d486a0a513153423e91e509b90ece1d981dca50b169494252878a9a45c2942c28b21ed4a0e09f815ea503104c26d527f8d0a425a93ec681212d49ee1ca90ad072149b62a7926ca4f3104c91b4283850605928afc0470271108e211813722bd49de06a920ea4db04fc349926ca4eb003c04252738a22479a40cc099005101be16180f880172064037800aa4e317fc12451118bf24442937d20d093549b61ac9170a4d7169c350517d82ba45f40b182ff070549a6094835902bd499e0498248a4cb0f7492b526388664986069849a972f2e6431e8b96a4bf0b0c06780f8a4bb16dc8c9525b8e421c948da86e50de61bc42db859b0b0549661eb9257819e))) (q (q (ReplayFast.packedGroup 6 0x5294746827125c95296139827504d23a12a40d4a52902396c13b92e4a90309b4a4054a59f4639941358fc294d729ac60e54a38c02091a424c7e921b64802393c4cd09a21a8a38ac6bd0e4d14ee8ac86bd049a180438f44f7835a06ac27a84f70a7214ec24e88490e29427e0e0909ea9431bd438f549f82521072a4ec02d0b0e11d4a4dc443083508d604682349e8f0e143254f4585024e6a794cf451e8e0c7479454998e5a10ea301c6030491525e39a8b4a8bbf05fc1dd81aa86e7051435a837286af0d5c202437386e64dba2ebc5df0bae464aa4ac3d50776339a953c7e921b64a9a8e8c0d121b61fa48e683b50e4a18ac8e8531d80c64a7257dd31d15f5026e2a3809aa503144494053bd8c064ef28ffc51123fd524e376870ca9231a04351548f81a2033c6024be187820f145f041a781a2069c24c548d8dea485aa45c18925cd52260d0848b08e1521e2f286e4a90b16a4351548386e21b8aa40c26f1cbd51fe35986e4a8fb04749da547b8b421a8aa3cc6f70df2485485a86b30dc507ee17781faa8ef134c26882f4a8eb0f141e48bd8a8e71ac42f286dca8df0354a3751cd8fd2436c06881ad035613d48e65471827a06b29fec2bf13d10d6e9fe8a6d06b629da360c5bf0d8150260679408a81f0124a07546f878a06b2a36c3d118c151ae1e282bf019e3b82a34c61108f9519e23480a097cf0b2c15f8be6a203133c8805465858a03daa31d0af0a9551862e08646a8bf42248088257205951761d08c9ea69304f49a4545b81aa286aa2cc547032a1242a2bc50900d551563e7881ca54f03448e8d1d109ea126a8ddc17f2375466e2c190b52335494619892a7035948060689200a377033c92842ed86ce46ea091c2ed0245514e1ed9290900f201c390533b83124ceaa28c25d1ecd4d160279344a89f07d403546918d221dd2a16c3c1285951363e08794a8970aac783544982820f040d6531d87924c7295ac2652569511e0eb81d5072151162198446a887168c2d084e2834f1fcc3bf81a6a4df10cc06a926ea8830f445fd543f87ba2fbaa1ec5710c4149be1e8863124dd1a9621986a4a15304f485481a6a27b019c89e543b80b600a2158c13d028229f211ec2b1047950e601881e0a86f50dc15f82c1145150de4e782cb181d50d62459220a867437407c5431980e03444e7542f857e03e2a16c3c517b550ae84e840ea853019406e54138826504c89d5427a18626041608990a35b153c8d65425a396480aa11c3692521508616082bf13b9507e062819e97c70f141e08be2a46348c43e1541d827a45c2a0dc4a30a194fde20893f6a8330b2c4e147c98e921f22535c35f06ca0da4535541788664dda996c3db2659504e9f19412a82b104ca09c5130a9a1362a08d40d0a954dde068846326ed503e13f9398a7df168c2134a63819e034453147e7814a1f9c9f75377a6ee06b2a06c6f5270a0e5ca05c603081d502615f80f6a80f458c0d644f381a2118c2a8855702fe0eec37681ab27d61ddc2798804a80b0b0c530523b88c648eaa01c5050e3d4dfe0e3937ea8030cdc28653ff8a3a139a3f3c0f70eca1f9a9fec36706c230629fdc75d01ed4fe62089360a7ef04949b053f58a3a4aec9e253f3816e20f29f8c6e90e454fbe052860f08f94fae2ab93eaa7db1af438f53eb88c603449bc81a709e220143bb50c9a19205ea9f4c5990bd11e3686680570f19475e90692aaa32f151c0d0518b827a462c8eb8305232d4f9e32593bd27cb061c2a553e38fde1fea9f0c549034148b62b3922ca7bf419418d8fba9e7b3cf47d9903f06123d1286fc56721bd15b62b685750bd14f76800812ea7b7003406353d9811e4f5e02d80dc86970d4c1a586b905ed484e0289212a7ab10a4910804f03454f4e2fc824ca7a3198c38f53cfa21e03e29e6c5a10c454f2e026939aa793023c06e53c7823a0bda9e2c51d2787139c8ee9360a783115c420842a832f065c2a553bf8c1e0b240528e8ca77b027c12645318bf2092a23fc1d103aa0a320fdc1d705da07ea23dc47b0a6211fa8b3c45522cd4eee2d587a6a35b144c8d653b983121bd41cb53b78bf2187a9dac04d02714ece33f86faa76310dc03f845ea75f15a42bc869ca75b034424b53aba73e4b0a7c0cf811e4605646f453a984f64e629d3c5a7009620d29cad39f27294e9609e924086870d141a1850ca7471af439253a1851218929cfc56b0af2187a9cec463241d48d62ab9234a737169487b53998126031a9cbc23f072d43a63b6816083ef07dc11744e5a1d213929cac5a10d354afe95f84e6a7271a3491c40f38ec603ca9c8c0d1241d4e3e2d5924ea6630f44998538d82521a4426e46178c2e160a876c4ff21d94e2e30880a508f9495e09e92568297060c84f81bb011e052a9c4c909121600a29c3c5a90d394e1637a90c9072d139687984e4a707033c0d5538186c20d9c60d537f831202f40cf531d87820eec6344afba63a2bec582537d8c624aaa9bdc00d001e03729bcc46301a2069c9bbd20d092d46ee2a691baa6eb04c409b8028a6e70e6c1cf839d16c145761dd813d2662429c8ae52e195a22ebc06889bea2bf06748af819ea5533e8c9508ffa8d1f4aa4347868d18654aa661c869119d9415677f8ecd04b23b72800c187016e067a1bec37d202a41541bf907686fb0df4806837b20010df61c0837d2095) (ReplayFast.packedGroup 6 0x98c7b34f7f9efe3e0c3668f949eff1b243638f7e8ba351542e852458882021291fc68705ed4816902826f04c63d8a902cf6d04aa3dd2726ce4d1cae095c72551b18e6e34e2646c075285d322e8d8840492130eec0bf8908826b04d42144c898a561ad41b8924480e748fc0ef400b80e6002a0cdd203010a00fc0cd4c6398c64a02643c07501e913be92f80cf0eba1d8486d87db09de06b2641c433093531ee231938a98e7118c9f14c638fea1fa489d4c1b876a2f7e358884497b70e349024af78a2e1a3493c4a7994f24374a044a79878a4e0a4f4c40522c64622485c075233e100c07c490986c604a494845fd991631cc2fe8737191117f663985fd18360ea41ba8a7906aa321ca3189e91906318c3968c8d03821bd43588af70e422f6c5ef813d076a033ca0384048bfb321ca3189e918e6242448585fd14f21cb439b8c8d19120704358925b0a4e2bdc1da8bdf0dca04f406785e7035a31ec3bd80750ec650ba2fec1c5190d103e2fe840e9907320c60d5463838e321e6398737217e3222641cc730e6e32249af852714f221cc8c6836315ee27a40bf83bb027a46fc3bc876d233e31ec25c84b3190613cc64354618b3a1b72a1ec5670b6e1a8c36e54398a0221caa16c4a70c914ff62c5949aa7bf063437a83e3072d00162da85f1055a001240bd10b0f2e43842b08816a72f402c7f482ab1df94c060f893010b953c3e1e4813d26ed377e7898f0f0886377a296c0830a594d0e146843aa6670ed44228af2a54b0e7c1d58b7ea5430e7c1cd8c5aa3ff47fc577839f15c947fe1cd83a9160517be2f79116815f1d5c057517789a20bda842c2c317f140fe0c4941e9f4f303415f8a2697b74ff4a314b5192e21cdc4b64b4d831206725a4c55127152bce5a48b4d15e60ee456a4b4d876e0efc56b47d188861f425a5c183116622c48574b49877650b25a3d42b0a952d161318f989687159ca1e468f8d1e33dc6758693186d2d062ca9438879b2f9456c83cd17b929161c082a9065e2f6a512c50d216251824d5c9ab144a291259fc63d242d28960e28a24967b12d416c4ac183120e2c86449ab944a2d145a6843b038e0704560813d13562cfc5a78b3d0e5a49b405d8b5116922d0435886f5099a06242a591e308c22d1c9a1920e93572d3c21d8b3d06c628940e08ac1027a071c4d5949916a245645a091770e721de45a5876d0986467c5a14fa1824a3ca628c9282968b10ec39b8b4e944b3ca425f8a25170a2d245a28f2909862d0c5a7868d282a1fec3ee8b8516922d1479484c31686104c8d28a450a2a12d42638b47135601d4a224f29969e42fca4b8b4c944b42fc5a64a23a2b2528c969871e9443288495192a11fe528867d08fc304ae3e6a50fc0b9033d27f636689fc905b3ca441693de942f0c747d34a0f860e411a180ca0f06020c5c7d44a0f9f660c2c81f49fd8d9242124f8c029031e4e5a4f3c41323fd177633385dc939306d499949a3805e162422184d7083a51542e7480380624c54895909489f310cc28d84f910061b343a5919e8297011c0a544f188664a9224ec49d13f912a62939486893b537c4d1855713ce05fc51186ed0e5a1cdc39c8a251442287c25484bf0c5618f450789c9142e154406a84630bbe1ddc3bd88050fde13c424e49e7944653744f88a2329c21bd451194df13461ac4a5091591392279c0a08739143e12fc31e8a0f142e03549ce54df90ea537c51054e18e6e2882a6fc737144553763968a24a9b70f94a6b48758a4e21ce0e0855a89531ac443a887329421774a648a2313e20ed41cf94db0a4e42fc25a84bf2432285c507835508c6154420287c3095207044d154db90e621d42ee82bb0cea1ac490b86f10a4e1b7497486a28bbb17743789216a9b315cc35154d7829a427aa6ac13f06c2057a0b3c167023604e2a69c4330a3204f42ab87690e96436c3f491bf227614dc3888802a9a3149c35886dca99f21049e254cd82520d6490454cb8b321b7a88bd117102d53263588724a673133c268853f0a824ce278fcf1f1e423e2c18c8f7a9e3f532478f83131e495326188831f1f05531e22a84268c2700e418d8612a63f002409546138b22184a414c5ef0475184e13986131052078a827d31f03c13ec625584c89e873ec482792d5063a0c0c7a14fb1a98e3ec47e3830d1f513ec6182831f1f61531e7938f2b060e3cba96ad04f1e7e0c2c7a8504f86420c6c184904e83634b540d8827704c239627a5d4c7007200f47a554c79e5600ec7df47a980661ea403c54c58b1a07823cec7950f3a00160f8800504714a0e1ae9282a9870354a60c1410359467e28c919ea7c74a049f18496a97f016c95b54bd88e6135420993d51bcd4fee06892a727f548269049280a97704a49048b86a97310d422f54b78b4e2e2a368c59b0da21a72a5ac019003e03823d4c7a903bd52ce04c824ca963122414954af8d020bcaa56c1c71709052e0cc814aa957015401680eb00f1527e2c590cd08361f3c3c754818b2e1e0c3e7949f03c1518ea0c8bdea5cb4b94a4054118dea5042277c4ef09ea11220abc51909ea055c2245047a8c63ec4827830f208d518ea318fc705fa4192a31c2fb06063eea0bac17502f204cc283814328c552a61b19170a94f1a8c826869c8157022405554a580b20a840f841bb830606ea972d4a525ca09941338ea2a5cb)) (q (ReplayFast.packedGroup 6 0x1be86e806e946718ac31e8bad24c62d3a222c4450fd9279e01993fc937f00740138151081926de03a843301a603e48db849a936b1ac429585d70dc926c635185210bb21b924d7c363297526b61eb94c292131ac4a64925d0e4123567ee8edf05563fca469c413238523460bf9290919f010409c48cd809e10a23d9c12924111bbe1ed86ab027e1bbc16e87b2919715344f347c9a4621012348d16f02c10dbe5d6873717550d361a6869106e210ec3e3836f29ae214a1b7c69108760dc41b784f191961cb43988bbe86df0d34348836f06e210ec9d191590c5618f44d583c5098613c452b8bbf173604f495285191b721f22278c3c50e6e29645c08bad173a04f40bf84f087cb296c09e843b173e069425f918d096a26fc42a92e107f60f92348d35f0d21232e5e087371785214e5668737159d1f1e3e38bbb0e762efa3e3c7370e722ee21dbc3b723011a461bb8527069a0d544398853119e1a445618a33159249b4567469186aa0d341bb843b0a4e21cc8c68853119e0f040a088cd1196234ca6492c10c561a4439c88d50f8e02ec46847c788761ce41aa8a4716be26b426184bf096a26ac3e38b5c91ab0ea49b98b5491a7296c5b18bb71706145448448cb8a4e46344398bdf11962f0a466c52710e6233c396873314b22eec46684b5175923465bd89b116fa292c26184bf16ee2de403a94cc919f2d4c5248b6d158a04f48b88b7090a7149c8c6843b10e6214c4658b710a4e21cc8c688cb119e2eec3998bc2919f149c43984b514b22f0c5678bad119b0f0c729485590aa26fa465c7390e5a2ef45b98a5b15a226fc26184bf096a04fc1e08855973e2e9ca0b8bae90a710eca6486b1108a1c8496086f10d221ce442a88d1119e214c2fe4855887621549b983b72092232c16e88cd10a62d7a42ac8d511a62df4429d4730d3218ea348cb71159e2d845c083c10d211f265df872d17821ce45dc834d06aa131c26184b513762e6c5d5919f0aa610cc3b488010fd21a9c392862b24c226aa3d9c17f0f651a469b9918089f3154c03a84f887cb01d49e7919e869b0d341f2935f06ed0f9621d834d06de1f2439b873b0e6229641da86910a3a2eec1f2813d10a51a465da843b16c20ed434883e597860f9456747c988762efc39c872d17722f0425a84c7097e0f841f28bab13762e8c5bf84f315990d364d5835506e20dd4293834d10e60fba1a6c52714a210ec1da834d16c22d4c39c8b5f097e2d6c09f8873098e12d42618ac3135a2d74a0b8b58869b149c52883b50f922dc409f90bf069a214e25f8ba510e6131c25a84c3159e26f45d6941717390d3621d8b71027e1ac42938bbb0582214c5d68873038e0f9c56780e305b21bd40c480d5241e35f41a648538a4e04fc25984b7173a26f48cf876921b6496472b47c98d62149c528843b076a1ce41d487c90bfa04fc4298ba9096612dc5cc8c8b1371214e2fe813f0876214c25c84c1173226e403a919f057e034c9e748538bfa04fc5d0846310e60f9c56586f524ed1f2621d87390a4e2944a3989b5097e10ec1d483b50986131c5cb862b0f9204fc3e389b710aa214c34c86970c751f1e15f80d3080a1f0c3e387e90eda4aac8cf8b948f9326bc5b48b67057e44ec3e48404972f1ac42938b96936b149c21d83a90d620ed44da8b97a9422dae43983e6936b18f45b5813f0986131c5cb89b51917467c15f8c8a94a310ec52c87390e5a295452d8a51096a294a528c527097e29443588a4908c621cc1f38a330dea03540a0920e8f67462c3d94e5790e62b3a729c733177612fc5d2813f0e662eec26384c3137a2e74a69919e936f26bc4db926d135900ae30394510056526a725c48b22cd04062d9805905564c02015c10100560984303824f1c964e3c7c24e4f82b200bc03d4e4d885247749ff4e49822637a612782d88fab093c72447cd8d861a7a2c7c32705e904062c7802b04ae0984a288607049e526c7258f710092084c10a821703fe3dec6f28f871ebe00cc22180570b66372c1558ebf011e0404063847327fa1f343e987d5221620843a993150b9e0d8403d4dcb8b66110c019858f293e43343079302805751447a9802b1eca3d9c13682131ec500aea288f530c0e00aca288f531ece09b47b182171ed637a410a8dcb06aa3dbc88f83130e161b2c62d403b807644826f4d4511ea6378e12791429b9751447a9824f1b96450c7b44dcb8c0e51447a98dcb1bd2084c10b8f6b1ece378c2218f6500563dbc18986cb0dbe30fa724c59f249d372e6e58de99ec609b47b34dcba8a208547a9413588ae04d4042402b849e4a642d49297249e00ac02880431b9648146f4821703fe084c7248f6d1e463e449c18f931f023d840e6808b080e16cc02b807b0e9a442c39e931502320c9c0f48f789c93098c78e8f691ed63d947ae8443293a056402b8e418faa1d4c03d4dcb9c82393472b8e531b96085c0ff82130b1e39547248e4f088616cc02b815900f61d3c3a987cf101a106c30785cc9c973e0c7288e4b04c2395aa4dcf531eb209847ab545184e65142a40c81d104252043a8807aa92f16cc9804de99bd2098c6f145098a121b72a31c6dd0d6a1abc17a5407a80e3d4c1388f66a80f097c12d8f56a7c715e435152ad8b9e4ab403d538b84261b7a9c1cf9308863e427cacf6b04be3e1a7c1cf831eda097c7c44f8384ee) (ReplayFast.packedGroup 6 0x104c4ad487f8866256443f888f1181228e4518737114d25f6398873712f925360d7894d0ada1cdc4a848ab8a4a21ca44dc9470e52250a2b6c89b10da15b4263893a8adb226c43681af0816193c45584c50ada24ac0e394ad09824d2c7c74a17a6c24a649ab496782fe49ba455c89b10da06bc49f85c9098a24aa44dc1af113624ec455893e926714749aa48ab8e6a250a44ed35f1131226e44d84bf125d226e20684c3125610cc9af889912861bb40748015004600742a8889b111e22cc43981c10a0203840db488f82fe223a44dc17d09362d2a447c13d26f12236453807512a113ae0bf93a483630d349a881b0892f411c24b8a170601125e8238313060106be9af81af092e21d44594497835e103424b894302fe2264376855109364784436449b827a4faa24bc17f035e103424d80d1125e12fc44c893b027a49043bd87ef0ec612e424b449b925e13044364497925610cc03a849b0cb203e20d7c4eb035e4d7c45341af8a4e21d444684eb081a4d7c0d789bf0d621cb445541af82fe0eec499813b0e72228425f84c3113a226c44784630866035424b920d035d258e2a884cb0826144491a895f8fbe1fd423b870109b1252639c88a692171ccc39c897c911b13ac9af888c89d721d4275486f81c242f242fc7dd288913ae206895f12c61ce427588c9117a1ac40a98527137226fa275c963081a46243bd87630ef21db43bb817f0dda1ce42a98527231a217c231936909d5217e42f890b10de255c261894890df12fc25c894a90bf21bc25f887889d746243bb817f07761bb42a9840b08c615442798805093a13ac9b0885f024a0d8c9484963918a46243bd87630ef21db4206895f02a6149c8c6897d110a1ac448589bf191225424afc72d118a46243bc877b0eda1d8c39687330a4e46344b8872d09862544442890b827a0344485495d83124402499c6b515991036499840d12ce1cb44b1440d926610344af873712c510369af8933004e007429386b1081a21cc0a889630e7226e44ae4acd8a4e1032565c5410a192b262fc9134958f03446044ac58caa3c42561ca2b166a03446a24a5b99ce18c45fd4a59877632f242ac13d10a9295e74d86cd1d61185e30d861694ab0c5c5a04a538b525242528c1b527ad293e7ca8e548d23144434892809497023c9ed92b6948f10cc2098463288a46f424b4a33a4f609242bc82f48f6701d43d949bd8a96121490349b98d6a0dc425448dd8d6a17941b886e491b7104c8c148d78a42139a2aac0750a2e04f48fe86cd11b10dbe3639236869b0d3443a836e87cb1aac1ec91e8869b0dbc1a683e529322b3a1a6c3e511b60d3425f843b0e5a2e921a6c3e511b6235c9af83e50aaa149c1a68a55174204f425c84af17322ea42608519086626e403a80d123fa47ec2e386e50d4e1d1629a87450a6e490246dc8dd11b60f9421d872d098e26f24ddc5370e8923761f2843b0e5a1ccc5dd48db91b60f9421d872d0e6623745d684b517751ece1b187b291bb0f9421d87330e5a1f1c46e49ab86c604a440848dd9776130c5ce48db87ca236c261843b0e664d7c52a48db91b64d7c52748db91b60f949af8a53087612d43998a5491b748ec3f9877f087603441f283c909ee18cc4d548d78e6610ea465c5192331214e28c928c89e31fc48e687de86df0dbc278843a8f8f10cc787436f8e1e0f9421d87c706de131c46d436f86de1c3c1f2843b0f8e130c46e885326be07044dd84bf11ad0dbe38783e508761f1c26188cb135612d41b780d30c562e6c219849b0fe61d949af8c8d1375237621d870f07ca1f1c261843b0e1e0f943e388cb135612d41b780d30c56237439b8b9d14661fcc3bf944923762dc48ac8b8091bb034c5cd843309361fcc3bf944923762dbc8ac8b7e91971c3c1f2843b0f8e130c25a836f098e12fc46d88dd148e15644658737173a4d7c4dd836911b2395a465c70f07ca232c38783e508761f1c25a836f09862e6c219851900ea292c2088413176611c40928b5710e6214a525c0750a321c3c1f2843b0f8e12d41b78433088e1f5c3f4923b0382214a523c70f07ca10ec3e384b506de12fc46e8463098e236c2618b85234a156c27f85010a1e52844dd88d7177e2ecc5cd8b7f082610cc03a84f3088e214c3eb90bd0fd2032424b48d7970a237421d834d0e6e0da446b49bb88761c3c1f28a570e6e296246bc8d7176a104c5ce48dd88761c3c1f28ba30e6e2e9246dc43b0e1e0f944dd8737137923660688433027a2b1c8cf48d79efa48ac213859d1efd01be09e80cf00de06ba465d35f14ad215628c807523f90f961f2843b0a4e21cc42a88cb159e1ce456548cb869a46d429386b10dca166c2e3843b26be463442a88d711b612cc465873911ba29644de8b9d121201d41da84ef1355232e21d8527095e291c25988d7231a4d7c1a691b50d621b942cd85c70d1623644dc8a55173201d44658bb10d2e190490b86f32429236e42a88d726be149c8c686b1069a236c46c89b914aa2ea409e80d123a21d743b4890b173212e44da939d1741236e9af8527231a0d3435886e50e7229644de8bad027a03448e8875d0ed2242c2f38b9c91af236c39c88d690ab149c1a686b1290d0f9621d852726be46344398a5b15a204f45e18739177a12fc26184b510aa0fe41f24a49836a038a523cba10e722e92377c3590ddd)))) (q (q (q (ReplayFast.packedGroup 6 0x93c105800900a636646d082371acd014e004862b00a6021e30a8109042e0b6414a8599010e442425789c8810f06d42a4818912d1014e00489730c2a021c08482170442088c16c824f041606d404780dd001a006c00e805300ce018c0ca854b1c9606647a580af070e1bd437b86f907de4854926922f064e0d4496a895903b616143c0878722161e5c3b3823b261a37ea11dc23b1fb617c44b8423b8b6a200a057c55f07d900264b98109036a02bc1f6823b011e065406e806700c600242afc5590e31002608482d904760a241118dbd0012359a11dc0af036a0f9c1938615010e042411182d9049e082c8d5900f1c463fb4752808b0abe1e3c98a855d0ac24bec899823a815f088c0578e23025704240da91aa815f25cc30a80870212085c11082d9049e06d4018812b052a06242cc91ab201e36fc752808b0a96441c1c38faf0c3e076c23980ae8257042416c81b5051200248d5908680130664043803102120b6412790b30f0e1d9c3c08797036a1854110812b001220a48d5900e825746ac01890631e9e0c540ac812a92e712844e4497180623f6c7f08f3104760c540ac931e92db0de44b4c3e727da0fb211bc5f1055a08dc87e931a8abf1e0c87d92fb0abe08ea4adc5f1046f0ab411b4615836a042404c80dd00c6019c16c827b12b609f404389c92356128430a8969092118568b3855912da36f46b98dbb1b7e11d432985ed0c2925b64ae850d07270e4c1f340878212085c1118df304163e5c0da91ab0ce63f1416c824f12da037404380991f3608e62f882ad047125b64e484b300c619cc1108fb3036a46ac7e289c9094a364c2ac850d0b7225ac85293e91f8e3f0c36487010ca6355a4b5c6b50d620fba11cd31b21fa08e24b4c4af22cd25761c5934e92b7003c00690f492b31ae48924957a6e23a224a8c9512072196c81d49518ca6195481b494da862033ca2d4937884e48aca3048e591ca23a625a80e691cf1a34a0a48e591ce23a439c88e490b3216449d88e5058621b242cc85911ce0afc43c485985820b2c42c441d88861072499c08f0206129c03280e0901f161c2d88827101e17321e6caf30799248e019949e91db10cc4764863807a218a48fc02d2645246e28d94d49233154463d491581322942489c51d299d243e35e8a228d2b0c2c34a48c589a62312455c0231155107e2cb841e920f0a04888459381fa4f6201dc59300751b4633e86d0813714fc04d4905813e502a301c09f0c05240e2ff93e691f7146ca1147e785921f9a476c51123cd23862a89468919306449c248c58a0e4db2457c54d24e522ae0109246914f0f24996441f807a107a44ec5670ae61acc4d8489b8e5e1cec61d4895a5ca224e14b834c90df0fec88a486782b201ea431c5972142077a2bacfb50d8e3eea197d043065e41a20dcc54b0a0e06e21a5c56927c505360a6834a8a7b0b3c88181ee881b110421f440b96262c343468b10835f428c285918e835703541e281aa81cf06bc073840b128615d44ae440b835e039c4ae86f512f906be29e84c70a7a130c20580e7035e10349af891510ce155444a453d835e24640738735123d102e07381af081614f4489456d838245ea205c40b287215b22bdc735127515d637a85748adb102c2b683e3213d15b6073856d113515d639489468adb25f4073453d8e6e247a297c6a9027e2002205c8c511661cdc073c86f035e039c45788ab119222cc39688c481cf039c297840b1156251a205c56d0a4e4634073840b12861034073886d01a224dc29e84bf098624bc4958511148e01d444e440b81ce15b4293840d08164d844a1812526be463444c886d0a7a130c429892a8a7b1cac49d452f81ce06bc48940e78ada06bc20680e70a7a15d4491852f13722462297c52f112a149c2bd918d10cd15ee35a80d1059647443ae80f900ea322448a45758a7a15b4073857b0c9e15d4485457ba2b226e44b9453d8ada039c20687330e5a25c42978527231a130c25f8885114e256c3e3895081cf06bc2068015004e008c00e80e7120614f49c485750e66243a2bac56d0af615d42bfc6b10c8e528229ec53d1156243a29ec4bf120e130c48284c710c610cc787935f1125039e073853d11da1cb4474453d835e22ac47040e7803a15d40fe802310de039c1e0856d0a4e10342bd857f004e035429e82f907ce09347768ed31db60cac1568ef51e160dd432686b1137d14f620680d5078214f4455c6f512b914f600e857503fa008c43780e7081a15ec32683ef0a7a3c2c769935305460ab44ae89731dc23b6c16b90ac90ff00ac7ba486f90ea15b2295c52b08bd15b60d7891b12ba1bd44bc89750e5a24fa29ec63307b23c2a0d7c87f035e21bc2b6840d11f624cc45580d10bbe1dfc398817f0776154c2058b89038a1cec4b988a10d7a146c09e9423024a4d8425c896912ae132c2a684630a7a1ba4907493390fe06bc43789330ad923ee43f81af0ada22ac39d85fd23be23ea455c87f10de253445588bc929b15b439d81ae92671cec262887890ff130c43741af835e15b4437887f098625b2460c35d233d21be2b6886f035e228e5a8887f8e721cec4ba486f8ada06bc206894d098e21bc9af88a31266230425f887e91830da439b88c090df008c00e81c110e6140443748c1802a00749af8085081622144b5888d11b223140e084bf1bce) (ReplayFast.packedGroup 6 0xb9c05580b300123632059c1e10ee60cac6ce84d1064e134c17c8da106f21e1c3df82d8815702ac6b680b303d604346c641eb83c21dcc1958d9d09a20c9c26982f91b420de43c387bf03d60b666cd83fd04ca0eba0f5c0b303c20bac6d2803d0ee60cac6ce84d1064e134c17c8da106f202ac6b687870f7e0ec441440b383c20bac6d2803d1af6413c6d580590ee60cac6ce84d1064e134c17c8da106f2075c0558d6d0f0e1efc0f585030a0e358403580b30aba03bc6cd866b05b20ec61278289076236a22aec6150ab902ce26784d301651dce6d08d8d015635b40f087870f721e0488583ff06d606646c387bd02b235844b98d7b00b247640f68da70542088c6cd40ab8156028c2a184cd09a606840cf804102d604e23acc041099e133426988ef02722d4c0b5807d27b9089e6bd81b507cd02ae0f082eb1b4a00f43c487510eb20b9c0f583551ac2015c33780791b1a3584337803d03b213346d08271044e045c004849d1af6104c05542eb8f121d443ac82e703b213341758d6d006a1dcc6d0827112ea358402b866f00f211042148473016125d626684570852122414a834c8cdf03ac337477385ce01140278d611b0e015c0ac8615123e19be0788d7b1b1a00246cd42eb8f162034175455d8aba361a175c04b099a392c2458da7274e10a42d98dad08821b2c2e741e183c216142ca87271b590b9e0f58355099a1414283835305d60b9c3c787830ee6165c2c8858d1b4a36a46d3842f1ada4bfc12782671b3619bc24486248ee70b9c3c787830a0a0d5428381eb06a60bac0f0c1e1007200d46c38d6d0abb06646c642e78a0a0d5428381eb06a60bac6d1832d099a0b9c3b9878112ea47640f98da70aba078401e80311b4a4bac6b04975899a000402b81e1298a35842cb8da725d636922b1c059056607b2175c2fd28ee3672173c2e71b460cb428283550a0e07ac1a9856312ea36741759113000e07b41dc8c1892eb14141aa850703d60d4ca3b42e79b460cb428283550a0e07ac1a984d109a607bc0f9800705ce0bd46ce42e79b460cb428283550a0e07ac1a9854105ce0f4c1dc872118f125ce01f84cf09a6023ca1d43b187fe0ec2414c2d90446369c2c685b30c9e53143c5880d22991ef61aa85050a0e075c0e9936f1b3a365c19588ee8eb709cc12c8da88c2b00c418a81590f7a0782252d44d0c6d035e98787930eb6035a1a4c2531d450d1e1a383491cde0984742434984ee098c7f943479d1a3fec12f9028825704ac133826f04aa3e7a095c12b1cca094473e412b84ae09a472c40dd8e323372057c5a10e4d025e2b385690c89021e86e925e801306d408489c92356128400483ef07ce1bd4a508505010e025c2a54087836a00241f7810923560f9ca508505139206240574009801206d408480dd011e00844e484a1010e46ac4b48347028a4dec9af812b21d5002604389c9094206d40048109235625a425a82d90312152c2828507068e1564032805b26be04ac0d08615050a0cd41164347899a41120b9c4cd0a95021e04381d1001206d408491ab139212948fc8145068e0fb40b99192868f021c0e88009036a04248d589c9094a47e40a290b502e7079c59e4145803a008c06e40879392129400480870ab220a4116834706922b2a043c1b502124dec4e4805b12e205cc0da810913924dec02d897102d6051410f808692e312cc04249598a2246a244dc82d1ab21ce46ae482d8e5a1ccc6ab4829867a0cfc565412b836a0424095937b02710bb666482ed1859200e8e78c3a862f0c5c68d4719a36234da043d37b02ee021c9eb4615a91606249bd92cb010e4ea406e839900ce2b2a2b0cf4300a5157e2af8c5d0e5a316a2afc7310e6e317a24bc72d1a5511ae3988d1088cb33ac676872919dd0c5e39b8d1c862728b43968a2e801319cc0044301905a0c4c97e8f2b062e3d4211dc23b0602411a11bc7371959014e0298c5518b61ce461b412b8032007c06e405380a630e439a8c3480a71cec39b8c568013042410b82d9139206d400481990256014c1f383ed08ca0a542cc83ed07ce064c11b854127d9119604c853a80a700240c981090442082c0da89c900a60fbc232809907160e1406e806306a21414250854a88cb06d4004810926f627240c98199038a119426984cd0271119610b82d9052a166411bc4af2211014e09580090332042410b82d9139208dc14a805308ca11ac89640538dea064c0294237836a042404c80dd139200240c9812b046e14fc057423b941e125a057c06300ce156405742378dea014e2a585052941002608481b50476150400483e700a60fb2004c1b5021208ec282800907de46aca504009847615042a1810905b2068413d8399036a4dec04380dd003613ec11082230a0e05dc1448009042e27241da83e1046e17642f091ab267108de26685c7218e0c4c25982368477156411d4313905a4bf418783131e5d08ee0da810926f6021c06e806300ce007400d81c5042e0b642e389c9076a14342dc896b07260624965827b015e0fbc1a190b70b36178c7a18237846e2f5486789df187e31542778aec846f424c44d8c56815f128438c4087802e0084011808f21d5014e8d593ec8013014c004837912e604244e481b523561294043808f032a037403180ae80a706d4004837907ce088410588c480131854084822305b2)) (q (ReplayFast.packedGroup 6 0x80c10c8d971b3e0cac17d803b0146366c6d0826b0a861d640d0405f89a2134c17b8d9d1b42001c6c7805f1b2e01dc10081c283a7150c0d041c38076366c078806d014636840038d8f0a86367c1fe81a1099a134c28384fb009a04e40bc81c313a901de0038d8f05f608046cf405f805a00ec6cd80f11b42028c26884d305ee367402f832b00ee367a083c13906ea4a2a03bc03b000e363c266810700ee484ca58914280ef369c2d9803b1b36015c6d2844300f21d346c6910b00ed041e003821b1b1d017e0038d8f015e369c02f821b1b3d02be02b80071b1e13348ec87930ea201e4220844321e2369202fc03b1b360ff417d8c188077001c6c784d109a600ec6b0805f050a35b46d081ff04260b546cb8d9f015e0bdc4628d9d06da0bec195866f13a502be01d8d61000e363c0ff8d9700ae085c6d3805f050a35b401682871b52150c2a084d1099a134c1cb83990cde0bd419391d90f1e1e4c3e78751293a01e46d2844121e1017e01d8d61000e363c02f92991b0e00bc0ff8213042e365c6cf8da700ae16cc0578da50886219c3a6910b03e60c9c19581e91b3902be00391431b1d017e01d80071b1e141427d8dad00be07fc10982171b2e367c6d386e30b121b2c9dd8da70b66358402b850309f6369422f80330886173c40d882122161d440f9807b06b230fa02fc0071b1e017c1098d9e80bf00ec6b08d87005e001c6c784cd02b207fc10b8d971b4e015c2d985890d96268c6d290f108824ab201dc007042a363a003c4cd09a6017c6cf803b000e05bc6c340078076017c6cf821f00be367c01d80071af600e41188da71b360b343c0910b03c602ae2d994a4800f001c6d680390462369c01d80ab00be367c0ec81071b1a05c41488d9b059a1e2c40680af007e25cc5ba81d30882365c330812c8523017c6cf821f0075078e1068d96820f041c07e80af815e0a42003c0ab049e00e41188da70b1a0c840f1803b00be367c0038da505b2365c10f82311b4e16cc01d80450f02442c05581d9099a366ca528d7b05ce115c21642e78ade168c4b9829085b300ec02f820d1b3d04b62c685b30b99001e055824f007208c46d3858d0642078c3c387670f02442c01d805f1b3e134426984d7041a365c0968007023247642c78d9c846300ec02f82251b3d00ee6b0803103b20b646cd82cd0f121e2c3a8880d0076369c2c6823105ce35ec115836b12664c446d5436b9b3602ac12781d91ada0a4497a8dab0cae4bda118c0ab03b207f41b582908077366c01882cd0f02442c02f8d9f04620ec401882cd0f121d441738d7b0fa602ac127805f1b3e199c253820f1b2e015c03c80e901e236346b681991b0e00ec26484730916218c6d2403b80be367c22a8da5007604346d64231888208c21d8c3b11b5508c66cd8031059a1e1c3a0805f1b3e10bc6d585b70cce10ec11893e903ae1b0c36b8d9d1b5a0c2c34a88f30e7223e221dc0ab03b20a3a217c031059a1e04885805f1b3e0ec6175820f1b2d0bae151931a85b3358402f8d9f0442081c6d38d9700ae16cc01882cd0f1620343c487510b1a0b6405585410a0a0bac32d86551b5236ac1448d6d06d652ac03c8d7b0cde1c84a16436b899a11042218da509124fba175c4d1099a17342e5915508861b0c6d6926b1b490b6601882cd0f161d1c40686731b4e19c46d485910c9e02ac12784cd0cd636ac41385b10e02172c3e68dac859b02ac127805f1b3e42542ca858d1b5a04346d342278b6e08c20fec4cd05d505be0b788ce815702ac6d041eb8886248a055c34d01561d6c1388d6d03bb19c424693a0821b1344266859b0dae1a82055cd9b1b4209941a64077a94a089a02fc1d900ee365c0e980ab1b420ec46cd83fd04ca017c2de810d0f0e1e0c3dc87a303ba0b340fe8d7b054e36ac0f5823189a2133c2cc924883fb36846cd83fd22320c9c108836b1ac205646c38d8d03324d0a0eecd8d1b3607f46bd80651b420ff40ee41fd81de08446b041dd8b7a07f410883271ac20dac078815905b235b2086c3b11b36368413280ab03b6077408685911b51017e1d88d9b1b4209940ec805f03d70a3c1a6405f80be3632086c4cd007a00d46d2842f1ad9017e1188d610762366c0558da104ca369c2c681dd0f1620343a3805f08ae07aa02fc2311ac20ec46cd8da104ca369c0ec8da500be02ce146834c80bf01dc6cb805f0762366c0558da104ca16340ee87870f7200fc08681991b0e10ec220808502a602ca21dc3b11b3602ac6d082650b1a07743c487d300ee365c0e984d1099e4ad401d8dab1b5a170c925423187620d540ec806d04610ec66d083ff00ee365c1d88dab041235842e181d306aa134426785030a0a13ec21d85f30b0616642d085a31b4e36b43718da508be1b2c2218ccc887701dc6cb8da10eb610ec6d48da10e0e082c16b87991b4d0fc62f98646876302ac03b8d970412082c6b08da7006216342d894c50f1620348a5436d9b460fc41aa85050a0e36741a7837b06523182175c441088650d46d242e780aa03bc03c42d98332361a0f5c045099a487c8f6842d1b5a11cc2d186cb1b52197497785ca83c30a441a640b38d9a100c1b6407780ee02ae1878da080ef0b9c26681e10f121d4405585970b2216542c68da51b5236b46d3842f25d635b46b0803500ae19bc03c8077088205649a28d868157) (ReplayFast.packedGroup 6 0x2dc63f78b68942f450c50b4adda91e2b740698b2496df2da48db8c8696db1cb455d4b6988c647c25b3cabb06ba323a333c667243107d60a781f506a12d8e3968b3496c31ccc62f477da37e0d8c3be4b5f8a421b725aecb3516b71cb45994b598e5a2c6a5abc3c119212d5616582bf18152d4e39c8ab896a312cc6a14b4f896635125a5c72d1a992d16266944322110cbe1978fe29683441c3104a478a22291a59ecaed06c628fa58ec55324492bce336867311292b9635a85270dc12b6e2198c7295a30b5c1a648eb91d623940144acf8e5a32f2566c68b22712a8e21987e923b527264e48cbe94a31ce45134a2f8e7228b2511c61d2611283e5078fa6944310cc8e04a0f85820b2c4e649d395ba0ee458049c98e7232e23b9c4850a950a3e4e48f7a83c30a3c3b9412b825607824e4c4031ee1268e2b989a2937f464c90b49b1858250620abc1571195268e2bc864692fb118c06a923309ea483a4bcc07501f125d68d980f482f3050c0bc49738ef61d8c07a49598aee15f432349558d624ba49a343958a8a151c1ca49538dbe1abc35144498a3201d406888550caa10cc64187ed0fe61f6c3b284490cc203e2403c5b70dc90ec61d888069247528c90b46a581aa1a92477c48b052d125e66a8497163a070485f8972892f25544a989231a4e23bc694852712ea125c69686b1098e12742ee918512b125d6477917f1a5125ce4778d2892b32a8c25a8d1f11b2130c67e49238e7234aa477c7371a55233e46788ef1f8209dc73148ef84e609d475048cf9d5a3f3c1389080918b24144ae48af915e35243188c14915f18bc99548679faa421c181905880e701cc20f482d85ea3d0a414c1d703a23d0a413c827105209941338ea690534b5c81648279f8e3e941358e668f9b110c02b85b3255d0b9e2c486c705cd1efe27e84ff0b891ef680782a71db11ee67fc8e8b04be409a3ccd0251d12097c7fb478d84aa09ac80547878f0e1e3412c82651ec51e367aa82531ea51e1e7ab8f6704a23dc23b9c34d14421dcc3c3825304da3e7a3c3cfa304c23e623b9ca21254609cc9544347868e0d32284c4fd0a1108a633a881504511d9e74e8e8704ca39823adc54d12b11d662cb904e86934a6c1a48ea704aa40421a4c26b04a63a021a3c3470eb21d6c12a83488eb71d64806826b1cf91d66136826f04ae39d2150c2a11fb51d1e209847a8b7b00ac7b6412b825616f43a3827516891d1e72d825d1cdd1d062b4856b23aa092a350c5a9249d1a5623188ae8cdf11549a2465d8ea2247a31dcb8526be04e22b1c391225e0e5a11ac2a9046a43f42b146158a8a1c6c25545bd82563e8c7fd825b1d190f3639b8b248323092430182470322152a1e5caf3079a16f41e583d715f916f6a368af48b33141485891948b2314643ed876d171e111a070c09901c1163e2c783c707922b6a2c7cc01078a2c6a2aec4a7099114f6016878c8a6b1c9c36e44e983aa3d1c274443b8a421432217c42f0e761cd45fc442f97ee1ce460943819c3637fc1c08e0e87fb3e243808f8a87e70c049e3823a87631bc4379863b25710db629a924086d7336439a8cd6869f14841a786990db90d3e2ce859b09c50d061b392c6867703ac74e4335878a0ee45724329a84227041658bd285cf01642d982a126010b663588527236a0b562cd86e4859b081c811429f8a3a4afa148c3c507722c0a146c28d05034a7c1a6423189a645da0fec59d298d07ce22b91ec83d30a9c16841e38e6220b20e1cd8b1b92135c6e1405f8546017a0bbc281069905b614f9316820f198c97640af8b621624365909880ef1344267924a80bf0cac2da81ee80771504a0140079b42001c6c785430a82134426684d30a0e13ec02f839707320bd41938341066a365c01d8077015e013409c81c502f102be2a184cd09a6010c09c816b033d01de6d084d309a215042a1805f07320bd41938397066a0d046cb81a1007700ec6cd8d9f07fa001c6c781d1250a36a41368077043a25cc6d38d7b0cba16cc150853c80ef001c6c780490076366c6cf83fd099a134c6b080770272361c0ac831114d901de28384fb02ee06640bc405f9b4200ec6cd84d109a6141428382f71b3a017c6d183f306f602bc03b81071b3e0d3c17d8329182d041e6b080071b1e086c6d381e303fa324a057c05f09a2134c17b8da1000e363c2a184cd03a6013409c819f02da0db46cf405f89a2134c17b805f064e041c0e18d9f0676365c6b6803b1b36001c6c7821b0432369c6b080f1005a02ba0e1cd6d1b3a36840038d8f0a0a141c1aa82fb06a2070c1018d60820f36746d080071b1e141428380771ac2041c6cf835105f608140f44107800e363c9428da9064e00ec6cd821b0676369c6cb865d0b0e07f402b85b32606476202fc4d109a60bdc6ce8da1000e363c266805f1ada01240f982fb060a0c1c6cf8d87020e36b20f9c4d109a60bdc6ce805f1ada01dc0038d8f1b4207cc6cf821b03d107ce6d08077000e363c9428da903d208146cb832b0e0e307a0f4cd610076366c0038d8f250a36a41368da703fa078c5ac81e70e4e31043858dac83c7133428184fb08be122c90940778076366c6d080071b1e4a146d4826d03a208744b98da71af6197403b8d9f07fa080c6cb85b305420cac29e4077800e08646c7405f89a2134c17b8d9d1b42001c6c7805f1ac2))) (q (q (ReplayFast.packedGroup 6 0x18348174b7b87922dea0cdc05d00c24302006c183001a00740cd400d8306066c769800d0036016c6c34f678aa205fc24d4f65953230ec1ac8c78983b05fc649436786ce2a4a52dd38115250d6e1ad8c1c86cf33c41b38c3487ab0f541e98ad88c5b18b452d4f63934212744c489d5283a280a1e7c3cf263231e2453c8a719f53d865d58a049ea72c4c1ed8c76968313345a04bab9ea62682453cbab16250f3e45383ce9ebb4d048e343cf879e2bd2681c6a92391267e1e4899e95f31cb468143c38e6e2ad20ddc3c307922be20dcc51b2719026e0c186f507c606bc0dc809b0375234e2a688d29ea70f544f74f518aa2125a7a7c3c5215520b6008804710593d2e05b90af03324af2798c5671e613d160c483969e7f13849f04f318ae2189a797ced904b63b126f0cdf31bc20c24707441d80661072795ce6f137d3a3605f8e8c9e4713443788f1d0e4103f607e94be9e3b1c6c6c64ef58b4a187a08fc11f05e13bb629086970db93bae0078f449da7005c93a4eb789422412753c093234d3a6e6c98daf04ce35ca723ce471d3e135c7534e8d817a1892740c6591a21078e8d081e29cfb004c012813889fb13f42e24e6f8b42532a097c0b9025e486a07fc0ff1cdd39d633e93869cdf01940da93c89a4f06d46934b81868e2e02285c50b28ad399677f82571db10b4e15182d305d5108621090d69cc701d46f24cfd99fa3dc22e8c4430ba2279a656ccad2609397e154800920ed161e2c380590d9a0adca4b48d5a0ee00247c4483f80ba20fa14cc29911a9396e3668db89cb31c4c15a80ac9a57015c6954e57a16216fc38b86429cab420432990829ca7195432d90869c57413435148ab834222ac2a1817a81c3019407042d78b56014416b90f6855f0abc71542b3850a1a82157c2af1da20aa476c42af85660abc7ed425d9be6388412e8dfe85ff392c7d482ff1e55392e17e83151e7d05a608d8169027138ae77c8fe50556401a6f3d0071f7a097483b45cb8b6616342e592b325e5372677f8e3b04ea3b126e1c2751d39248ea4689229b83253456f4dbf9d8a097476c4db98b1a4cdc48a443ba2d64ada14ac4cd087500e601c85cc83630a540d849bd8bfe16dc32340c5a17e012406289bd0e36496c10d929729a136b60ca90b1054136ae3968d308c6b18d43958733152d35ee6bd831386261cdc3988a3098bb02240758c5c9b5316cc2e54da7a44e05ca5c0cb811d091b5636a850c9b4b1a5c8b04bb5920a23145da4da3a526192a6d0c5730b7e50f26cfca010e6a280a6cec0bd0699366e24f8d8a848f093c1234d9997ea1cdc6074d97940a1cac5014d8f9156522c1264d8d92ba240a6c5c1990e4e529c33f86649b0f051c85e41bd828e06f2150d42b0cc90a6e0718b6526090a6614d8ed905323b4214dc29b054135ee5028a030e5228026b6c6830a1935867628eeb06123ada67eccfd1d7d35765c28d5983324fd24dec049018a06544de4d3786e238aa31aca930e5a2ada1a8c83d06a102c60c18968815b16d431a4003815a000c0584d2d99d22a4c679926d186928ae4ff8a2b0e5a28a217cc11f05f134ae01680789a530dc41f341e38b8a4952072c0e503c6226c39b8d5a9a4f0264a1443479a4e37440768dd885270a4c1a34d2781de03c471d4d1f830a04e2031c06301bd13f627e86dc8f2f37046dd84d71b1100163cb80049a230bac151910499fb03bc6f247bd8f7a0a7414d8f0099ab11042644105820a3e2265ec2a3261532de0cc8b8490c716c42da8fe88f4b16c4366840321321e941674825818a0d32411c44310c506369b1913528520634412442b888210aa252c5b5094a4c6a332c1950a9506462f9866504fa208c0c886f5012e1882656c66b16ee2efca1685bf16c932462ff8c8e8eaf32443ab92f2992300d48914c8f84f6499a000c81b103a442c3e781f10002106a646d4552621322e22a90f298f7198c8ba479d853216cc2e6880d0f3907a607781e898e7205c3c081de98bb161c23a87d09717168c5c54c1f81124c9259ec32d23b10d961b28b3c982f268456c82c3161d302e583943f19a12f0e01f81a09783174c3ad4bbf894e42ea5dec24f018d2eee30094b29773260406a898e976f2edc99380cf01aa27ea5dbc9a11616034c56c4bb5a28e09325d9c1210a952ec68b88cb6933f0ef44cf4baf9612182c5894bad88c6201252ccbaf175a296467a4baf961e2cd41de8afe975b0f241ea8c9a97570f541e48c9e97534ef44124ba78c021bea5d2d32f16112e5e03a85190fb61db45cb48058aae20143bb87eb240100ae0158f8897473ecc13a90609683510c5a04ba19f860bf48254b9f973e18343078cda973f33cc3088cd6973b397c1858e92973730bc2098c2c97330aa47f94ac7819e2b1a316cb990c5e18b45f84b9999c218cc5fa4b97a3ee232a5cac0d316d12e3e3058cd8971351d457883c715a52e0e0f3834c970338140758ede96ff17c402b85b5055a18d60f8944d0c692df62a4871e8cbb48f414b45e98cba1e22222d413088a44ea22dc45b0bd12dee1e383bd15ad2dc639d8a28946f12bc5e741ab83560354407cb710ef51946328880e8a8f151c51b441d8b16107248ac031103d041608289149157005c4554b798096392a5bbc10b23552dce22094bc807300e4a404a378a7e5032297c51b0a5d0d961b28369146d) (ReplayFast.packedGroup 6 0xef4294839107a64d7c44543d387a61ccc45d43d387a61cc445f43d3898622d4263884f03aa074425f90bf116e19c43d981b11ab222e21c8c52906e60e441e9872d26be22921e9c3630e5a131c2618881129e12d446c896087230e441b943c786c60e6c4f443918e5a1ccc4b74373804a004c1b9886d121a251448081d7072224841f583b687230754012818907de158a1b9c94512020e4423f82bb004a004c010801b077a231c4bd88eb07521cdc4bb837311520d8c09e84050f86436ca37947112ca033c25b8886877b0094009886c872307540eb83b507220ef4480894512420edc1dd890d29ae231a1dec1d503ae0ed41c883bd12220f4c47143bd83aa075c1da8391078e0ef446f480783320a0223fc1d503a20784140847f033221e4414880711e521e62c0857d0ade529c2478b8b0986187a403c8290a5321e4480447f8b0215bc2ad85290a3a149c3518e7d105223cc47f873711f90bfe0e881d7100e0bfa140c1d503a211fc14048858b0215bc35148798e5a23fa436c291038218ea42cd0e3294640cc1224819a0020d32267cc57186a133c3968c588af703444b993a4899f014c26791e113b9133e293935f10e642fc5378c3515d6133c1da857b187a146403a87f7019e2f4a3fbc13d28e240b43bc84030fed15ee293887315d64d7c537813d186a1ac425984b9189631140688463241e1bd461384f318ad133e0e381c514de315c26785fd06ba15ec613839f065227a22bdcbdf00a5133e62b801511f21cdc62a837124b50a460e092b0828b159c96640e7802a075440c4027802a067c0d18133215d005600a802711d2228a013c94301ce12d400a857b127d008e0c181c1033d00761da91570795005600a84b701cd005607384b5002a4d7c44c89491141005645e90bf0382039c9af86b1028a216447284cf23c6149c257887912e212cc4aa801510da24ac4598943125e01d4067860b1bb9005600a8027004600744428739111a0a449b380cf2059221639c8884917b21e445e89470e56250a45ec90b10f321e407384b3129601d449d88e510b242fc0e088bd019e0f148164971a6be039c00a801d12e116f62de802a97db3fd47ef82ab1dc12f968228ad717da0f245f25045a08a0f149945045960a0f1c57e503987760ee4570503382e64a4a7bac377045d3d6609f926881e703cc3b741af83820f8c0d74b5596aa12725d5cbab181e18f46e04bab9eb2269c59980d317553d66067894d0c7a28a27aac6590cbe4232761c2611d8538fe71f8e3504ee3b3271fc27304e238fa721c2531c86135c73c487f84d6097c79984d71fed16f643f82530b793c9e793826504e63dd2793cf5504da3d6260fc25f1fe907de2ec81f6900f3cf460f831105f63c9a30dc6b3100d0f661ec861a852f4b3c95d8296a05b50cca384ba9818206649e149c381824fca043c08724b1232e85388ca93332ea412649538bb251fa1edc9530dc905e603e817887b30f6c4cc83d91385186e4f689a907ae27421edc3db1385079e2b481e70c35407609e91cd26ee1da4276816286f740cc816837b20393d7621a8439099123be24488ee8e8b03443a249c393860f744ce49f18046005c007801f13e1392e7de8309209127c6a2389f0975718f45934a6b89fe1adc95f4a338c6231424cfca330ac51976879865c8c37186c9a641af835e3d749ef462d933e2eaa09ac64f0c59011602281348a6b141429a41f3a78207ca1adca6b06b5307e1878e4a805b00b460f4eed829e513a357c6af1dd936963578da49717123c5c544e98bfe13a229ac4fb0a690b9e33082e6876f0e6c1db486f8cb221ba44ec89d2459404694f853125c91a9606a86a49ff718cc4db4fed974e152a660c73719810f561de83d49fc73cec81a84d72079248e969892289f304fc35484f89fc305fc03747e785920294068846301ee1f9c3ae853310913f6e10f86e49f8b1ce445d4fc18bce53427ddc075135d3e0e7c18cce9f6b033c1618ee686af0d5c92c49e9877627a27d9c07515753e0e5018f83152d111620985110866111241dc4130a9a20ea681c0d306c247cc3b4876f0f621fa43b18d0325560a8c07c4f959a6a3e5466d4fa994223e9e39b8a129f4b1cdc5524f958e7634c26cbc73716412a8e55187de970f0b0c5f9480198721cac61a447788c610cc40087df08ed234e28888d2957f03448e6875d157d2d4e3f493ac957f0294a324a2b8c6a2a645a98abe935728ac7ca8d968f9714644d5452f8aa614ba386c70d0f962e1a41dc433107526ae2a68129082643bc4d5496388c6258a5cbcb970ec23e8e03a80fa8ffb4d5c9ff8411024a1ff4a224f9f99a21cac6674357a2c60d5a3a2c4330a2e155c0a086a90e8a47ea297c4330a5d3e6e3b488109f3331042aa8c4e9f2f265439c89909f2b28ac399873914613e4e39c873b14591a96352920d24a53e4639c8abe9f1f2a7c39b8a9c96db28fc39b8a40957b2db455e8737157d2db63988b6c8e5f193c39790930e5633e2397c72f19f53e0646c918710a90f361e68b2695f703447c08f8e879f2bec1e74f8f8eba25e27c1ccf719ca15545894f81a54e1c4c8e64f7f858618c44db47fd8ffa056a7bec63515313dee39a8c9a9ef32a4c7b7ca950e6a2a5a397ccf70e5e33ca7a8c54f1ea13db627590dd22d13dae0cd80849ed30f0c55b42c7858e)) (q (ReplayFast.packedGroup 6 0x23411e418f831e0e624dfc5fd06b206924dad485209a4e1a4cfcd630a9526466d9854a92f7127c207402d8eaa00b2418d1690eba436c3f4883092ef2bd48ac8afc8a77192c29d49738d0e1bea4b8c5e506ed25965f389c492c30ef45f247d18b161f424abc1a5280a26224a7c65b20a5252e39c84ce8d5b1ab42d98332929344ec41d87eb0e022f02456cde30921228e01881da913f16948a947cd8f9a227c81782532029227e13688ac8f9b41dc803825720451f262d28948828f051c0db43c391160a521c1d0231d3a095480343578b161f3217ecce50d26337a0d2cab71526069451e81c1217e0f0a0d2ca93034a26440e390bf1ed106962678a65019e2a4c1e290c30c6a2ae40748ab7034a227c1d4873706ae2ad42fe86b10a4e4564541817f0dda46ec53c87c90eee1dec05183550f761d8c16c89530dca0e0ca17889105fa01b48d58ec5042e2e02127c24f1145083e127820e88f7093c23d4859849e21624a4c24f2235251e127912886e7093c1b9434d849e404200ac01506990a5e14b834c835f093c0d741e783ce0d32477c8ef069925164f8834c8cbb19741a64943849e3cc24a0c24f1499248e1278922927f093c4cf493d849e2d0a49dc24f16812286450834c9263093c99f492f849e3a9a455c24f11550636127818c925b093c63d492b9b1e0d32490c24f142d2236446834c82cb093c0b24229849e08a23a0c24f0e812476a0f834c8d43093c3504917849e4cd2298c24f0a61185e30b834c9223093c525490f849e2b22486c24f1581242e127924e9213093c4874901a07e0d3247fc24f294523f612793628c07093c30148f9849e4a5a47bc24f23d523d6a45834c91e74dfc1a648f1849e4322475c24f273523a612793ca91cb093c9cc48e3849e4b4a46fd2e70699236e1279340918f093c94c48c3849e47d23d3c24f0f4d22fe12791348c53093c31448bd849e438a45dc24f2159186630c834c9173093c84d428b85160d32143c287069907960f2834c916f093c87b427f84fe0d32142c28506990a26144834c818303041a6427984f20d3213ec27d069909ee13d834c848309041a6424384860d3205bc0b70699091612782448c4b093c3124627849e189a125c24f0495092612782488c3b18741a6417b849e05ea05ac0b5069908fe11f834c8fc726ac8f080e4817b104c7c2819d033e049405e81130d2a0d341368f7282ab104c2a684cb11a61fc43ef87e323461fe40aa92808aef46342808577004506e60dc917311b50efe55b80751a290d5e1df835687430e841d68cba825f030c09746e391161b8a128c007116e094c1288d92916f36bc12c8d90916b3acc3638eac916722cc74182531ce122ce135825f1fe122c6458826b04a63732458cdcf04be37f2365d0610d964202456c2611fe922a645688a9206d22b6129826d202d21fe1a4887f26d6391c12a8f3509ae402243fc87f1c86255a454c2611ff1001688580049147024c0bd48159e4e3e247ab82691ee1083e40a820f0ce9005600a89c281b3005406c48a1802a3d2a44cc0151e55078e00a81e2825f005409740c5802a031206dc01501b50d4600a8350912f00546c341bd802a06f2448c015137d223600a8a22911700548ca4599802a1662274c01509d10ec600a83b08c2f005430b4887802a26d2442c0151211051e00a81468bbb00542ee4175802a05d22ebc0150bad220600a947890f300548cd41fb802a07ea0a5c015029521b600a9374907b005441e485b802a4852427c01524b5063e00a818e906700549264641802a1902414c0151065201e00a91a08f8700548c94621802a43aa2c7c015215d160e00a90b48b0300542c14029802a00a22bbc103217912a61308ff688ff09cc13b8e5c88f749c40d843d38bfa31dc3058c6c877b0f54a208b14846308c45d943918b1e302a1b9c015168618842be85f3137d0cf604e819e85ff110c29e42d58af238ac9d740c78a9643140b985050e4e0b5434f4025831232e2010c02102a24d7c0638025112223fc1de88ad11e21cdc1cf88fd0d62478442d82ff057627a439c83550952133a17fc8ff0afa07540e8856f03c20a0424688f50c3e13cc25a88f682a31bd499d402580424d7c06381d503a2075c1e9851d10e600942a486f505fe3d0c9f0948927ea21e426181e10576054217fc021004a1bd49af83d3170a147443980c703aa07440cc880703620aec338815182a20bfc39c8917078e227a17fc8a5078e24720a8cfc5118500969af83d30a3a21cc5c281d503a200940c98199100e05cc0d884830ce22d12012c3d30b02009400d829f26c21ac48d7921706e6430417f833d02a10bfe0e881d705fd0dce2bb801b0946113421f40c7818e21a4010935f112e0dcc1c886b1217e1f0c23f837326be23cc23d83d288ff149c26184b508fd11ee4a0892d0afa07540e8856f1272187c30581b1014606649fa936109661044498847b23a21f7a3e1c527097212bc23fc9271f0224c21c8d35f11e60f4c5c2893d11e616040ea81d112820f4c14f8199100e1cd40d8867112710dce012801310da22c2063c8f3004a004c0e394ad110a18ec414402188fe0dcc1c8935f11e607540e88013004225041e9872b0a3a52b45c289390ce212fc26181b11752031a17fc2ff1e7914a633881b087a716042b786a31cfa20a21c8c47f06e6) (ReplayFast.packedGroup 6 0x3442aa8bc70832306c5ea426984d22f22013c027179220940118ad301d212fc194935f097229745e5813d00ea20c451b40279792009c051935f14ba0b1c25f84c3179a35745e584b517a201d44698bce858f133c134c73917ad0946128928514c9009e1348bc9058a008c5698027179a02940748e851bd212d45e780e301a238ea134cbc907562f5a013c269178e009c07484bf031206846f488e884d312fc01380e9179237a41ce802305260a34475804326f62e02013c71901d2009c25f8711099e0b240138189097e2f246f48269058e07140cf42c7804e062413481a1099e1d2c486817b11924a4c5eb8b890a3a24ec163474b899a35bc6d7929304ee05946da42698506024c124817b0ad209a44858d908e3303a45e68719099e0b243078de90e960a0c0498db502f51d2e31293be8e332f24013871115a612d41b78bcf17b22afc8ac83c11789009e1228187002e245c010802710b20682388c0e9035e00345ec84cf0e662f22359c0211101096e12d875689fb1acc27e46e380421b8a16ac56905a9079e56881e68e171ac453546cf809220b2356ca6317711a5697181e086af00cc1ab4027838a009a346c5151eb119e63438a168aef071c2bb4609867249fa0ebc1d70d021602062c1d10189154e28c87fc88ef154c23b452f89823e520c6c0990319144e33087a489f3030445044dd8d6e3c8a172c41305ca03c40778aa30fe111f63fd885f0ff61f943fa87e9082615343f880eb16d111ae06a8419901e51c21b7c41906de0ff4398872d0986131c25f8a2d1a3234d43e384b51a8d106639684c7083227841fe84c3098e10643968a0b0a3212d450d84bf1426149c1b7813d07920d8c3e5849d1aba11ac4f981890342049440892910ed214dc3f491a30e2244ea235c5190dde23744f54419896a0ff41b7872d098612fc20c8d011a462bec20188d8883312d41b783fd07921cb420c846b0a3201d43fb80cf180d11ae25a84c31a1110661b783fd079203443e394710ef61fbc95586330e5a130c5ff43fd86de0f2439684c3098e4d7c38784bf157a26545538a9f096a149c556843326ee2374158436f8e5a131c006935f14821cb4263800d134e0dbc15f8ade86df1cb4263800d096a2c9c1b789a71ff62b7a1b7c72d0986131c0068b1885cb291c07688d285c72b7450c89a501aa27320c0d36127ea4f1487992e5052d05561f789b2801b002c1488023014604940e08b850ab6469428090bd0192026c006849d02aa058439b8ab282c301d41b4897482ab07045c2800d093a026c26191a500162a6c39b815508d5003604d800b098600340b087371415058639b8731038246942618a9f098634740aac1c10ab6140485e80c90a1e008c0518291024a130ca6d8bff18fe0afc941910f01ed003604d81c10ab6140414890bd0192130c8d2800d096a002c092815503024a043fa87e916d21cdc0b08aac8303132c39b81c1234a12d485f84bf0e621c64a6d8aa71a4613e46424155813612fc0058fa7013607042ad8501217a032414884b50016049494087f50fd22da439b8a1a813712fc1488023008e07042ad8501217a250406484c3234a003428784b5170a002c0518125217e026c17182e5030228444c98a1910f621f4209815514421a5463192370cf2204a0c0c181154a01d473180f507fe46ca172c4bf0986070485f800b096a3464171c023014607045c291a50ab6140485e80c90136003428784ff052204947a882e319fe2824683846305ca1d7c07b82bf17f90b963f085d308fa1374303868b0e160ff2171c2e314222b6c50c42e383022a94731839f0e5a32ac5b2871883034a043fa87e916d22aac0b0c07516e5026e24e8ab11a1a125c5b78d3a8017070485f800b19ee026c5c28cea8137070485f84bf001633642a884c3199a0a4401180a3024a4a0420987fb0fca1fc425a8ce280170dbc3948291024a0dbc5418a93235a1fd426584c3097e002c66e8cc5096a4d7ca6d8cd3151a14bc636400b8986008c541836f15261a34051800b013648e420984c3097e0a44011804715060dbc54984d50852070425a935f14f200343838e1c813712d4663400b8522049454991ad0ba620e43ff874b0fea1ec4346854f0a26132c01180a30986070425f8af708c648dc6688929124a249c944841901364d7ca6d814b0c12324c5458c6b076a1bb41b0813f0d520cc43678b1d02c21ab417282e30302002a549c1c10e522e141488125098612fc6778497199212d49af94db0a2e337c5f98a9118e22e5403a8361027e43a43f6436f86de07045c28cec86df130c66784b519ca008c14880a3024a12fc66d851308260dbc5104a839406008c0e090bf1402130c4fb80a315062e1424e4a83897e27e457b84b513f529e66638075151d29be5f7807514c129960038a6504a609846da4a659b5e095c6de40f380ea03cc8cf4a4d95be301c5ff855514d128f60748a3d1b81292e1d583ad186d23a614988e9253d28f64a6933c946b28ec5318a34944701ac014430186024d8434f49df8e6e277a33ec67d0d39285e1c78ba693e309a46c88d9504da364a134c26904ca09cc6da42699b7a09a46d749e984e6399a449c0c103ca224a4eed203178602124e2c9dd13d227146f749e984d209b46f949dd9c1637dc1328e20938b09cc70249c3891a1224744423d8be2))))) (q (q (q (ReplayFast.packedGroup 6 0x30c2113ca97147229dc05d8a8082df0e6c5434077823e133426894850076149c08f802100ee186c2e182270a861334269822b02de0682135c5270d624ba4166837284cb099474d826b04e2364221fc8570d29047e8da94d100420b3435885271f8218e410d85d90bc20dc444287c31122215c42d885109a24644178811f0032007c21f84e9095e213242bc5ff0be60782428c02129a217642f08891110a46d410d8639059a149c42d8647232212bc1c2884d92aa0782200c199217d0d1e20083468c7346d411094d08bbb2094248430999661ce465742cda17e149c8c68873097e12d4358802101361774a6882cd0dea2f7c0c49159291a4f4407186390cd6148c8988399118a05d444a819910961bbc6db8d9306123622425cd811afe0c0c6bc4833a3fe2bf2166c0210bba53442938873059a23741f346ef915a0ea45db46ad801628c20a5c14b00451aae4d38737134914b629681ab8356003437741ab931225fc4c086ef097e12d4261898d131e1ab44c58b6903561fcc0bf877f130e26b435546ef9f2e2622355d159130914de25f81a48a5b002c4cb435980b600a2005c70f135614b41b784c326be002c04d835906de27dc4c48519134227bc377884a86b30dbc41984c313ee4d7c4c485190a5a026c00589a1097e35740c481a1024a1aac29b89b913ca0d64a2946ab9066130c25f836f1aba06240d0812526be262400589a10a5a026c4fb84b513f61aac425c9b913c91aae09e85190d560d648d18f9a906712741b78a03097e27e425a84c313f627dc4a48633138d18162a8895e8a5b1c3c6bd44098bfe19d219ac883066a21dc39c886a866b14b443e886b10960dbc006888910a20cd4441837110ba1024430452d90d61cdc441440982821cdc43e935f109a49b4396849d1112102405d886488131ac420481890dea05cc90b8857093e49dc4384465899a134c9da4251899a11941b78d550e6e354a0e2c5430a82323c1cc41758b521c9a087c49d16aa2e1c6744103a86e280c8428cf28107133404184b9242502d663b8361152d020e05a8543034207442a0853f099a134c28184fb009a04e4041845f043607140ba408389a613340268083027102d628184fb020602d410b821508bd040e02484cd09a6140c28384fb02720664041852d0436117a05ad285009207442a0853f09a2140c27d810f08be167c4198205121609fc3028251020602d4418425184a2129c14880e284a302dc418410f897213ec10e810f04a2074402484d3016e4ec40144251a81e094249dc007127635cc1298d6e9277097c12a8dae9253085c372426584ca3a6a0e5c1cb039a073c7ec47998f32095413590089247248c60f48b391663a4a3d2c7a51cd124963cc82531cf11c7638e8e7e8f8f39ec3e38ea08f4b39ac1298e6c8e3b3a3c1298ea48d8b0e0c4918e8684cb35bc1328d6a8aeb1e9436282710aea1b243668fd28db708ec04d46c18e3a1b0219bcf430135047e36d850d066e047a491c26b04a639da486c0c3017200a231ec63d10264a543fe83d891d73f2c754827120ed22b651e894d134d228685d90b92289220683082631d2921ee22189e70066390242fc6030abe22b242cc19f258a061c1224839809a01240d148318a0e140c2698a228c7b18f46f34813a0aa36fc1398812905b37b41308df690273b0c82a47f59e5e1fd23ecc12f0fb1203e7eb8eb304e242223ffcdbd1aea09c46ca414b82960a423fecac71652034c57047f59c6e38d412c8e3a8fb3163c0cf47b18c0625743ab46c58d8a3ac43648e968d8b1b1c52b447f88fe1ec223bc7d90d8a11da294c52905191f962fc85a50c4d1f1e1298e8a88ff233c366847f1d3209c47db47b1919e4b6c3668ba28f4b27f482f86c720c91d5e30188ff228e09123a5c93d27d11d1e25a80e28e3338fc6e44711819e034c5744667803e00445de46639732408a31ec63d04c209647e5463d9f3a09cc80a455f9dd6059204dc09b097e30bc31e85270abe03a400684b522fe2b9c5db84c3186229b42ab8c2d027a10cc28c8f8123f64de435389ba8c7b157c04d8c37096a30c431e8ae726be130c5368555185918f604d855f01d2002a2afc4c7013627520f3cc4f073e309204dc09b0abe131c006809b06de2bc44f1917f0a4e12d453a8c510986310c46c8f8106ba1ad4610409b81364d7c26384b5001a130c0f3863d0e6e29c231ec09b26be131c25a800d0986079c31e873715d918f604d935f098e12d400684c303ce12fc4ef863d189a311c61f84f311b230a48ac835a8c7b026c263935f096a0034261873703cf29cc4f08aef1f32316a04dc0210d86079c9af84c7096a026c261833514e627846278aef18820d5446c43358d62149c2ee86e483cf26e40f342cd8d620ec4a64856925d216a4335869483cf487426386b10d86079c4c184bf096a026c99984c313b2276c4cd89d70832035401341e7804e003435882bf03ce528416689710d62528431c8bdf0dea2cfc0c484bf29a2148c331866b22620e645da8daf0e0e36d2166c5270ccd079e010833507ce532431e80e3109e00841d881e712460eac16682ae858f0eac1ce8c2a804f2f2401389c1098e0b1a134d28123ca1d1a013cbc901d2009c569800d10e6133c293873b17a9009e5e4935f14ba009c5e68269099e0dbc2618bd9179612d45eb8bcf09e6) (q (ReplayFast.packedGroup 6 0xed423081b10466124415c873911590ae615c879f22ca1d240d6849915d112462488a6c8877009c37a871b10660f2c32582af087612464ea8bb710c10d1e1b8852710e61ac4138c72529420f9a063c11f0696047c063856729b1031e16684cf018e149c439935f00ee0aec8f086b1068e124426e8355106609c439c8c4f18a630ac57789e11f024744068851502fe31043ae876901ee204425c80a3024a31249f0897d004d09c62938c39186609c47b18ae7184630c4265854f09721bb40bf8bad185d1376293887300420f9c4274491859a15fa1a3c0c701e70084166864706e20b6444840c7a17e149c43980770d6212bc0638725294200246948102818f1ac429384af096624dc05990bf10e64d7c03b82bb23c2047c01082cd0c7e2ddc24f84a3004e133c135834705b20d541b88207018e1bd430a8acb07960dd4419813b01463244157843b1ec62b9c61680cf01e510ee8ff8739188230ac7f089e086eb06c46d193e0818f1ac406391ae868f362c32084dd0361031e34583e70312478c063947706aa07140d08125068e0dd439c8a7286eb2b8c39c8c53250e31221a3cc39186629b460c8f5123890ca608f80210d620d3c34b864084d7084c494410f9ae635ac1818d70818b088c7ed40778042047c03b810f018a09ac194885703c22254358834f0d2e190434a8bdf118a12144ae43298a4e09ac03b80c503c22254049810f1b420ca44bd8f1d17be10fa194c26b00ee03140f082cd095e42ea14dcc4f13c24fec577426b80ee03140f0889501261ac4a5092170de609320f1c9510cc23d52081d2170a8a478401082cd0d62149c16c86e5110e22442dd8fb0818b149c03b91e1023e008416686b10b5213a437280c5242e22442a285490de21bcc35189210402078c7ae85dd09c25222062c11f0b5242fc03b8021018a12bc2598641093e43cc26e8d8b0525031608f85270d6213a437285a9021e42fc03b91e100420b3406284c905360a4c35083710402268c351843b068e21cc0ca8dad020620a437a871b0b5e52bc1e58375065209ac1d483b7053225921bac5d11fea3f7c2f7902e82070b348f081030a4e1ac408784c9087642fc4398dad115a1bd438d83cb1dc10d1e29386b123c2043c16680c5099201dc08f84e905360a4c21d80a30c560d1c0818ce514064fec4398b12868f149c35884e90dca047c03b82cd23c2043c06284c905360a4c1b8810f217e01dc8f0852710e636b45db86f50e360f2c78487071df10a6e35886e5043216a42ff940f120a268c3238f1d0d4652e479f91ae818b18ac08f85270d6213a4372821906aa16a40ec810f00ee47843458021059a1b0c23984b9018a0a4c2ff829b10be268c32386a30b820dd41e1813b10e624ac09284e1242212448d78461076a17141a38bb70ba2255c60b920f198e21344fd45d19dce1c1c76f45c5820622b47738dd71dc63b9424ac65b0ba10d1e25c8473068e05c42e284950752252a24ad029204e3b7c62e9024868f0d1ca13832907520c943d587af0fd21dc40af84ed0a32125450345c59d123a2c39c85d0818b478406244e9823e16a408790bf00ee478401082cd110a17642f3889109d20a4c5bc8d9b018a1322274c9bd093e3c720b8ce0b0e0e3812087c11f021e166c393410f823e05d42a091af0076150c29f807723c222540f08857012609341f191ab021e35f44c88daf1b6a196c3838baa821f149c01d807703c247842a091af10ae2254049824d07c646ac8ac86b10dca0d5426682cd0206043c0b890b909660dd4257826b09d2509c936832889d30b348f080770a8246bc01d81e110ae2254049824d07c645648d5826b020613342748f631a5a0b0c53741718a4e00ec03b81e123c215048d78857112a024c12683e32356092435886e5004205c4060883082e313348f082cd0a8246bc01d807703c2043c0818857112a024c12683e304920d5485f806d02e2066447a84e9284e26bc19444e9899a4784166810f0a9e15048d783b5023e1a2c60b8957027a1454a5d81630ed21dac86d85d328e213645db84b3173509ae2fe89b117ba305c1e98fb513c901de1668527016601dc24689548167149c16684af12a901de9af8527059a047c03b826b09d202cc4aa84830972171436b837123c20b342eb94c917be42e43258ed30455175e293895d16d5171613584e9016601dc29386b123c2008416686e5109e171426484831e3a176444c45c58042213c29386b10dca12e42eb89051b1a485a274c5270d62008427486e50b8a1bc4379885a8b8b13a429386b10dca0b3490b916d07e113a608f82190dae09ac0bb80770a4e478401082cd217e13a434b92cf12aa11cc446848909060dc4100904d10ea064c2a585c50dea133c43289e110d71ce44ea486587ce0f2c071802705862fb2430cae7109a30b2419ca730e7229b22e2c875217e478401086b101c6171231cc63910a221348ff883310bb0e8c5894851844e05be1d4816e909b04f446594708c7318e466783a3192518e61d4839b194d171609881930a96028437a8029087a171438d83cb0c721f44377829920e6386c7f281eb20e91f466ed8e3d1e0a3b6c783808b0fa118e65c086ef1bb638f40788ee089d3149c08f826b0d624ba401082cd12aa51ec30c85730c8e22421b9c52d027a04fc4ce42719ec62b9c5368c2d1f02) (ReplayFast.packedGroup 6 0xa340f0894728f60f6a114c1cb097e008411489471286092c2d185810bf20a34200c4c31715092e25f8229128e072c293824b051a0f6ca3d92dd17090f6e18684010a4e0cdc3369462861b12fc2638666849712fc11489470396026c29385f90c4e172c2d092e926ae1ad4186822b104e092c3048349a5961d02125c4bf092e026c263849d014a2e72115c6cf097e131c47242298396083e44a81e1097e149c2f288dd0452083c263892f0455072e490852700e617941ed8213049617540e585690b4a19d425a864c861b0e9c1d68cec8397149c2f2892107b6084c12586dd0402378c04d84bf0d8600843d388b71216222c00884c70bd6518c20485f9069213a443f81cb0b12127424b80a5061a1e9445982c50cf624d430a85f30e3918562da91ef2219102620482928497248425f834b118e23e42d486a10c4e003c14992cb04950f6e2f283db0b5245422f7d35f1072175a194c81910da0ca22ebc1a31a3e067a2e5c4bf1cde189a2e2cb57167516ee03a8f6c8b6f085c9c541ab83560afc53445af993633cc1d18490846708cc61183a51871165e1d88de887430e84248459593e205ea290c26d04c23cca12fc52104bd094e1298e008aff3cdc1298f3a8ae340a48408657210d097ea2f825f20791486a2f826d04a6406212fc2611ffd01de03b8ed704be3b7a274c7c70f1a1ee226ec0652791135e7748ee309ae3ad21c1c38312461b12267c5691215128e2909482892b160c2e08aca823f162c08f412182420932186ce831d220c3472240d981b2225a248c09b099d121e96581a10306296208fc4430b66047c2e7412b8132023c095443b8d420a4a1fec43b07fa01d40058a1487fb2a341fe8aa88877340457c8cc48873194c32a8fce880b0fbc93e90f887a717d437d43c38c9e436444d872e87030ed438a83ca86eb16542cb908a86e70dcc7e683071f550dce18e830320ad0d3e1a78df31bf20c1c6f8434f869e385c18e8e0e869f0c0c1858e24868f07440ea81e082671234312412f825e1f6409981a28677163c50f886c8653068c0ce92bb0b1d0c264008c3a85bb1e6449242d980922502150c62d13ea3d8212ed107090e0a8212cc25d105a09cc12c8e00859b334c0688b08855f1ad414dc5270dc909c67a98cfa82033fac8068eff02024202131c3a70465089e475822704ee09cc73042279b863ef20f5c8bd1fd907160058a04832306440e2826304ee400a0e2ce7304c222020c8d0051d32097c830411f8886207441087cf0ea2279c0528d2a821f084c11085ac820742040f5907c81e715ac95f40c78e6e3dea059ca350a5901de71c8e3b04a638da039c077023e00843588527217e01cc25780b3018e0b64372884f0e4e0024081849f0e363c7410b86650361031e03980c706520d1a063c5270d6201dc063935f059a4784039837104d6047c05984af217e21cc13886d706aa1a2c358863f16ee128c062820706e203cc8d783b507ce478ca3b884b038a043c11380eb06e6064429642279ace357c1818d64832312747b194a90eea269a079c2bb0dea18541ba8acb295e0f2c6488199027606440798227034a214439c82af14d103ce1e580f305360b7439c8bb085bb2fac4f980cf16050a6e1db839b078e0abc56a40f385360df41e98d2d05ba253a039c11f059a01cc079830901e60b340a2430993461a8a079c0730a4e21cc08f86b10e4a528490b86f10de61a8c2b380f307cd0ae632d865510cd0a6e64c8c9f24da3182119c3ad28b901ce29380210d620d3c0398891068e254a039c6b1069e133406390bf0a4e21cc03b91e1023e008416686c316ee37a4062826b046615c42d785b70c3617041b883c323a601cc0cc82b917be0f2c0c888ad0dde3ef470d90751b721ce45db41919ac23ae418d8ec680e7149c1668021023e42fc358807723c209ac119861b069e15c42e083c323a60dc41aa85c30b6e03146f4887316ee133426a80c726be0aec34586c30536064418491af076a0ae45da812509c211cc19d8bb7115a1bbc20287c50f5a0c940398e9f20f63f9c39c85ca86770cec1c08efb1d920c0c777438180e63b2c24a8dd486773c340398ecc86131bd49f0864b002e4a7214dc527059a008408f90bf0d6201dc8f0826b0466186c1a785710b820f0c8e983710b8616dc062887316ee031c9af81b112aa1224241847309724d84092819302e61bd438d83cb05360c245db86391df10c261e5843906120e6c1c0833b1df10c26248830914be2144157430988760c22248c739194d10ee7c08f7f15ad10e62fe81a5076e2bfc6578f8119450a6e3e88bb7115a1bbc39c90731c363f941ab9074846720a41f890bb032a06c2063d0bf00ee047c01082cd0d62149c063834f0d2e08cc2c08891105218fc1f890bb032a09ac0d84233818e42fc03b86b104660ca421c8725242e002430a42338a4e254c2b8811f018e1ac41a784cd0a4e21cc03b82bb23c20084166820706e20d1c3158b770b8237a401383c323a608cc15c91af17be4f841e580a319220a2414d82af08761c443838f0888770b3426791e110d50ae638d83e703120e6447a88c484671ac4063834f004215c41a385c1078604ec08f80270a4e21cc03b8b770c560b348f0935f06e2081c13580c50dae133c26690bf057604940cc819309c24a74a5c8017099210ec8d78173108e))) (q (q (ReplayFast.packedGroup 6 0x1e0c97f81df26b60c5483e866f1e9900b6830800b005a3f0a073c0791c423f0c48a87812216002c31580e702f23faa073d0cd056a2352002c0791c42002c7e1862b01ce00c413d8781201a00147f5820b210216c40bcc20720c2394c72d40e787aa37a425f84b5122102a6245804b128101e6005821f20c200f424880790446420203cc62b1ca5011623d9080807b016c7e18ba1062a00847a68041023a039c1ac81b0807341847e181df103e076c83e908126b60c5422c8496805b44dc46a400b9dfe002c01c8e211f8600b40f080930b2a40a401887830f4619640f44039805a002c77f9029054e3f0c01c8211041a4204830858d048e144a01cc02d0016078404990291dfe3f0c7f58059197a1e3c3c185952052077c83e8b790916115ca5b908105ce4222005c02d1dfe002c710803904f640348a0879b0f2208241fe4039801638840168eff1f8607241ea8223043e420410490610b1a16c47f5930f0f1e43ec01c892f0cce24c480680450be208f483e8379080e00f4404904f0cee0bdc5d040399dfe3fac987878f0f9e4184016803f1f860f546de84730172122c242907d007a106c20f904f088213549ad8315174200847a6811d0d020bdc8988199032e5094014838721da05e2005c06d1dfe00b47e18e21001609ec80691410f364394018c91521022de40ef907c801700b47108eff00163e240cc8f4d1f8600c402a83d500f242042c685b11bd2193c0e1935f038212fc26184b5016652dc03a803920f901e6110820b16f241847f5907d062a1d62005c02d1dfe0f549af852d001618ac7c481991e9a05648308221040e42047f58e53056e2dfc4e589d1201a2b44052890906ed00b677f8ea3112a01e40548e210ce60f546f4820b1fd64c3c016878e81532254111807980f241f484085b11f861634751889507aa02a471080eb00aa110ca5587a90ea62034093c5cd01af193c6f440a9912a08247e190811d4600d444a862b1fd64c3c3c787950f06203440f821f1f8642042c6847f1ca636a203cd081112a12ac03c821f1c4101e644a80790e9a442c98780d680f30f5475180eb066a3f0c02a858d112a247c03c8f4d0152035e1038fea815300d404481c9261e413c3c781270e7d01e67e18ea301d6015401a807908820f5404493450ade3fac98780d70f1e124c3c18755122a089c05484c88adf081c44a44ab9f8642042c68ea3006a225483084ab1c4203ac02a85751e9a15f403c84410ade4d14844457d9f8641847518035036236f43a78783298a24549ad8ba110560e3c0c488f08aeb00d418a81590bd253122b7d08120c216c42c686cb14aa1e2c40691488ac711049a244aba0c23f0c22b82091fd6413c18a935b092f4d147a6447b84163faa06bc059056e035a1fed30f1fd50b460cc8f4c85070a0c16840a988e602a21eac1c71f110e260d2835786c61242141d08106ae378c83e40e587860392139c8c704e60a342fc85a10c4e12fc47b4273918e0a0c139427782222052139c1990f0d09467328ede800316cc00085cc8387089c25f84c31aba4884498800d014a09cc1c493c904a2125c0e184b504ed070e04988e502f6011c3cb870703850e2600684bf12624f2425a866b115a204c04988e502f6011c6bb8d811b0636143098d7884a3089c25f84c31aba4884498800d014a184425a930704e619ac13b809311ca05ec02381c30076094213bc81307fa2eda139c227048f07844f8824e844f2bcc01187470e3202944678227101e1b1c2b14227814a09cc11382770986008c9af81b1112a0f6c30180c9048e087c76989dd0aea11ec03084ab05c509de383827707ea0f5467b4247804609cc12381b1014a0e241ea8563896a0b8a1c4c2751f8e37cc6c9870101d605ec46486ac84e7091c25f81b1112a180c1c2838907160cdc36d8221043e233c0b9819f0012130c3d88719119a1ffc1398dbb1ae631746b343d5919e4b4436389e91169091e0d888e311fe091c0118968848f22540d882470ad223f438c81d5014a089c2cb8d7b00462f941ea84b50ff9150e5db8409915a0ff639b82e284e71ffc13982771ad50f6e2a181890ead0d6601f808f06b104864cc864b0075027604e812087b312144bd43918b8220a21a4c56f0afa187c1a34015802a2b2a157c4910e661ce462f42659a5a17f2125c48b00962392115c5e10b59083e44a8921038e17ba0f5c371055d072e1b8927c814b12fc2938073039607ac052830d098e12d433890bf1222065400688dd07de083c2b1863c841f245c049893e814b131c11580a5041d08ae29381eb11ba072c03984cd0ce206c425a87b1044e003407183d90e3208a65db836f0ff9029604d83ad045207ac25f8497093a184405286711d4508a629381eb11ba072c04d807326be12d4107802301c6130c1f786710e32089c5db80b307b23eec1c8420f83d6072c25a802301c622b4338871883d7072c04d84bf0a4e01cc11484d50496083c1328895128e17e4a3d86270b96209c97486930d6a08ac263860926be42fc011819323964a4c26181eb13ba0d3c1fe86ad014a12d413288c501be2e043b383a704e108ae0e5820f112a12fc12585f90c4e08a44a384d528f60d2419b420f839612fc1158947041d08ae0e5820f049608a426a809b097e149c2fc947b0c4e08ac35a92e8849708a426a81cb097e) (ReplayFast.packedGroup 6 0x1fdc56f40058a5a273c50989a71436282c001c3c5083100061ea802d001a002c0008073096a038c0024001800600b4005836f07aa4d7c29684bf142a000484384c3141a00d429384b51372287433589ed227620ec3f6849d0eda3e840c0403587aa000c189800b87aa00b400684b5001500b601a80370e6e00dc016800307aa294201bc02d00060f54516800307aa2dc201ac3d5000600b4017cd9f13fd00b61ea8073000626aa005c0e3176e3bfa002c4091dfd000e00090871b7a000c81480051dfe03b47518f89032a42c42ac80ef1c4200fc9af83d50016127c25a84b30a96021441f85bf0e2e1912005c0032052001477f8f89038203b47518001210e0f546de8bb7058a0fec41280b720ee25ec332871b0ffa0dbc3244005800a07047c440058002421c1ea91aa8007000484380051dfe000c00583d51f1219ac2538b77001250b44d194b5195a41dc7f5900d03624f7c109814d05ee29148254005800a000c751800b1fd601640758e21042a00048438ea31b7a3f0c0d880350446087c840906100721e048858b3d23b241dc193832b20963d1c1c2809f1e3a0fa2001c00b1fd6000484383d5192240347c4802d1c42015c022906100be018c10b8049210200dc2d989411dfe06648708f4d0f2600bc0ac875100f61104221800280c70f547c4802d1c42011402f800b0002421c11686691bd1017e0058feb20c2015c0009087192240341428fc300be42040318eff001241dc154832d03da1e3c3c188a3062a0b42031cc7316f241f2022c221005a38841ea82131f863e240009087192240340058feb2102017c01b80d70089017e48a87812216205c8668e5f1dfd01160058feb005a38840009087192240341ea866b000a24543c0878b102e203477f812d0882157201ed35f034900b67c4800b0002421c016864f0cd212fc10f82152102418436690811fd616cc01f8001210e324480683d51f8616340808009128200f483b402d80163fac1ea8de9005900f68308fc3055201141968eff03de00f498940459f8641841968785046a4d6c18a8ba106f220ac7a6402d850a00048438c91201a0f540168eff1f86087c40b878520c21e049ad831503be3d3483e8457268900b602d84a7256d002e000908704123884002866b03fe002c77f80eb1d463e2400090870412388433581ff00163bfc02a8fc30416420448a87890ea2081c8308825018206647a68e4f0882110c726907c8017170c4998bbf03610016000908707aa19ac6f44003a1e641f2000c0050c560f540059029000238847c4800301e203bc7518eff011e01147f58201040a00b40329061210215c483b83f70b620a9402f827f264240343d085f1101644fc31b405f800a01147f5820521020004710800b2052000c0778eff01e23a8c1ea82d9015211cc83e89e70b16110c6464045800238840059029000603c475180ef1dfe00141ea82a3008a0b6405484730faa040a022c00b205200047108e81000238840059029000603bc77f8f89008a06d4175878f21f600140788ea304fe40344ad83790be20a8c04783d51b7a0b2c5bf84a50e1e124c1f5930700c6019c2ac850d08060cfc8304045801640a40008e2105d6442c3d0886f20ed000e0008e21001640a4002862b000601141028feb0cb20b4a022c3d50ae219d44ff4003800641840058403205100b607f8d270525000e0008e21001640a4002862b043608042b88feb05460bac88587a105050006002804507aa010c000935f16e90006005862b000a08742b89081005a3fac02290290006403414e85f105260f54220845720fa162c000879d08e60b62022c00b0006001402282031fd5011677f9029201a17c400285b5294a445c3ca821d101a08648409061015e10ec8444003800a00b47f58219000500b6101800480070014016827f1d46002c81480450f1e1d5402f8eff01da0224001405f80160014016804522161e8481482a320c218ac082907707ee0b3c10e8570808b40a42da906102da4c3c83b81051dfd00b60028043001640a410e90810b62086410190611fd600b477f8045211202bc40d910b02da017c83b904b070a23f2022c005008623e2016c00501561e5440680af11f24222005c00500160854710400b800a002c13c83d5005a41f402290f300f3130c6f44045800a002c13c803787aa00c625f8de8805b0014005827907aa085c84081ff1fd616d42c58443005a11cc4f387d31042049a016c005001609e41ea82172102084c83081ff1fd6503c75186cd023d002e002900d0426085410b81ff20c238848408feb10c6015c156800b26361e4c3ca8751101a00b483e858b0886173c72786cb1e9a231c844402d9bc60012001c0030009002e00282850472022c7514003814e000c01b847325e241f2002c0451fd6001444a81e1001636f401885931c42093c0164031808a3fac7c4800b000a04ac44a81e1068e36f40d9817b104a00b475b8e2100b600c2022cf8900160014095889503c20d1c1ea8dbd00ca137407081b3094200c633288bb17760e3c27c402d800a22548148fc305d644ac01840059f1201e4710800b000a06c4022802d01ce3fac02b88bf0bd60f540049077056a07c43ca87c11bd22bcc417908081cf180c1ea8dbd031901162da85b1008900b60028ea31f86039c840820b04423fac830802d0f1e)) (q (ReplayFast.packedGroup 6 0x23cc00184bf03b6077c0c4818102f20da40b68d1d1632340425a86f522b204f40a680e3129a2ffc5f18c7f035a118c7a786a90ef2483c02287b50a0a51ac19888c505b60e620b6c73702f1054e4798003097e076c0ef8153030205e468d8b1719fe12d48ac813d029a2b745fe8be118fa4ddc15f91cd02da13b43ae8769102203dc0f4c12501464b2a0efc18102f24d7c55080731f1d076e0da818103b60f8c68b88f30019076ea23814a82db05e41af816c83930f1492b41b582f206d40c087391a3906d60bc873902f201cc39d8d18830306040bc836f0e5a34520d5c36f0079065e1b1920a83031ccc0bcc1ab0a4e05e48c689f682f306ac0398cd102f233140cb814d26be2a2c0c08b07027a2fbc0d9c0d124ca18cc8eb41ab999e065c0a68181160e06ac4fb80d102f24d7c5458cc5199a118c09e89270aa21ca439a8cd1199606cc90786b70d7606d4424849b0fbe1bfc5a48617001506d69af8a8b199a05e46628181160e1ca4668813d032e053423181ab13ee03442a881b3241e1af463583610d4e14140be817f0a96324c2a3890507320ed416d92508367065c0a68179198a0604583935f15161ba437a8c1d093506ae9af8a8b02f233140c08b07199a04f4a5682ec832f06ac25a8196835701cc25a90d1199905e625f8ccb199e05e425f81979f3e332a0c0c875030106361d28000830333342bb800d21a105e639a8073199905b61ae8a9c82b31cdc58b807316b105366638d09029a1cdc683414d998e01cc685836f0e66341209fc13f118104b670e84751ba104ae2918fb8824f0e8c54b411f82b23dc40cc8f388233135479c936b0232294c80d4105a6be14dc5534103827a467a02bc05710f5040609e920a81ff008400b800f25261882073d0bb0361029e96280a681af024c2678248815f394c72a40ad9e02195477e40ab8b061bdc42d87bf0d65023e1d68319011e0002053d14f067a14c204fc89f120e17d42fb893b0a95022604480011e6a095c79c408fa006095c80f408b8116094c705408b84c209b46fe40898a4215fa042c46927c9019e246802280cb0a3424681e080c7061ca33405f80be392c7a4405f80be3cb41828faa80bf0c6c7a0405983062472024c1a328b2237a01cc2e9075d000e9af852d001a12fc2618003038a0dbc5068a15135212d450e89d1000b0f142354003a6be00e403984b50986003425f80030e6e22b4002403980e612d401c860709864d7c296800d097e21a44fc8a0113f626844fb851b027a00dc24e851d28860ec41da80588073130c9af852d001a12fc01c84b500e601244fc89fb134227dc2a189c708320f441eb89ef22b22792024c03900e612fc7d4803900e60034355803900e612d4261935f001a12fc0248a1b26be14b426184bf001a00e425a80730016012450583f500b3150c20c40498e6e000a01cc4c326be14b400684bf038a0dbc5068a15135200e425f800d038a0dbc9af852d135204f42618a0d0a3228c46ae84b5143a026c1d4836300920494408876921b651bc4e840498a3a07149af852d259606040d082a1057605f43be4039893a1f2c04d403788c610cc265854d082611da01ac6631fb900b62f682a30159002e261935f001a12d403984bf0002002c7c186fd0e0a00b401a8a01152a2c446718ccd10a6034424d8075024a05f452381a11aba33aa01ac4b5001a4d7c261800b000201cc7c184bf005a18445688701006a14b44d089fb13ee04f401b87ed176e2da201bc4bf0eda1fe43ad849d0a3a06040928341013500d625a800d26be130c005800100e63e0c25f802d0c222b44380803514722a3c545923b0fd6174c3ad8a911aba2e1428e8181052e0a4c44a865d032624145c18da709c500d625a800d26be130c005800100e63e0c25f802d0c222b443808035198e00040718bb71e06224c8ee8efb082611d466f8d5d1c7500d6000800d096a4d7c261807300163e0c25f802d0c221c0438286fd006a2c1c03a8ad1160e00049af80731f0600b430880e3176e3c0c6ec8a4711262c347b58d5d0d6e4e1c44a4035897e01cc25a800d26be130c0168463027a1554068849b02fa05fc64991590dea038c5f7920f1b022b4435b94111dbe1b0446287bc805b334c4fc8cd9161233142aa8a8c8017130c9af800d096a12fc005803b005a1cdc01b803501c622b40028dd9149a01145568aa700722902022c075163234246808039878a2afc5684037805a1cdc005803b09864d7c00684b5097e038c45680371dbe00146ec82bf035601d45ff402d801600ec261935f001a12d403984bf0002038c1718003006e376401c807514ce2aec0168aa480732ff468c8cff005b0afc308802c806f00d476f86750806089477940359da62b4410a88c302f606c2001c2e30005002e261935f001a12d403984bf0c56038c00582e3006a00dc001c52d141228444d28a190006273201bc62b000200dc53382bf0cd6174201bc037162e2ff467f8d07027a118c24c920d28dd00de28c8075006e301459283c50fed00de03a85190866320c3f687f30fb61d942238c87285e11d46014035945a304c6a38abb1a320afc4db400b896a038c25f864f0e6e2eac002800b148229a455681ab154e0f1455f802d95a23b7a005c73706d2146c315800b17fe2c6468482bf078a4a9c41b400b80ea19ac76f83fb057e) (ReplayFast.packedGroup 6 0x403a046c0eb0a7a293a02bc00d000600c402b407b920e00aa02bc11704c500ae02b802b001a37a403cc11710b1015e018807100aa00cc00684c70986000c022821300ea0844059935d20be015c82e4071842e0032015c055001a08a4059802b1bd101560ff800c8057045c01540338066003433880e1006600343388de8806700346e8800104ea37cc10b8e1f0002196c0068dd104ea37cc0ff8031025a084c70c80b30d9a37a426091e11a5d00c6018800d00aa00cc0388031001a01546f484bf0986070c007804f25960912038c1b103fe084c0c880b31bd100c600680550062012c02a88e5006600ac0cc8e4d001a01e402ac033001a071c08981a3033e378c1ed9358806700b42448624805b19c4006c033005a00342478625005a00cc200800c806b117c022400d806600b40068e8d098e00360018033005a00d40068227008a130c0168133006500d6246866d0c4900ce01680bf023e044401a82050152077c113804500aa00cc25c940e80ab02a4016811f022200d410281df044e011405f84b905b100ce0548ff304a202347028055017e000c67e81cd03be00b408f8111006a08140cc8119005a02a4702805503be4094019811f022200d4102822700f6080403841199c0a40940198407204e1d343a7873d0f9e046420e41df9bc6047a054c02d023e044401a8205017e000c00680a90916092c12880ef03bd044608f80bf000600b46d78083048d00d610785bd041e047c12782551bc6409c7ee80010222047c05f802d204a089c6e58045053200d416c84ad1491095608f87d50059093e0008111023e02fc001802d01de094405482478faa0032107c24f0059047e123802c8223381412b8dfe817f131c08f84c5008a00b405f811104da09da08fc02d017e04440008277173e086c1474071823e407a016c071041e00b2129c3cb07ce0e0a11ec6f50312211a038c071005a0386260862480e3131c016c003170200b4487800304a6095401684890972011403a84bf26be099c0d2828d0b4a0a043e4893d0c6a1d2c4488f911ef900b60018b810526236c000825504a60a0c25c84af008a0384038823d0f620a5c16480f11d4a3a74389802c852f40ac81185ed0ca6396212ac00304a60a0c5c08255052602640bd425584aa000c5c0890f0519095600186250fca0952141cdaf01e235ca133c22700ea0b240d2425584a619b427484c3008a43cc113844301e23a7a129ce051ba2094c1338255000237cc2af8dfe801b0b2415e82c5001a2fd213fd1cf0921077e00089c504ae503c6ff400d858a03a40ef8e1d097e12d4261800d126201149838cfd1bb235641668ba50826034466f4225897601120efc2c903be089413f84b9008a01d401e427f81d224c44a0935f008e06941488075260e09be2598044844b077c07782c9058a03c467e8efb1dfa15642218045097212cc22f8cd719c210c48ed84630fd61f844708cf283bf03bc16280e9097e24c425a84c326be00340228d5d260e01d40ef8efb08262a42005ce490ce2002c25f84b5098600341128911008a09046ec426da1e6098e6f28f8708863e12113ce05044e409a129ce0504de374211ecdfb1fba03c473641c3a1e648f48ee81c2845306c410981908167131c0594225800612d411440b3896a12fc339835526be00342618045016643cc11640b381c6000c339864f042219c43358001044a08f403a80b304833bf42218efa847b387c2c38dd88473381c74380eb1dc101fe44a85a100fd08d61f3839306a108ce0c2863a844f110c81242259c4641fc2219082842337ec7f384431fd1083681284a9206908261f383cb0f99081e1198263058d07ee54b83a515010716a258fee836b1044295407f912a4edc146402f80fe0112001c00300e6081a001c1b5005e07ec0e281b50e6a000c4ff41c580e60712103c003135507ee356807303f500be361802e83f7000c5148f93140500be00190d5036a1cec01741f18a4a0112017c003005d07be8ef849082970f8c0a541b5800606d45178a0083db090411f81fa83bf27e403a8a8c83b7130401184af01c506d63f18073144d050e261804480d3017403481431ee906be1cc839705de0fba0bcc1791be906b65b38cf68107133404190f0830306047c58f5706423c820c0c1811eb60c7c78d4181863a0c6c79241799c260c0c70f416d897201120acd3f70895053623184cb0a22104c58e860481774b6482940a585263bd41464045814a054c0228b19008a05640bc4045814a131c05d8073008a05e40a68ca50e6e329a0a6c003017612d40a68073097e05e40b684f30e6e33fa0b6c179017612d40a680d10bbe1dec3f7877702fe0eec03984bf0aae340468c935f08c64aac54f862b11f604940b686e927c24da49fa8d0e82db02ec0398d19036a4fb463f87b7092102ee0c0816d0176310a0b6c181036a345c58d8153898e003205dc1811a3a05e40228ca9036a345c05d8737190226e468d40a5836a02940bc404582f201140da80a58302054a022c045014a06040b6831702f105b625f804502f212d403984c722b206bc0a6800302da056458c416d82f205b439b8cff17c22afa0b6c1791a022f8c55f4045836a06040bc804502a7345c03990911a2501160ed88f3030201140a98073096a30040c080731636000c0bc80e315a226e41f7946a808b)))) (q (q (q (ReplayFast.packedGroup 6 0x4f41b49159197605fc8ae83bb252201d409281f104de05b46a18d3101a2118c4478abf241e10c400a93e081d303a4922429781d23352147c0e91779037e07480de81c703a407140039b3a000a146c4c100050a0e25b800284ef131c0014115822a000a0e3c1c7000509d62bb800283db0e140f6414d8a9e053201bc511006d09b60b2859484bb065412e414f8a2211f2034c14f00d106be37b81ae84cf0cdc2b042658b8a33ea0f3c1e71861095e4e98b1084ab456429d408b8116002a128c6b50945093e04d83088497153417241519162002a00ec01d00a9052e0a8814a8213012c084409d871a0272031c0b900c5091e2c6837480a7026c02942418882109a11cc441085908a62208428808b12b4022421188aa0112107c45700890806228804483d3113402241df8bb601120e6c5e30089070e22780448373117402241b588a601120d4c51f0089067e21b8044832f10d4022413f8a3206e205ec0ed017a456439b85fd01da01cc0af8025027e4964606413f817a4d7c0d280ed00e6057c01280e90ef21dec3b687ef0ec604fc02284b9096634bc8698d4123b613b46069283032307a4a0440bd81da057c9af81a500e6009407487371972124450783c6804b000c0af80ed231a12dca568073098a071c26084ff27aa01140128d570a5e350c6a68445017a18ac5be40258006131402281c7098252b49ea84b70e6e35046a58d2f017a258c012415f961e2ccc076873700e62cc2076c19703222d6c0c880ed032e4d7c0d2815f0a2a0f249af81a50fc61cb425784b91a860efc06887f6832303b40cb935f034a057c28a87e301d22cd425784b9158635140228075025323641fc87f681db12440cf85fd0fc64d7c0d280ed00ea0114036819702be1454094926d0d1a2ccc6ad8d310ed61cc40c8854d0ba6355c34584db0bce14240da419f8fc64d7c0d280ed00ea01140cb815f0922067c5998d5b0e6206445668d56833f065c0af935f034a52a409e8b6282c70eac00540ed832e4d7c0d28357032e4d7c0d2815f0fc6067c0e180ed16b6065a076c515027a0f240b187690ed6436c3f094710352034407685330a721cb46988d4308f2104c13741c3832e4d7c0d281c302bd067e0cb935f034a057c0cf81c39ab626bc248419f832e4d7c0d2815f0a2a1f8c3968b331a6204f41e48163203a1da43b78d4321b61d8c2598045027a48247d181250146121c0d0817d0351065e0cb815f01ca13549af8c8904c9065e0af8cf326be0694587813d0fc6011403a827e82bf4d7c3f181a502be2c3c67a8ce90a3a03945c28491032e01140cf84af19c223647c086b5137d067e9af81a5008a146403a84911ab2067c0c48185032616bc46b93611226439c8798de0833f069409e81a1024a05743b490db24ca2fd20cbc1a5027a12e42598cd719c206cc5fa415f96ba057c5a58d4e82bf12440af935f034a04f43f18363032e46243bc80e50eda467c02285e719121abc2fe83eb05e60eda0cbcacf1975057e9af81a50fc6067c0af849106c612e4257804511b2070a0afc491033e4d7c3f181a5027a0d8c0af8045233e1da486d81c90e5a303a0afc19f0fc6057c1d48b5126be06941d48dab027a06cc607415f833e36ac3f181970966070c8e68abf0ed214740c48b4500024d7c0d2819f1b560d8c3f181970386057c07241c38e5a350a0afc42308821474266813d01d20344787947109da1dec0af87ef024a1cb495588d725964d8432880b722ce417c77e86d322d6037a0cfd35f0fc6065c0d28d5b09220d8c0cf8d330aa2070c0e681df024a4b2c9b080a3082212cc2788d4483bf4d7c0d2813d0fc620442769377169d07369af87e301d206943b490db28e212cc56141c3a6be069409e87e3008a467c3b490db039230420cfd35f034a1f8c25c804511b212bc6a2419787920f146084191827a1dd40cb83c90a9a34ca09dd0c10276483a0a4d3b900ae0f8484b413382d61882091c149024504b62f38044823f0114262800281cf0fc407341198472046407780f11c7904666e980ed1bb5045e1c4836682270ce4a00411180aa0fb43e6410b91520004813825720150426245883481f30e7400540e186e641e47de830b209102fe07482bb176e03e2059c76d0b222e4c0ad40a981a248ec46c84190fe60fdc3b28978814f365c58f4095a0a238442219052811b0e0402a407b9bd63b047bb4049904a012203cc7291941015e0c4839880ab25845bd903917c900ce22184e8806341ac82d8307208100b60e881a3025e20e419d85d68057002c5c0827928cd003604a83d8801700c4016802b001a044c005402d801a00b43398de8805b0034089802b805a00346f480570056003408b80a680570154019807900561fd40758003001a045ca03407980ae003497c8055005a00ac6f48109280d0156016800d00aa01c60748de880ab003402a800280af00ac0d8800d00f200b40464055822e3942016c02b006600c4016800115e6233c261804508863a7c13a8fbe805700340158671011a015401980311d3e01c47508443098a011202ac00d006601540158057042e00c4006807b011a042c120408d9bd2003203dc5a5008a37a4074810b097a3bec77e8ed10c4624b417f8ed9055a3c0202bc0330056169402a800d01d6000c03d8071022e015c02284bd125a3d7c04682b70556) (ReplayFast.packedGroup 6 0x9bc0f190b900d601a4031c0730c91018601585ab00a210ac02ec26f01c500c6149802d0056484c2d58051085606a404181d10c420ca4373886d0262090c11f8099219648fc645814303a20174031803080bb078c00a403184de2e040028015040e19240e0871b02320dec381842f07ea0f44589402da5e200ae02885ab03a220940158017097e005401688f50062085410e802f00c2017411c90c127fe39d4445861903c6192c1494031805a20940d18489038e16ac028802d11be060c41281df006223d425f802b003212bc0b6823909ce439c0fb813f0e1607d209fc01711be060c41288f503a224ac149821303fe09ac11a813f01c907de25793af00e607d413582aa83eb005428586d103fe045632481e2806320940ed402d80564d7c8e584df0ab6071c0e0935f032600ac8e584e1097e00542d58051010607442448481095e152c0168215043a066c0f18683054900b600c8017104a0744016821303fe16dc0ed850b01ca1bd4344823503ea0d6c1e5803100a500b60718293002e26640e885830dea07e4072850b005900ae25f802a810b001409381f680c7222c016cb5f04364582015c051104a16ac0e8862102da08e4436802d0b1e4d7c0418489022a0aa404280630056071a15ac005004e079c35291ff15cd00ae0e8886d104a00b4149823f013200ac0028293002a0704257929d056a01cc029842f07460e6c0938f7f19c90ad60728ba706e2369208ac0e902290aa60e88051104a16ac310816d047221b4244802d00c60a4c04c823f0486137c2c78083051a0704257808505520aae02a83ed02310aa600a88070f8628942dc81e280c7209413c81db00c50a9e40380e4854b42c42df858085470f840024299896a0a62150c31d07650a66672935f02a62a5c46c8b1284b3386c2219072846f50e484f420785860b2c01383a317f107de536839f14e507be9af802110da07e421e819b045a3bb41bb41df83e2147411c41b7800206dc7d682fb1f6d06de000830f0606410a0cbc19703be00d20d6d159000906ae25a801482af1f6c3b68156834b013c2eb41918b8210320b7ce49028612d40718813146a01d412c803f807e03a400b828e816b02d40d6416196c230e20afc15f07560eb4618415f99ca0e9c62740bd86f202f2093c00502de049a097c1e3018d03d625f8014818f19d400a408186e207da03cc6b5227a3bb203bcd7d0eae01da002c079018e0204399800500e6330a063c0810e7201e60408079000a00544dc836f00e631a2040c005018e17940408014818f001403c81eb18c101e603c8153000a01cc0638afd064e0f3c0638079000a04bc25f84b501ea050c64a8c9701a21062063c079000a04bc1ae836f00e6054c25a80f502862c1446c8cb480f300140398015018e01e43998cc2818f0014040c07319421cac64f4005818e0014040815f0e761cdc00a8277028612d43a28cb2800b057c00280c70e6e319a040c0c702be05840a9808082c32c0c063873702bf031c0af8b0102a627220afc0c71392031c097800518ca0d7425a8cb10286236413b40798e720052002c00517d2001403c8015032232fa03cc079000a2c0406383c5025e058465584b5028611ac658400582be00540b08079018e12d40a18005018e1cdc5814005825e08dc39b8cb3000a2faa0b0c4bf002a06440b08cbe83231ce40634161897e00540afc73b018d01e6a6d807881bb071c5c240c781ba32740638c9e81bb3274097814302a612d457e8c970aaa09da03cc079193e04bc1e1801502a612fc25a836f160a037465a8143015209da099c003034501e603c83c3002a0dbc660407980f23272097d35f02bd020639d801480fb020403e8133025d057e0af8a8103562a240398a850e6e2a1a0afca8102be1ccc544415f950201cc39d8a84827f20949f0872081eb071c85f40bd840e002a01ec825085500965688015807a009405e801503060704148802310e621d45c28125014614040f8909f036e01d406480f502c21d7c3b08d4b0ba61db49408f291a5e17f402c848d07be23f403885bc822f0d1434282f4804b009466b8015052204949af81a50382124405e815f00ea21d45c28cf1022e33a409f84f50d21057e0f8855a829707c44394025802a008c148804726be070449c8025017a016405c83a1112e002c02d80ed81d205b205ec2750029009600a887501ca052c00ac15f053200542fe80ed00e6009405e8d5703de32ea012c0ed00e60a6405e8d5726be0694012815f181e07243bc877b0eda1d8c0c89348853303b4039815f19e233cc14c8cd705460a840e38c9b258a2e142ad80a3000633a40f8861127250a8e5fa829919ae00542fe80ed00e633c43548cf302be050406783d726be296c0d292590eee1de43bd87e10eda1ed43f787630206246c8f98333024a09bc670829d12324aac64d92cb1a22467214cc0150bfa03b40398cf102be0a345fa935f14b6069492c87790eda040c0b6401581da4d7c00a8073022d005600a8cf301da01cc0af915919360a8414c935f1ef10a860e3855b170a07c4141828d19d233844b18cd6853300540769159193633cc0398cf102be0a646708555053a05b466b429d8dda3d9a14cc15f01da01cc00a8cf10a36456464d817f1b32033c854807504dd005607686bd00e6057c01280bd1aae25bc9af81a50a36)) (q (ReplayFast.packedGroup 6 0x5c2468045011206741ed85bc811302e403e808911720922044c48d0b7901160e08017091a0d1c022890d01da038453280890222082435e809a811306542428089035e1dcc2fd808f054a026e2ac883e811f159c04b84b10c99022637a8664808b005c05c807d03320114076848d01c202245328195068e121406180fd022a048c04783ef0e361dca047d3b90f9a00ec47c825f116e0864047809b012d04565328203068e0444104883d0d7a199410c871b06a503f60cc8195037a062c33290b1070e1c6c4b9404581860a3407e805b0b2601140df80e881db005c24680b900fa087409740e1802e02e403e821d091a18a4097407d84da019200bc28d022a01f40c481a1008205ac070806504da005c07640e180fa062425f809f01c101f6140828d00fa045c00b800f01d9045e08a8245069a0a4c10e8117097e027a08bc2930a92060c12984bf0ab21f2469b93ed01c904560d1885911d1044e281850709f636c44cf899110463642084c25920e9041e0f6835081c3217c14940db9116176442d812d2446103436a40b186f247fc42e8ae6815708fc00240a1907e03a204ed2cb0009013e44582a6807709c40dd8264805f1b7c372834b1115009e001816d004e00bc01385a3000609bc08f81b510e6038c0a1801502da0844107861f013217d42fc803b00d63614789804f0cc23d1404e403b8b46187c2fa803b009e1c8a04ec05507da40c41448078804f000c0da88730286005408f826f0422009c02fc0af01c6017c04c8ac51e2d026651e87350e562b7403987fc80bf038c329865b0e0e28f47894027800608440b6814304de009c0da855b03d2083c01489590c9205144d1805f0f861bd438b8acb0b8608b404c811305f102660018143002a06d4439826f0c9201cc014816d0ab60844013805f0dea023421f8005028a25643e185c30e361524217811f01c6026437381a104f60df432d81c5202502660708052811b001421783b907a22c4c39a825680bf36b40d8802d1205009e00a84cd00be0514084802680bf00ec0358dc70cb63712027c5a3005e0044884403d83125042017c5a3020d009e266928f03a500462a481890161000e01480030b461224017842b0482008c0078011009e147427392cb27c24f4c294802725da25a43914027a7c200741f6803c8007000c01385a70ac600bc9658003004e158c2d3802f0342061c0c293e103a600a40d8829112060234030896900bd020e7548f0901d6389a03cce291d5603ac785406b915e1ce409a405f8ac600f6873805f005500be025803c800700a400181c7051a06c440c92c50346093402785690855009e9af8029004e00c401181b1005e03fc2ac807903124b2c0278139047208a4269811d0ace167424084bf095e152c3a1895d002a1bd4057908f00d60f0c1fa87031a6e09c203cd3bd049a0184300823107da0154035c0e1005501860ea864b04aa09341f3856901b500c60258825045100be0d281a280570abc1274027805e00a428e84e7009e2b4401588250902109401881b1004610942578481002a008428e84e70416088403080730c9201a401381730c0202ac6d286fa804f06240c98055004d01a604e867902e5018626684210ae6014c1f98bdb047500c60188b84804f0fb407080271f1a18bc5194031895e1474273819302e620940d886010046005428e84e7026200849af81db006201cc3e188070dea1a240f7801701d201840008053069e10bc32d807514763bf2030c2b5069e01d4093403180620e2c1f64031802a192405786790062015407082b48063008411f858310da07e427e80e4805700bc56880150a3a139c098804f005210ac8b38567006201cc01580230362456c1289463015e423c1f7806101c21c0c1fa827080c31c0c0b040318a3a139c65b803080a31bd40a44031805206c428e84e7009e10ac2b5802f15a2459c00a8131099a4d7c018800505ee014c1f9821f07860d3c03a93bd085e049c7bc83b9015e3c74070403183621474273813126be08fc0298015006208ec1e1825506ed00c617a915901c900be01488ef112a012c21582290b4e00ae28e8cb709cd00a602885ab005610ac0a1802f002a00a4142828b0b560144015842b006201cc137811480bb017407786611c5901763308f108063020c2d580510056484c215802905160a1400a802f04de2e140f181991b5a489c272402f8056322a014c029050e00ac0e880510b56484c21580830062050c08f802303524e7c97691090a9206242c78193011a067c017829f00f209bc1f380e3023100c601592130b56014421581a90ab500a62d58051005610ac014811e805b24140c4895d282100a601585ab00a210ac011805d005601442d581d126be484c215802d006209e4109821703fe0b5c00a80610052005c31086e7030e008c0d480a108da11842a2846f0dc601a41538005004600540f4806b0c92014c21780990002196c9cb409987460e6c51e8b1302763392035c71f078501a60c380a108de1514236802b00a216ac0e880172426018421581a926be020c4a2818f022e07a41a1812a80c3006409886208053008c0d48029033e09bc0718eed0a1601840c492cb02aa1bd438f840f02e5018600282f107ce0f2c1be86e506b6196c8334031805a00ac2d5805108560a4c018819f0286005401180611916) (ReplayFast.packedGroup 6 0xb4002401585320052090c64f052d046e3278e4880e3193c03841178c9e4b7a08ac1430029044e13b801480af015c002407f8c9e01fa088c1ed0009043e1b78014814b193c052410b8c9e0daa07fc64f1de903f6186801481eb14a400a40f18c9e0d22076c64f22b503ae1bc875681cb054c00a40e18c9e4f3206dc64f07e1035e327862481a72d3400240c586f2229a061c56d000902ee1bc82f28173504400240a18c9e116a04fc64f1689026e9628004812f193c04b408f86f20e4a045c379296502261bc93048103193c884407d92ba001203cc9b9002901de327912c80d7193c86f406786f24eca032c64f273d018e32793aa80b7193c9ca40598c9e4d1a02ac845000901461bc882a809f193c32440498dea0012022c6710029010e2f280148083193c323402f86f2093200dc64f0c8500663278644802f0624002401386f20fb2004c37907d1001e00b8825002e009c146816d26be00240098019000e186423385dc80330a342578023001212fc00a80170c3a2e0c0a288950446017a009c01b002603a2003c28d02da12bc011935f0012012425f801500320aec10f80070ab2149c96280050132019c0228ebf07fe3af2003c0090032087c1118215002e009c0038041108200bc1808052800f05b4146935f001200641118215095e008c02484bf002a005c013847301d2010c13e804f018a02840cd84d1000e1a6c04c8d791ad2091c12d404f897e013a021c009051a05b49af84bf002e009c2ee853f00850066004801900a24d7c28e85590bad01460048019051a12bc01184bf002a05b49af804900a2010e02780a08033005c0208043003101460288099085e0b0c6be405189a2216c29a404980b603a400780de8073034c0678b0a8013002425f935f095e012401c805900a206c4072915929420ddc45040518072008402480550312005c47a84bf0906187430c827d10f215cc02880e480b3008402480550312005c47a80230a0a0164241861d0c3209f411e88790d7e055202cc017009223d4004803900b2008402a84bf004e177423382a7021e014c11d811d26ca039202cc4af00460a3425f8015002e19f4368861d028a017a01cc021009201540048189002e23d4011802700b21774233803912d6222c35a839524fa08aa01cc017004e17742339211097e002425780730c920154011828d01c624042ac88f506f20054031822110b61b8433b8681080a0c9c04c806b1dee3bc47808faf07fe00e2031c07303d6101436e405980e6008400b84830c3a186413e887902aa17640f54055895e008c146800901c6062425f801502da005c01388950906187430c809910f2015403985d90c9201ac6ef4055802e186430e848303120054013828d08e60394217823d0dea45b440382c30225012625f801526be008c257816d051a015402c80e30091016600282bb01c600540298067013201141cd873b1f66376202ac4bf002a008c257828d00e6038c324805507da01ac03c404980c6001200cc92b00c9002625f801526be008c257816d002e009c14681d100b21564004804911ea4f840e993610c3a1864143800503ca188400c888b227a018e5c080b1010a11240f383a30736011200cc01500c61a7c00280190b92007c3308226803f4a8461b83a319ed006600280190162021403a88551c1238c40f382cb05f900661138e1f01e23a82004c0590ab2005c0138019050e17742338009003b07445c1888b04d5002625f84af26be016400c8017004e0a1c9088217245209e40c9804d03a20054011828d1706084c0ff8009003a51f487f9356803b0e64002801d046a020c32d80ba8033013402c855926be12bc0b684bf002e009c00c85dd242214fc233801f0436167c03b92df0b722274271816680ef167c10d804d03a2222c370889d10b6075c34b81672396036a031d2df22da039200fc017004e0064149922900b2064c25f801526be12bc0f190b9045e018c1bb80e522b2048200cc059032615640e8935f004612bc0b684bf002e0a3423288470102006400f811b023a037c03e80770b7210346b6888c80ef0a3425f801502da005c01380770cc219646ef8e2f01d63aba03ece5703222b2a03bc28d17020164423801702ee18742ac81d1097e0054257816d004e01dc03e80eb1c1237f4701865506fe38340028e570929020602c819326be005c232884702ee187402681d10046009c09c93570cfe1a744468073010205541e9407d9b9e270c2218e8a80ef375c77184431dc9016600b891d034620e41194009851a038c11b800900b1019e00a87390e6a3de458885bb19c501166728b1308922a5a019c60d0319005e1468017097e01c200bc03303a2005a019c065006612242468165115609cc9af935701fd00ce0328895012601f200bc01701ae217a00bc01700160114244848d02a20b74033866d00660892033c045002e12340a8848d013e0a3400a82c902da12bc03a806703124d7c0718a3500ed011600b800b052629940448045097e0eac07c8015000a062404582610ee61bd42578649115e3ff2045c293011212fc00a8a650ee61bd42578649115e40ea044c28d059203d2022c293002e022c532800b051a12fc022935f02da1dcc03a818903f50116149848b041a005c045800b051a4d7c0b68075088607ec08586f50df21bdc42d80e4802f))) (q (q (ReplayFast.packedGroup 6 0x154c5b4913b0196033420a84170b6200e40218b390e6e2cea021c007005a01240d6927d00ad00e600393af0d16124407281ab01620c8c19281cf05c20b7c0ec856501ea17b4482800102e64b0c37880668007001c28e809d08e203cc00181f301f100c60098025002a002c08a80e5022600c4092809d034205f401c4031807e01d402180311655010e39b836924122cb201cc115022601d40098025002a03940d5803f00722cb451e8a46807f001c05340398e6e1bb40a68b2a802700940728015022a2c4c0098073162a1bac56c800700e62c5458483e500f22bd2009c00701ca00940098b13022a4d7c51c8519022601d4584801503562c4401c8729099a2c5401e8977076a340c56c4013800e04549af802501ca28e428c811300ea2c2400a81ab00262c4401c851d007e46e42e386cd0d8e02cc3f68761108644ec05f862b018e181c58980b10aa2524a01fc00701ca045400a802502262c243eb87e9172a2b6201cc0071612044c586854d0826053c20584d88063104c0a79280802701cc01280e50356044c05880e3077a2b6400980391df100960038115002a10cc0058113004a00c428c813d10a6236442a8555024a0d542e3809d02fe223c1b68cd90d4e0a6a018c00726be00940188a990226005408a8a8d24761fcc3bf80d114c218cc1ee84f68063001c0898015022a00949af8a8d24761fcc3bf8073152a1d1453b81ad23762982012c007002a044c068811526be00940188073008600fc0d685df0ef61fbc5b48fa50209010e00384330e8a0f040a09377154900fe53e873714f500c60038113022a0054012810f01a24d7c554923b0fe61dfca248a7f00f22af2012c0d100ea14640944015800e005408a935f0356044c0128ce5151e334c03a8519027a00c40398ce3007e010c3bb87790ba61f6c3b688e70206057466f86cd02b1010e0d5933117e100fe01881ab26be0094547801500160454089809d035a04945f88c6f019e0f5c4264031802a06ac9af8025151e04f408a8519022601d40058ce700620274092815d0ed2436c9328bf0806306ac0128ce519ce1bac08a8113002a4d7c547813d0a3201d40bf9495171a1ddc3bc87bb0eda45f42484025802a04549af80e50356044c0878025155e01d428c8031292a1ff43fb4031802a043c9af81ab155e04f408a8519022601d4005809d024a05743b490db03923022012c015001604549af80e50356044c0128737155a01d48ae809d035a049451e8be3109900960398015001604549af80e50356044c5558025013a06b40928add17c22132012c519022601d40d580730776523c3fb401581ca06ac585810f165201cc1e6400b81ca06ac00a8031004a002c5934025800e00c400a81ab1a45002e018800b033204540129361002a4d7c07281ab02262ab469e8ce500ea104c0878d4900e6351c1b4915d0b2206b43bc8a3d17c651c2018c00b033204540129361002a028c9af8113007e03440188043247601d43f9876501ee092c5594031800e00fc00a80a3022a044c082803119b500fe0038015014604549af80e5007e2c8408988d300ea290201fc00b033204540129361002a03945964025800e012c114842b0b4e4ffa00ac00700160664051811501ca06ac089801500ea1464012803f16162c244698551161a4fe48e1403f800e009408a8113002a01d405180e5035600fc1668cd3190e15ec219875d0a722d4a01fc1150226005403a80a326be06ac0218045007e048a022c113022a028c00a8075008604f408a8113004a005403a800b033206ac001936104fe337a012c007022a044c00a807500160664051935f01ca06ac087806d004a0114018807b1a4900c603a803080f7044c0d580a900064d8469f87b30921011600381ab16462ca44698b2f00064d82012c0070226045439b80150a3201d40058199014603940d58073004a2c7c592855111a6470c9fc8b2a804b001c039811300ea06ac0128d21006315ec21980310a724eb2012c073022601d40d580a9008a1de43bd876d0ec60092022c11303923012018c0750fda1fcc3b68765004b040c20180fa802b002c0cc80a3022a4d7c07281ab022600c40878025002a0112036c03f02c501160038aa914862abc021d23b236e490a012c06d02c60092018c007151a28e4547855124761fac3f087f10822104c9b08a90804b0454036935f01ca043c00a8abd148601e40218491000629fc1d483c107de042200ac0070e6e04549af80e50356044c0398aab147e2a9491d84f301a21fcc0d6877f14f62f84a60400b8016009400a800b0182206408a8b85217e4d7c07281ab0226124434f804523963c7c0c0803104360864131404581d2037c67e4015802a002c06090bf170a04549af80e50356044c07184910d3e011400b80d322be472c08e80e900f61c0c1838a3d1d75011600f8085016215540934015804a002e003855b09f604549af80e5022603f401f800b002a0114048800f107205ec0b74091800e4d7c5c2828f0122457a01fc007007d005608a80a3170a42fc2ad850f025600541d68490802b001c0d58113002a336c6768cf719ca1b2493c412b82260b147b883a70921049e1d1839b19c9048e0af800a806b067c01a41078c9e28aa042c37901090016083800481cf193c073408d86f2023201ec03d000901861bc8060805b) (ReplayFast.packedGroup 6 0x156c0268199032a071c090803d0016017c108859b26c21a748bc867f027d002e01980a30ab6071c027803d02424d7c09a8039009a06640ca93ff007e012c10081b9001604ba025d3ff00be044c025404f803a0334060812301a24fec672404d8e36049a025c12100be070c0058fe301be38cc0778f168017046c14282670686002c05d403da6be04d42ad8199032a071c0198039220e02fc2d181dd0026027c12e80770e3600fc046803c807f00745868ced053a337a01ec4d701be0394789403b99ca019c5fc403384ea04840a5402b80561c3c9af8002805f41340c9809e805700bc0e38033007601d4015809117f100ee00e8033027a00bc0e3809104de33940d98bf8806700bc0e08091162500be3878025a17e00e200ec025003a01b2015c043019e0f748164025802a00c400e803f00e6009200ec079003900360e3800d033a035c0198016803b007404880b2803f05fc1e8806e803b01cc085401b81ae031c1d680008013002403d807926be006c00c801d003e0004015803906ee02a454a81ad0d7a154437680590b464d5c347870d19d500ae9af8079012200241aa887500e6009c9ab8b1500065074677401f80f2024403d80c1023a01cc059401d80f2006400d935f01221c2438183a3003a00e40d68376803b4d7c004835510ea01cc0139357162a000c0808cee80330064029401b80f201ec06b80c700020eb4525801980e6093a004c019044203c400c859b0012018c34f922d0da2043408b821b035201fc0f092bb01264d7c1bb883d01410066004801901ba1a7a00cc01900124d7c01c801b003a018c0d8401d80324d7c0048039003601fc070821f00460d5434f922d275e0ddc02984cd035a0224013802f011600f49b090cb024a014400e871b0132020c13780e7019602541818fc8803b00f402f80af04de007c05880850a2e234200dc0090b52084c3939227275e0ddc05290cb04a9006600c8009196e1a7a00cc0090d3e0a7c266851d08e219fc84e804a8027168402d84cd010100360e381328013008436986d70db24d7c43a90bf00e6071c001800d033203cc0c98097003201fc097829304320dc40ba804d0bfe006c4148391032e004c03a931d00fa002408c803b02e21c1c02e401b82d23684a0d801a80331b6485f800d0326025c369826b217e00340cc81c700e621d436b86d9036200640e5802b027202f410f8178803301cc015935f000642fc0e380ed009e3684137849f043e01a403a81790196000470a83031bed0036039802b217e071c43a86d70db20d54006801d01460acc08d8289004e4d8416a80c51b420062062c2bb26be000c05780bd01f61d843b6815b063604ec7ea80cb1fa102f69af800300ea09bc02f401d801a0274044802705aa00742d080be803b003404e8089004e0b540d08187003a26d401781b08113087c05e401d8af202740d08187001a1b64044801d036102262bc802e801b01cc01590bf038e21d436b86d9001a074c04e919727c201fc10c80bd005226d416a8065014a04bc0448d8d170204641d1839b0189003685f8195001a025e04f806528f5003685f8073038e04bc00680f703c2024c02580971b15012e013804b028503de2d486a10052362a03ece05019a0002004c0ab009e002424f807c81571c6c78e90cb020900160558021000a044435a86b90d3a08ea073d075004e096413740c981ee03240a34003820e000a019c03300050266073800280bf017c001408d8132000a01ec08d0005001e003803c80bb0174001402d800e00b2090c003000e04820a1c007051d046e08d800280e301c40014117822e000a03fc003000e01fa052c007014a000a057c0af000502b605680028217001c0858002828323b400140ff8006001c07f413f800e2d1a078c003000e03c2076c0ed000504ee21c800282730ae400141359ede000a070c003000e038206dc0db0005035e00380d70005021e04380028257112400141298fce000a093c0071b5902e600380b88247001c5d7800281430284001411d800e2e3c001409f8006001c04f4115885e000a04bc0970005044e00381fc8103000c0038080821f259c001406f80de000a084c4ef000501de003807700050416003897a8207497c001406b8006001c0354065800e019400140638006001c031405b800e016c00140fd9722000a07cd37d00050166001800700b103d6964800281e7001c373404f809e000a074c65500050396330800281bf196400140d38c1e000a068c6530005033632f80028197196c00140c78c1a000a060c60b000502fe003911d000502ce0038cdc8153001c66c40418082000a00dc01b0005006600c8002814f172400140918e56000a03dc735000501e639c800280db001c66d40678c62000a022c2c10005010e1618002807f001c69c40398786000a018c73b000500960038d34802b1ccc00140138a1a0a54269813903a5002e00385790d0e2d1a001c0070356044c072935f022a00540128013021e000c0398b23148601d40058b2f0ffa291a005c11502260394012935f0026043c0018073148601d429381ab09220d8c3fe8ae101661d84a174003802600949af80e516da045400a84330a32044c03a8013001600c40018125004a4d7c072836502b61dbc3ee8447080e46e43b587ad0a3a02cc3f68b850326133408781ab007e)) (q (ReplayFast.packedGroup 5 0x2c006935f035a30ec67d8a990186149c0e3800901822c5409e800f0b36025c013801122e233bc8268199026e2fec0219021042e082c00281b08023007401581ad19f603040038527002e025c00080c3162a30ec2e38311025a055c03a8bfb0ec2040a007cae5000d00369af800700e600740058017000e00ac61d8cfb15323d9463c85270382002493680c119de027c0008703004e41c4826927d036e0fbc102832e801700740108017000e00ac006935f001630ec67d8a991eca31e4293800924da0304677809f000241b438180e920e241bc37286990b31003600386b50056002c67d852700121b92005c073000f0034003800b04de029c0078039035a4d7c03d813518ee00445fc81c707ae01d40844011803a0034005800700f604d415880b5170a0a0c676841301e9003e9af800d0016001c03d813504de003c5fc400d801a00ac67c800b000e06b49af826f17ee2a54007c01f05050036003826f26be2a540058c75050601d40438bf68017002c28e88730025002e00e800704de00345888ceb0522008c09280a3001633da006c26f00f600340088075001e33b2008d35f152d003e00e80fd024a0a44589400d84ea2c4a005c0c104d1001e014801d001a0044007800b00724d7c03d81350ab604f40e3800719da132c2a6801902fa05fc01680b88033007423181a7100a18ac9f84007803a156c0e38129004e04f42668471000e049400c84eb214e0d02006c00b006600e49af8b1119ee338c54a813d006a047c0068ceb099a001c0878bf6806b007414e8007005b141402a400b80664d7c005851d03e200445888cf719c62a54675812b001900460198011003a003c0f8851d26be01ec09a8ced027a11140688036801f01ec672400b801e002c019855b01c6071a007c03926be14142a081350ab6071c014800f19ca01ec67140298066004e588801180f62c4a007c01d08c604f49c8400d803a003408f81250281002e016855b038e0484005800f00d6035c0e380330072023c04680db002201640098585039a00a405680351e321c0c150403581d200ec3818f1480533b3c0748eca801f00cc01c80ff0de617cc4b6400b805a002c01980390ab6071c090808f005203ac03080ab2196009c007805f0de24f840e191270a1a4d5c0b340298ab6071c0908293036201c40e88029042a085c0f28197006a017c2c790b1008100b6005803926be0a8c024809b005a015c04e81c724fa00f414981b100e200a49ab947c807b00e4024809d005a015c0329096801700e4051855b038e01340058049005a0974019804f011a045402f8edd1e2e010c1568ee704163b52005c0330072) (ReplayFast.packedGroup 4 0x78001038200041488023008e09d40c180110242000c28e8131013e008406c8093016e01c42de4003800642fc0054003800209d400881210522008c02380a3024a4d7c0c18015000a00a40168027172e1fec40c80070ec60322000d35f00220004141800d0012005c0018073003e006406a801c8007071c01240018022000c03a800102060032000c75d21b600040064011823e07c41378009002621cc0468003001a003c000877b0fde00ac00d8073003d003e009811500e60042001d35f0012000c0398018801b004c004800f00e60032000c1c90001007620c801c805b4a0400e402b81f20072014c4130039001e00388a4804f034c00e401f800e351a00dc0071a9100660038aba802f0f140004015808a0002009c015000100460038c14801f001c59b400d800e2cea005c007000200c46a8400980620002003c07900010016148800b0045000600e8005000e00ac85f80730a4e33ec060800d19de002461d8027074600bc000400d8056001c0398cfb217e071c9af8a99001a339c137807510ea2c5409e8802801b0074003807300564d7c54c8875162a001485f81c7053a33ea005c0a3003a0494134826e800b002400290bf000d0026003802b00e630ec00d8cfa800b007400b80070056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28147 : (runProg 6 (evenMask 217) (s28147,get4 s28147 0) p28147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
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
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h64 h78 h84 h87 h90 h94 h96 h104 h112 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u78 Z2359 78) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28147 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,Z7584,(R u1 Z3 1)⟩,⟨(R u84 Z1017 84),(R Z4865 u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u64 Z1640 64),(R Z5558 u87 87),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2725 113),Z6814,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4042 u126 126),(R Z7787 u94 94),(R u84 Z181 84)⟩,⟨Z1128,(R Z5002 u96 96),Z1128,Z1128⟩,⟨(R u104 Z1970 104),Z5679,(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨(R u113 Z2928 113),Z6969,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z382,(R Z4466 u90 90),Z382,Z382⟩,⟨Z1311,Z5265,Z1311,Z1311⟩,⟨(R u107 Z2230 107),(R Z5794 u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 Z3169 64),(R Z7142 u94 94),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u45 Z638 45),(R Z4737 u87 87),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1477,(R Z5462 u126 126),Z1477,Z1477⟩,⟨(R u113 Z2519 113),(R Z6134 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3488,(R Z7358 u16 16),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3799,Z7648,(R u65 Z29 65)⟩,⟨(R u84 Z1033 84),Z4891,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1768,(R Z5597 u90 90),Z1768,Z1768⟩,⟨(R Z2782 u126 126),(R Z6852 u94 94),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z244,Z4108,Z244,Z244⟩,⟨Z1154,Z5028,Z1154,Z1154⟩,⟨(R u104 Z2026 104),(R Z5716 u96 96),(R u104 Z2026 104),(R u104 Z2026 104)⟩,⟨(R Z2996 u90 90),(R Z7004 u94 94),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u65 Z449 65),Z4550,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1327,(R Z5290 u126 126),Z1327,Z1327⟩,⟨(R u107 Z2271 107),Z5820,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R Z7179 u16 16) u94 94),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R Z4774 u96 96),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1524,Z5484,Z1524,Z1524⟩,⟨(R u113 Z2553 113),(R Z6414 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3545,(R Z7425 u94 94),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,Z7689,(R u65 Z63 65)⟩,⟨Z1077,(R Z4935 u126 126),Z1077,Z1077⟩,⟨Z1837,(R (R Z5623 u90 90) u126 126),Z1837,Z1837⟩,⟨Z2830,(R Z6901 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u78 Z290 78),Z4244,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1210,(R Z5208 u87 87),Z1210,Z1210⟩,⟨(R u112 (R u104 Z2090 104) 112),Z5751,(R u112 (R u104 Z2090 104) 112),(R u112 (R u104 Z2090 104) 112)⟩,⟨Z3047,(R Z7066 u16 16),Z3047,Z3047⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4582 u96 96) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1397,(R Z5420 u87 87),Z1397,Z1397⟩,⟨(R u109 Z2323 109),Z5847,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3322,Z7240,Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u78 Z807 78) 112),(R (R Z4813 u87 87) u90 90),(R u112 (R u78 Z807 78) 112),(R u112 (R u78 Z807 78) 112)⟩,⟨Z1578,Z5507,Z1578,Z1578⟩,⟨(R u113 Z2613 113),(R Z6594 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3613,(R Z7456 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4003,(R Z7737 u94 94),(R u65 Z118 65)⟩,⟨Z1104,(R (R Z4969 u87 87) u96 96),Z1104,Z1104⟩,⟨Z1890,(R Z5653 u96 96),Z1890,Z1890⟩,⟨(R u64 Z2858 64),Z6938,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4380 u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1261,(R Z5234 u87 87),Z1261,Z1261⟩,⟨Z2201,(R Z5770 u96 96),Z2201,Z2201⟩,⟨(R Z3101 u128 128),Z7110,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z589,(R Z4666 u126 126),Z589,Z589⟩,⟨Z1423,(R (R Z5441 u90 90) u126 126),Z1423,Z1423⟩,⟨(R u49 Z2495 49),Z5978,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3394,(R Z7316 u16 16),Z3394,Z3394⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4836 u90 90) u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1611,(R Z5529 u87 87),Z1611,Z1611⟩,⟨(R u84 Z2669 84),(R Z6755 u94 94),(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3672,(R Z7522 u94 94),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,(R Z7598 u94 94),(R u1 Z12 1)⟩,⟨(R u84 Z1021 84),Z4873,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5571 u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2742,Z6824,Z2742,Z2742⟩⟩,⟨⟨(R u1 Z195 1),Z4047,(R Z7792 u94 94),(R u1 Z195 1)⟩,⟨Z1137,Z5011,Z1137,Z1137⟩,⟨(R u104 Z1981 104),Z5702,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨Z2942,Z6975,Z2942,Z2942⟩⟩,⟨⟨Z387,Z4498,Z387,Z387⟩,⟨Z1315,(R Z5269 u96 96),Z1315,Z1315⟩,⟨(R u107 Z2238 107),(R Z5800 u126 126),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3174 64),Z7148,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4741 u96 96),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1506,(R Z5466 u96 96),Z1506,Z1506⟩,⟨(R u49 Z2524 49),(R Z6198 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3495,(R (R Z7366 u16 16) u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3813,(R Z7656 u94 94),(R u65 Z34 65)⟩,⟨(R u84 Z1037 84),(R Z4899 u126 126),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1779,(R Z5605 u90 90),Z1779,Z1779⟩,⟨(R Z2786 u126 126),Z6860,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z269 u14 14),Z4118,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1159,Z5035,Z1159,Z1159⟩,⟨Z2038,Z5724,Z2038,Z2038⟩,⟨(R u43 Z3009 43),Z7012,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z475,(R Z4555 u96 96),Z475,Z475⟩,⟨Z1361,Z5297,Z1361,Z1361⟩,⟨(R u112 (R u107 Z2275 107) 112),Z5825,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨(R u64 Z3265 64),Z7192,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4783,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1532,Z5490,Z1532,Z1532⟩,⟨(R u113 Z2557 113),Z6434,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3557,(R Z7435 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R Z7697 u94 94),(R u65 Z67 65)⟩,⟨(R Z1091 u87 87),Z4954,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1862 u40 40),(R (R Z5630 u90 90) u126 126),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R Z2837 u87 87),(R Z6918 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z300,Z4252,Z300,Z300⟩,⟨Z1217,Z5216,Z1217,Z1217⟩,⟨(R u104 Z2098 104),(R Z5755 u96 96),(R u104 Z2098 104),(R u104 Z2098 104)⟩,⟨(R u64 Z3065 64),Z7075,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4592,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1404,(R Z5425 u87 87),Z1404,Z1404⟩,⟨(R u109 Z2327 109),(R Z5852 u126 126),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3337,(R Z7257 u94 94),Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4820 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1582,(R (R (R Z5511 u87 87) u90 90) u96 96),Z1582,Z1582⟩,⟨Z2645,Z6694,Z2645,Z2645⟩,⟨Z3618,Z7463,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4010 u96 96),Z7744,(R u65 Z128 65)⟩,⟨Z1108,(R (R Z4977 u87 87) u126 126),Z1108,Z1108⟩,⟨(R u109 Z1925 109),Z5662,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2873,Z6946,Z2873,Z2873⟩⟩,⟨⟨Z353,(R (R Z4416 u87 87) u126 126),Z353,Z353⟩,⟨Z1276,(R Z5240 u90 90),Z1276,Z1276⟩,⟨(R Z2206 u110 110),(R Z5775 u96 96),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3105,Z7116,Z3105,Z3105⟩⟩,⟨⟨Z594,Z4680,Z594,Z594⟩,⟨Z1432,Z5446,Z1432,Z1432⟩,⟨(R u113 Z2507 113),Z6030,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3432,(R Z7325 u16 16),Z3432,Z3432⟩⟩,⟨⟨(R Z934 u90 90),Z4845,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R Z1620 u87 87) u96 96),(R Z5539 u87 87),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨Z2675,(R Z6775 u16 16),Z2675,Z2675⟩,⟨Z3680,(R Z7534 u94 94),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R Z7603 u94 94),(R u65 Z21 65)⟩,⟨(R u84 Z1025 84),Z4880,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1731,(R Z5583 u87 87),Z1731,Z1731⟩,⟨Z2754,Z6831,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z225 65),(R Z4070 u90 90),Z7846,(R u65 Z225 65)⟩,⟨Z1144,(R Z5015 u96 96),Z1144,Z1144⟩,⟨(R Z1994 u110 110),(R Z5707 u126 126),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2962,Z6980,Z2962,Z2962⟩⟩,⟨⟨(R u104 Z394 104),(R Z4514 u96 96),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1319,(R Z5274 u96 96),Z1319,Z1319⟩,⟨(R u43 Z2244 43),Z5806,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 Z3216 64),Z7163,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u109 Z664 109),Z4747,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1513 u94 94),(R (R Z5471 u96 96) u126 126),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u49 Z2529 49),Z6302,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3501,(R Z7379 u16 16),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,Z7664,(R u1 Z38 1)⟩,⟨(R u84 Z1041 84),(R Z4903 u126 126),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1784,(R (R Z5610 u90 90) u96 96),Z1784,Z1784⟩,⟨Z2797,Z6876,Z2797,Z2797⟩⟩,⟨⟨(R Z273 u14 14),(R Z4214 u96 96),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1164,Z5044,Z1164,Z1164⟩,⟨(R u104 Z2078 104),Z5735,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u107 Z3031 107),Z7029,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4562 u96 96),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1383,Z5307,Z1383,Z1383⟩,⟨(R u45 Z2299 45),(R Z5833 u126 126),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3271 64),(R Z7206 u94 94),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z752,Z4802,Z752,Z752⟩,⟨Z1541,Z5495,Z1541,Z1541⟩,⟨(R u49 Z2576 49),Z6466,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3572,Z7442,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3983,Z7705,(R u65 Z71 65)⟩,⟨Z1096,Z4958,Z1096,Z1096⟩,⟨(R u104 Z1870 104),(R Z5637 u90 90),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨Z2841,(R (R Z6923 u16 16) u94 94),Z2841,Z2841⟩⟩,⟨⟨Z309,Z4324,Z309,Z309⟩,⟨(R Z1224 u20 20),Z5221,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5760 u96 96),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3080,(R Z7086 u94 94),Z3080,Z3080⟩⟩,⟨⟨Z559,(R Z4616 u126 126),Z559,Z559⟩,⟨Z1410,(R Z5430 u87 87),Z1410,Z1410⟩,⟨(R u45 Z2337 45),(R Z5860 u126 126),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3357,(R Z7263 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4825 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1586,(R (R Z5515 u87 87) u90 90),Z1586,Z1586⟩,⟨(R Z2653 u20 20),(R Z6722 u94 94),(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3635,Z7480,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z148,Z4023,Z7764,Z148⟩,⟨Z1112,(R Z4988 u90 90),Z1112,Z1112⟩,⟨Z1939,(R Z5666 u96 96),Z1939,Z1939⟩,⟨(R u104 Z2882 104),Z6960,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨Z365,(R Z4426 u90 90),Z365,Z365⟩,⟨(R Z1301 u90 90),(R Z5246 u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2216 43),(R Z5783 u96 96),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3143 109),Z7125,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z608,(R Z4716 u126 126),Z608,Z608⟩,⟨(R u84 Z1448 84),(R Z5452 u126 126),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u113 Z2511 113),Z6058,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3437,(R (R Z7334 u16 16) u94 94),Z3437,Z3437⟩⟩,⟨⟨(R Z959 u20 20),Z4853,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1626,(R (R Z5544 u87 87) u96 96),Z1626,Z1626⟩,⟨(R u49 Z2694 49),Z6782,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3686,Z7567,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,Z7628,(R u65 Z25 65)⟩,⟨(R u84 Z1029 84),Z4886,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1748,(R (R Z5588 u90 90) u96 96),Z1748,Z1748⟩,⟨Z2770,(R Z6839 u94 94),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z232 65),(R Z4084 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1149,(R Z5020 u96 96),Z1149,Z1149⟩,⟨(R Z2020 u40 40),(R Z5711 u96 96),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2986,Z6997,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z414 1),Z4540,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1323,(R Z5283 u126 126),Z1323,Z1323⟩,⟨(R u43 Z2251 43),(R Z5814 u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3250,Z7170,Z3250,Z3250⟩⟩,⟨⟨(R u78 Z708 78),(R Z4770 u87 87),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R Z1517 u94 94),Z5477,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2549 113),(R Z6366 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3519,Z7411,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,Z7679,(R u1 Z43 1)⟩,⟨Z1065,(R Z4927 u96 96),Z1065,Z1065⟩,⟨(R u107 Z1827 107),(R (R (R Z5615 u90 90) u96 96) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2815,Z6889,Z2815,Z2815⟩⟩,⟨⟨(R u78 Z282 78),Z4230,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1172,Z5053,Z1172,Z1172⟩,⟨(R u112 (R u104 Z2086 104) 112),Z5747,(R u112 (R u104 Z2086 104) 112),(R u112 (R u104 Z2086 104) 112)⟩,⟨(R u107 Z3041 107),Z7045,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4574 u96 96),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1390,Z5311,Z1390,Z1390⟩,⟨(R u45 Z2310 45),(R Z5837 u126 126),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 Z3279 64),(R Z7229 u94 94),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R Z773 u111 111),Z4809,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1574,Z5503,Z1574,Z1574⟩,⟨(R u113 Z2603 113),(R Z6569 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3585,Z7450,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3996 u87 87),Z7727,(R u1 Z100 1)⟩,⟨Z1100,(R Z4964 u126 126),Z1100,Z1100⟩,⟨Z1879,(R Z5649 u90 90),Z1879,Z1879⟩,⟨(R u64 Z2849 64),Z6933,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z341,Z4356,Z341,Z341⟩,⟨(R (R Z1251 u87 87) u96 96),(R (R Z5225 u87 87) u96 96),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨Z2176,(R Z5765 u96 96),Z2176,Z2176⟩,⟨Z3094,(R Z7098 u94 94),Z3094,Z3094⟩⟩,⟨⟨Z579,Z4640,Z579,Z579⟩,⟨Z1416,(R Z5434 u90 90),Z1416,Z1416⟩,⟨(R u112 (R u104 Z2479 104) 112),Z5870,(R u112 (R u104 Z2479 104) 112),(R u112 (R u104 Z2479 104) 112)⟩,⟨Z3378,(R Z7303 u16 16),Z3378,Z3378⟩⟩,⟨⟨Z883,(R Z4830 u90 90),Z883,Z883⟩,⟨Z1590,(R (R Z5520 u87 87) u90 90),Z1590,Z1590⟩,⟨(R u84 Z2663 84),(R Z6739 u94 94),(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3653,Z7490,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4036,(R Z7774 u94 94),(R Z164 u20 20)⟩,⟨Z1122,Z4998,Z1122,Z1122⟩,⟨(R Z1965 u40 40),(R Z5671 u96 96),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u49 Z2895 49),Z6964,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z4454 u90 90),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1306,(R Z5256 u126 126),Z1306,Z1306⟩,⟨(R u43 Z2225 43),(R Z5787 u96 96),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3151 109),(R Z7137 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z616,Z4728,Z616,Z616⟩,⟨Z1466,Z5456,Z1466,Z1466⟩,⟨(R u113 Z2515 113),Z6110,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3463,(R Z7349 u16 16),Z3463,Z3463⟩⟩,⟨⟨(R u84 Z972 84),(R Z4860 u96 96),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u64 Z1632 64),(R (R (R Z5549 u87 87) u96 96) u126 126),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2714 113),Z6791,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3710,Z7573,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R Z7588 u94 94),(R u1 Z4 1)⟩,⟨(R u84 Z1018 84),(R (R Z4866 u96 96) u126 126),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u64 Z1643 64),(R Z5563 u87 87),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2726 113),Z6818,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4043 u126 126),(R Z7788 u94 94),(R u84 Z187 84)⟩,⟨Z1131,Z5008,Z1131,Z1131⟩,⟨(R u104 Z1972 104),Z5683,(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨(R u113 Z2930 113),Z6971,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u104 Z383 104),Z4472,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1312,(R Z5266 u126 126),Z1312,Z1312⟩,⟨(R u107 Z2232 107),Z5795,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 Z3171 64),(R Z7143 u94 94),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4738 u90 90),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1489,Z5463,Z1489,Z1489⟩,⟨(R u113 Z2521 113),Z6154,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3489,(R Z7360 u16 16),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3800,(R Z7652 u94 94),(R u65 Z30 65)⟩,⟨(R u84 Z1034 84),(R Z4892 u126 126),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1772,(R (R Z5598 u90 90) u96 96),Z1772,Z1772⟩,⟨Z2783,(R Z6853 u94 94),Z2783,Z2783⟩⟩,⟨⟨Z247,Z4112,Z247,Z247⟩,⟨Z1155,Z5030,Z1155,Z1155⟩,⟨(R u104 Z2028 104),Z5721,(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7005 u94 94),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z455,Z4552,Z455,Z455⟩,⟨Z1330,Z5291,Z1330,Z1330⟩,⟨(R u107 Z2272 107),(R Z5821 u126 126),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z3261 u111 111) u128 128),(R Z7184 u16 16),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z4778,(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1526,Z5485,Z1526,Z1526⟩,⟨(R u113 Z2554 113),Z6418,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3546,Z7430,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,Z7693,(R u65 Z64 65)⟩,⟨Z1078,Z4936,Z1078,Z1078⟩,⟨Z1853,(R Z5624 u90 90),Z1853,Z1853⟩,⟨Z2834,Z6904,Z2834,Z2834⟩⟩,⟨⟨(R u78 Z291 78),(R Z4246 u126 126),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1211,(R Z5209 u90 90),Z1211,Z1211⟩,⟨(R u112 (R u104 Z2092 104) 112),(R Z5752 u126 126),(R u112 (R u104 Z2092 104) 112),(R u112 (R u104 Z2092 104) 112)⟩,⟨Z3052,Z7069,Z3052,Z3052⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4584 u96 96) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1398,(R Z5422 u87 87),Z1398,Z1398⟩,⟨(R u109 Z2324 109),(R Z5848 u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3325,Z7246,Z3325,Z3325⟩⟩,⟨⟨(R u78 Z814 78),(R Z4814 u87 87),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1579,(R Z5508 u126 126),Z1579,Z1579⟩,⟨(R u113 Z2614 113),Z6638,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3614,(R Z7457 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4004,(R Z7738 u94 94),(R u65 Z125 65)⟩,⟨Z1105,(R Z4972 u87 87),Z1105,Z1105⟩,⟨(R u45 Z1892 45),Z5659,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u104 Z2869 104),Z6941,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4382 u87 87) u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1266,(R Z5235 u90 90),Z1266,Z1266⟩,⟨(R Z2202 u110 110),(R Z5771 u96 96),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3102,Z7111,Z3102,Z3102⟩⟩,⟨⟨(R Z590 u16 16),(R Z4668 u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1425,(R Z5442 u90 90),Z1425,Z1425⟩,⟨(R u49 Z2496 49),Z5982,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3395,(R Z7320 u16 16),Z3395,Z3395⟩⟩,⟨⟨Z908,(R Z4837 u90 90),Z908,Z908⟩,⟨Z1614,(R (R Z5530 u87 87) u126 126),Z1614,Z1614⟩,⟨(R u84 Z2670 84),(R Z6766 u16 16),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3674,Z7527,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R Z7600 u94 94),(R u1 Z18 1)⟩,⟨(R u84 Z1022 84),(R Z4874 u126 126),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5573 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2748,Z6825,Z2748,Z2748⟩⟩,⟨⟨(R u1 Z200 1),Z4054,Z7825,(R u1 Z200 1)⟩,⟨Z1140,(R Z5012 u96 96),Z1140,Z1140⟩,⟨(R u104 Z1982 104),(R Z5703 u126 126),(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨Z2946,Z6977,Z2946,Z2946⟩⟩,⟨⟨(R u104 Z389 104),Z4500,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1316,(R Z5270 u96 96),Z1316,Z1316⟩,⟨(R u107 Z2240 107),Z5801,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3176,Z7149,Z3176,Z3176⟩⟩,⟨⟨(R u109 Z657 109),Z4742,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1507,(R Z5467 u96 96),Z1507,Z1507⟩,⟨(R u49 Z2525 49),Z6218,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3496,(R (R Z7368 u16 16) u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z35,Z3817,(R Z7657 u94 94),Z35⟩,⟨(R u84 Z1038 84),Z4900,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1780,(R (R Z5606 u90 90) u126 126),Z1780,Z1780⟩,⟨Z2787,Z6865,Z2787,Z2787⟩⟩,⟨⟨Z270,Z4120,Z270,Z270⟩,⟨Z1160,Z5039,Z1160,Z1160⟩,⟨(R Z2048 u111 111),Z5729,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u43 Z3018 43),Z7013,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4556 u96 96),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1362,Z5300,Z1362,Z1362⟩,⟨(R u107 Z2276 107),(R Z5826 u126 126),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u64 Z3266 64),(R Z7193 u94 94),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4799 u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1534,Z5491,Z1534,Z1534⟩,⟨(R u113 Z2558 113),Z6438,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3563,Z7436,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3895,(R Z7701 u94 94),(R u65 Z68 65)⟩,⟨Z1093,Z4955,Z1093,Z1093⟩,⟨(R Z1863 u40 40),(R Z5634 u90 90),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R Z2838 u87 87),(R Z6919 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z304,(R Z4318 u90 90),Z304,Z304⟩,⟨Z1221,Z5218,Z1221,Z1221⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5757 u96 96),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3067,Z7077,Z3067,Z3067⟩⟩,⟨⟨(R u107 Z556 107),Z4608,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1407,(R Z5427 u87 87),Z1407,Z1407⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z5857,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨Z3339,(R Z7258 u94 94),Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4822 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1583,(R (R Z5512 u87 87) u90 90),Z1583,Z1583⟩,⟨(R Z2650 u20 20),(R Z6715 u16 16),(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3620,Z7464,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z139,(R Z4011 u96 96),Z7746,Z139⟩,⟨Z1109,(R Z4979 u90 90),Z1109,Z1109⟩,⟨(R u109 Z1930 109),(R Z5663 u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u104 Z2876 104),Z6947,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨Z354,(R Z4418 u87 87),Z354,Z354⟩,⟨Z1278,(R Z5243 u90 90),Z1278,Z1278⟩,⟨(R u43 Z2210 43),(R Z5776 u96 96),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u45 Z3108 45),(R Z7119 u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z602,(R Z4688 u126 126),Z602,Z602⟩,⟨(R Z1434 u20 20),Z5447,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u113 Z2508 113),Z6042,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3433,(R Z7327 u16 16),Z3433,Z3433⟩⟩,⟨⟨Z936,(R Z4847 u126 126),Z936,Z936⟩,⟨(R Z1621 u96 96),(R (R Z5540 u87 87) u126 126),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨Z2681,(R Z6777 u16 16),Z2681,Z2681⟩,⟨Z3682,(R Z7535 u94 94),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,Z7607,(R u65 Z22 65)⟩,⟨(R u84 Z1026 84),(R Z4881 u126 126),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1742,(R (R Z5584 u87 87) u126 126),Z1742,Z1742⟩,⟨Z2756,Z6834,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z226 65),Z4076,Z7849,(R u65 Z226 65)⟩,⟨(R Z1145 u94 94),(R Z5017 u96 96),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1996,(R Z5708 u96 96),Z1996,Z1996⟩,⟨Z2965,(R Z6983 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u104 Z395 104),(R Z4516 u96 96),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1320,(R (R Z5275 u96 96) u126 126),Z1320,Z1320⟩,⟨(R u43 Z2245 43),Z5811,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 Z3220 64),Z7164,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u78 Z698 78),Z4748,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1514 u94 94),(R Z5472 u96 96),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u49 Z2530 49),(R Z6314 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3505,(R Z7388 u16 16),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,Z7665,(R u1 Z39 1)⟩,⟨Z1042,Z4922,Z1042,Z1042⟩,⟨(R u43 Z1789 43),(R (R Z5611 u90 90) u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2807,Z6878,Z2807,Z2807⟩⟩,⟨⟨(R u78 Z275 78),(R Z4216 u96 96),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1165,(R Z5045 u126 126),Z1165,Z1165⟩,⟨(R u112 (R u104 Z2080 104) 112),(R Z5736 u126 126),(R u112 (R u104 Z2080 104) 112),(R u112 (R u104 Z2080 104) 112)⟩,⟨(R u107 Z3033 107),Z7032,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4564 u96 96),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1385,(R Z5308 u126 126),Z1385,Z1385⟩,⟨(R u45 Z2301 45),Z5834,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 Z3273 64),Z7215,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z755,(R Z4803 u96 96),Z755,Z755⟩,⟨(R Z1545 u14 14),Z5496,(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u49 Z2579 49),Z6474,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3574,(R Z7444 u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3990,Z7707,Z88⟩,⟨Z1097,Z4959,Z1097,Z1097⟩,⟨(R u104 Z1874 104),(R (R Z5641 u90 90) u126 126),(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨(R u64 Z2842 64),(R Z6925 u16 16),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z310,Z4326,Z310,Z310⟩,⟨(R Z1226 u20 20),(R (R Z5222 u87 87) u90 90),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5761 u96 96),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3082,Z7087,Z3082,Z3082⟩⟩,⟨⟨Z565,Z4626,Z565,Z565⟩,⟨Z1411,(R Z5431 u90 90),Z1411,Z1411⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5861,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3359,(R Z7294 u16 16),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4826 u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1587,(R (R Z5517 u87 87) u90 90),Z1587,Z1587⟩,⟨(R Z2654 u20 20),Z6723,(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3639,Z7481,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z152,Z4026,(R Z7769 u94 94),Z152⟩,⟨Z1113,(R (R Z4989 u90 90) u126 126),Z1113,Z1113⟩,⟨Z1943,(R Z5668 u96 96),Z1943,Z1943⟩,⟨(R u104 Z2885 104),Z6961,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4430 u90 90) u96 96),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1302 u90 90),Z5247,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2218 43),(R (R Z5784 u96 96) u126 126),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u109 Z3145 109),(R Z7128 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z609,Z4720,Z609,Z609⟩,⟨Z1449,Z5453,Z1449,Z1449⟩,⟨(R u113 Z2512 113),(R Z6066 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3439,(R Z7336 u16 16),Z3439,Z3439⟩⟩,⟨⟨(R Z960 u20 20),(R Z4857 u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1627,(R (R Z5545 u87 87) u96 96),Z1627,Z1627⟩,⟨(R u113 Z2708 113),(R Z6784 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3688,(R Z7569 u94 94),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3793,(R Z7634 u94 94),(R u65 Z26 65)⟩,⟨(R u84 Z1030 84),(R Z4887 u126 126),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1754,(R Z5594 u90 90),Z1754,Z1754⟩,⟨Z2773,(R Z6848 u94 94),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z233 65),Z4088,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1151,Z5023,Z1151,Z1151⟩,⟨(R Z2021 u40 40),(R Z5713 u96 96),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R Z2993 u126 126),Z6999,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4544,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1324,Z5284,Z1324,Z1324⟩,⟨(R u43 Z2252 43),Z5815,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3252,(R Z7173 u16 16),Z3252,Z3252⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),(R Z4771 u90 90),(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1520,Z5478,Z1520,Z1520⟩,⟨(R u113 Z2550 113),Z6402,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3521,(R Z7414 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,Z7682,(R u1 Z44 1)⟩,⟨Z1067,Z4930,Z1067,Z1067⟩,⟨(R u107 Z1828 107),(R (R Z5616 u90 90) u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2818,(R Z6892 u94 94),Z2818,Z2818⟩⟩,⟨⟨(R u78 Z284 78),Z4238,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1201,(R Z5054 u126 126),Z1201,Z1201⟩,⟨(R u104 Z2087 104),(R Z5748 u126 126),(R u104 Z2087 104),(R u104 Z2087 104)⟩,⟨(R u107 Z3042 107),(R Z7057 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z512,(R Z4576 u96 96),Z512,Z512⟩,⟨Z1391,(R Z5312 u126 126),Z1391,Z1391⟩,⟨(R u45 Z2311 45),Z5840,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u64 Z3282 64),Z7234,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨(R Z774 u111 111),Z4810,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1575,(R Z5504 u126 126),Z1575,Z1575⟩,⟨(R u113 Z2604 113),(R Z6574 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3591,Z7451,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3998 u90 90),(R Z7733 u94 94),(R u65 Z115 65)⟩,⟨Z1101,Z4965,Z1101,Z1101⟩,⟨(R u104 Z1880 104),(R (R Z5650 u90 90) u126 126),(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨(R u64 Z2851 64),Z6934,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z344,(R Z4362 u126 126),Z344,Z344⟩,⟨Z1254,(R Z5226 u87 87),Z1254,Z1254⟩,⟨Z2177,(R (R Z5766 u96 96) u126 126),Z2177,Z2177⟩,⟨Z3098,Z7099,Z3098,Z3098⟩⟩,⟨⟨(R Z586 u16 16),(R Z4644 u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1417,(R Z5435 u90 90),Z1417,Z1417⟩,⟨(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R Z5871 u126 126),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128)⟩,⟨Z3388,(R Z7305 u16 16),Z3388,Z3388⟩⟩,⟨⟨(R Z904 u20 20),(R Z4831 u90 90),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1591,(R Z5521 u87 87),Z1591,Z1591⟩,⟨(R u84 Z2664 84),Z6740,(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3654,(R Z7492 u94 94),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4037,(R Z7777 u94 94),(R Z165 u20 20)⟩,⟨Z1124,Z4999,Z1124,Z1124⟩,⟨(R Z1966 u40 40),Z5676,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u49 Z2902 49),Z6966,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z4456 u90 90),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1308,Z5257,Z1308,Z1308⟩,⟨(R u107 Z2226 107),(R (R Z5788 u96 96) u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3153 u126 126),(R Z7138 u94 94),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z617,(R Z4730 u126 126),Z617,Z617⟩,⟨Z1467,Z5458,Z1467,Z1467⟩,⟨(R u113 Z2516 113),Z6118,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3464,(R (R Z7353 u16 16) u94 94),Z3464,Z3464⟩⟩,⟨⟨Z982,(R Z4861 u96 96),Z982,Z982⟩,⟨(R u64 Z1634 64),(R (R Z5550 u87 87) u96 96),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2718 113),(R Z6797 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3712,Z7574,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3721,Z7593,(R u1 Z8 1)⟩,⟨(R u84 Z1019 84),(R Z4867 u96 96),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1646 u16 16),(R Z5569 u87 87),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2731,(R Z6820 u94 94),Z2731,Z2731⟩⟩,⟨⟨Z189,(R Z4044 u126 126),(R Z7789 u94 94),Z189⟩,⟨Z1133,Z5009,Z1133,Z1133⟩,⟨(R u104 Z1973 104),(R Z5685 u126 126),(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨(R u113 Z2934 113),(R Z6973 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z384,Z4480,Z384,Z384⟩,⟨Z1313,Z5267,Z1313,Z1313⟩,⟨(R u107 Z2233 107),Z5798,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 Z3172 64),Z7145,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4739,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1503,(R Z5464 u96 96),Z1503,Z1503⟩,⟨Z2522,Z6158,Z2522,Z2522⟩,⟨Z3491,(R (R Z7363 u16 16) u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3810,(R Z7653 u94 94),(R u65 Z31 65)⟩,⟨(R u84 Z1035 84),Z4893,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1774,(R Z5601 u90 90),Z1774,Z1774⟩,⟨(R Z2784 u126 126),(R Z6854 u94 94),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z263,(R Z4114 u126 126),Z263,Z263⟩,⟨Z1157,Z5033,Z1157,Z1157⟩,⟨(R u104 Z2029 104),Z5722,(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨(R (R Z2998 u90 90) u126 126),(R Z7006 u94 94),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨Z459,(R Z4553 u96 96),Z459,Z459⟩,⟨Z1333,Z5295,Z1333,Z1333⟩,⟨(R u112 (R u107 Z2273 107) 112),Z5822,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨(R (R Z3262 u111 111) u128 128),(R Z7186 u16 16),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨Z724,Z4781,Z724,Z724⟩,⟨Z1528,(R Z5486 u126 126),Z1528,Z1528⟩,⟨(R u113 Z2555 113),Z6422,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3547,Z7432,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,Z7694,(R u65 Z65 65)⟩,⟨(R Z1089 u87 87),(R Z4952 u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z1858 u40 40),(R Z5628 u90 90),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R Z2835 u87 87),Z6905,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4248 u126 126),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1215,Z5210,Z1215,Z1215⟩,⟨(R u112 (R u104 Z2093 104) 112),(R Z5753 u96 96),(R u112 (R u104 Z2093 104) 112),(R u112 (R u104 Z2093 104) 112)⟩,⟨(R u64 Z3057 64),(R Z7073 u94 94),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4586 u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1399,(R Z5423 u87 87),Z1399,Z1399⟩,⟨(R u109 Z2325 109),Z5849,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3327,(R Z7248 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u112 (R u78 Z816 78) 112),(R Z4815 u87 87),(R u112 (R u78 Z816 78) 112),(R u112 (R u78 Z816 78) 112)⟩,⟨Z1580,(R (R Z5509 u87 87) u90 90),Z1580,Z1580⟩,⟨Z2626,Z6678,Z2626,Z2626⟩,⟨Z3615,(R Z7458 u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4007,(R Z7739 u94 94),(R u65 Z126 65)⟩,⟨Z1106,(R Z4975 u87 87),Z1106,Z1106⟩,⟨(R u109 Z1918 109),Z5660,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2870,Z6942,Z2870,Z2870⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4384 u87 87) u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1267,(R Z5236 u90 90),Z1267,Z1267⟩,⟨(R Z2203 u110 110),(R (R Z5772 u96 96) u126 126),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R Z3103 u128 128),Z7113,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z591 u16 16),Z4670,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1426,(R Z5444 u96 96),Z1426,Z1426⟩,⟨(R u49 Z2505 49),Z5986,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3399,(R Z7322 u16 16),Z3399,Z3399⟩⟩,⟨⟨(R u84 Z921 84),(R Z4839 u96 96),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1617,(R (R Z5532 u87 87) u96 96),Z1617,Z1617⟩,⟨(R u84 Z2672 84),(R (R Z6770 u16 16) u94 94),(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3675,(R Z7531 u94 94),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3741,(R Z7601 u94 94),(R u65 Z19 65)⟩,⟨(R u84 Z1023 84),Z4875,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5581 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2749,Z6826,Z2749,Z2749⟩⟩,⟨⟨(R u1 Z206 1),Z4056,Z7843,(R u1 Z206 1)⟩,⟨(R Z1142 u94 94),(R Z5013 u96 96),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u104 Z1985 104),Z5704,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2958,Z6978,Z2958,Z2958⟩⟩,⟨⟨Z390,Z4510,Z390,Z390⟩,⟨Z1317,(R Z5271 u96 96),Z1317,Z1317⟩,⟨(R (R u107 Z2241 107) u111 111),Z5804,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3183,Z7154,Z3183,Z3183⟩⟩,⟨⟨(R u109 Z660 109),Z4743,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1509,(R Z5469 u96 96),Z1509,Z1509⟩,⟨(R u49 Z2526 49),(R Z6242 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3498,(R Z7374 u16 16),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3818,(R Z7658 u94 94),(R u1 Z36 1)⟩,⟨(R u84 Z1039 84),(R Z4901 u126 126),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1781,(R (R Z5608 u90 90) u96 96),Z1781,Z1781⟩,⟨Z2795,Z6874,Z2795,Z2795⟩⟩,⟨⟨(R Z271 u14 14),(R Z4202 u90 90),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1161,(R Z5040 u126 126),Z1161,Z1161⟩,⟨(R u104 Z2076 104),(R Z5730 u126 126),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u43 Z3019 43),Z7027,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4558 u96 96),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1365,(R Z5301 u126 126),Z1365,Z1365⟩,⟨(R u107 Z2277 107),Z5827,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u64 Z3268 64),Z7194,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4800 u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1537,(R Z5492 u126 126),Z1537,Z1537⟩,⟨Z2574,Z6442,Z2574,Z2574⟩,⟨Z3564,Z7440,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3975,(R Z7702 u94 94),(R u65 Z69 65)⟩,⟨(R Z1094 u87 87),(R Z4956 u96 96),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u104 Z1864 104),(R Z5635 u90 90),(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨(R Z2839 u87 87),(R Z6920 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z307,(R Z4320 u90 90),Z307,Z307⟩,⟨(R Z1222 u20 20),Z5219,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5758 u96 96),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u64 Z3070 64),Z7078,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4612,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1408,(R Z5428 u87 87),Z1408,Z1408⟩,⟨(R u45 Z2334 45),(R Z5858 u126 126),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3351,(R Z7261 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4823 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1584,(R (R Z5513 u87 87) u90 90),Z1584,Z1584⟩,⟨(R Z2651 u20 20),Z6718,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3632,Z7466,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,(R Z4012 u96 96),Z7759,Z141⟩,⟨Z1110,(R (R Z4981 u90 90) u96 96),Z1110,Z1110⟩,⟨(R u109 Z1931 109),(R Z5664 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u104 Z2878 104),(R Z6950 u94 94),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z356,(R Z4420 u87 87),Z356,Z356⟩,⟨Z1292,(R Z5244 u90 90),Z1292,Z1292⟩,⟨(R u43 Z2212 43),(R (R Z5777 u96 96) u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3115 45),Z7120,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z603,Z4712,Z603,Z603⟩,⟨(R Z1439 u20 20),Z5448,(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨(R u113 Z2509 113),Z6050,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3434,(R Z7328 u16 16),Z3434,Z3434⟩⟩,⟨⟨(R Z957 u20 20),Z4848,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1622 u87 87) u96 96),(R Z5541 u87 87),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u49 Z2682 49),Z6780,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3683,(R Z7536 u94 94),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3767,Z7608,(R u65 Z23 65)⟩,⟨(R u84 Z1027 84),Z4882,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1743,(R (R Z5586 u87 87) u126 126),Z1743,Z1743⟩,⟨Z2757,Z6835,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z227 65),Z4080,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1146 u94 94),(R Z5018 u96 96),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z2017 u40 40),(R Z5709 u96 96),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2968,(R Z6992 u94 94),Z2968,Z2968⟩⟩,⟨⟨(R u104 Z397 104),Z4520,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1321,(R Z5276 u96 96),Z1321,Z1321⟩,⟨(R u43 Z2246 43),(R Z5812 u126 126),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3237,Z7165,Z3237,Z3237⟩⟩,⟨⟨(R u78 Z699 78),(R Z4749 u126 126),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1515 u94 94),Z5473,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u49 Z2531 49),Z6334,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3506,(R Z7390 u16 16),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3847,Z7669,(R u1 Z41 1)⟩,⟨Z1063,(R Z4923 u87 87),Z1063,Z1063⟩,⟨(R u107 Z1818 107),(R (R Z5613 u90 90) u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2809,Z6886,Z2809,Z2809⟩⟩,⟨⟨Z276,Z4218,Z276,Z276⟩,⟨Z1166,Z5051,Z1166,Z1166⟩,⟨(R u112 (R u104 Z2083 104) 112),Z5737,(R u112 (R u104 Z2083 104) 112),(R u112 (R u104 Z2083 104) 112)⟩,⟨(R u107 Z3035 107),Z7041,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4567 u96 96),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1387,Z5309,Z1387,Z1387⟩,⟨(R u45 Z2306 45),(R Z5835 u126 126),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3275 64),(R Z7218 u94 94),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z758,Z4806,Z758,Z758⟩,⟨Z1572,(R Z5497 u126 126),Z1572,Z1572⟩,⟨(R u49 Z2588 49),Z6478,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3575,Z7448,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3992,Z7708,(R u1 Z89 1)⟩,⟨Z1098,Z4962,Z1098,Z1098⟩,⟨(R u104 Z1875 104),(R Z5647 u90 90),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u64 Z2845 64),(R Z6927 u16 16),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z320,Z4328,Z320,Z320⟩,⟨(R u84 Z1239 84),(R Z5223 u87 87),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2155,(R Z5762 u96 96),Z2155,Z2155⟩,⟨Z3092,Z7091,Z3092,Z3092⟩⟩,⟨⟨Z567,Z4628,Z567,Z567⟩,⟨Z1413,(R Z5432 u90 90),Z1413,Z1413⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5862 u126 126),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3373,(R Z7295 u16 16),Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4828 u90 90) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1588,(R (R Z5518 u87 87) u90 90),Z1588,Z1588⟩,⟨Z2659,Z6733,Z2659,Z2659⟩,⟨Z3641,Z7483,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z159,Z4028,(R Z7771 u94 94),Z159⟩,⟨Z1114,(R Z4990 u90 90),Z1114,Z1114⟩,⟨Z1962,(R Z5669 u96 96),Z1962,Z1962⟩,⟨(R Z2888 u128 128),(R Z6962 u94 94),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4438 u90 90),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1304 u90 90),(R Z5248 u96 96),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2223 43),(R Z5785 u96 96),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3147 109),Z7129,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z612,(R Z4724 u126 126),Z612,Z612⟩,⟨(R u84 Z1459 84),(R Z5454 u96 96),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u113 Z2513 113),Z6086,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3460,(R Z7339 u16 16),Z3460,Z3460⟩⟩,⟨⟨(R u84 Z970 84),Z4858,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u64 Z1629 64),(R (R Z5547 u87 87) u96 96),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2712 113),Z6788,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3707,Z7570,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3794,Z7641,(R u65 Z27 65)⟩,⟨(R u84 Z1031 84),Z4888,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1755,(R Z5595 u90 90),Z1755,Z1755⟩,⟨Z2779,(R Z6849 u94 94),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z237 65),Z4092,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1152,Z5026,Z1152,Z1152⟩,⟨Z2022,(R Z5714 u96 96),Z2022,Z2022⟩,⟨(R (R Z2994 u90 90) u126 126),(R Z7001 u94 94),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4546 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1325,Z5286,Z1325,Z1325⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z5816 u126 126),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3255,(R Z7175 u16 16),Z3255,Z3255⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4772,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1521,(R Z5479 u126 126),Z1521,Z1521⟩,⟨(R u113 Z2551 113),Z6406,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3525,Z7415,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,Z7683,(R u1 Z45 1)⟩,⟨Z1068,Z4933,Z1068,Z1068⟩,⟨(R u107 Z1830 107),(R Z5621 u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2821,Z6893,Z2821,Z2821⟩⟩,⟨⟨(R u78 Z287 78),Z4240,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1204,Z5055,Z1204,Z1204⟩,⟨(R u104 Z2088 104),Z5749,(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨(R u107 Z3044 107),(R Z7058 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4578 u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1392,(R (R Z5418 u87 87) u90 90),Z1392,Z1392⟩,⟨(R u45 Z2312 45),(R Z5841 u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3317,Z7238,Z3317,Z3317⟩⟩,⟨⟨(R Z776 u111 111),(R Z4811 u126 126),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1576,Z5505,Z1576,Z1576⟩,⟨(R u113 Z2605 113),(R Z6586 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3601,(R Z7453 u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3999 u90 90),(R Z7734 u94 94),(R u65 Z116 65)⟩,⟨Z1102,(R (R Z4966 u87 87) u90 90),Z1102,Z1102⟩,⟨(R u104 Z1882 104),(R Z5651 u90 90),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z2853,Z6936,Z2853,Z2853⟩⟩,⟨⟨(R Z347 u87 87),(R Z4364 u126 126),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1255,(R Z5232 u87 87),Z1255,Z1255⟩,⟨Z2178,(R Z5767 u96 96),Z2178,Z2178⟩,⟨(R Z3099 u128 128),Z7103,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z587 u16 16),Z4660,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1419,(R Z5436 u90 90),Z1419,Z1419⟩,⟨(R u49 Z2490 49),(R Z5872 u126 126),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3392,(R Z7307 u16 16),Z3392,Z3392⟩⟩,⟨⟨(R Z905 u20 20),(R Z4834 u90 90),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1592,(R (R Z5522 u87 87) u96 96),Z1592,Z1592⟩,⟨Z2665,Z6744,Z2665,Z2665⟩,⟨Z3656,(R Z7503 u94 94),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4039,(R Z7778 u94 94),(R u84 Z175 84)⟩,⟨Z1125,(R Z5000 u126 126),Z1125,Z1125⟩,⟨(R Z1967 u40 40),Z5677,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u113 Z2921 113),Z6967,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z380,(R Z4458 u90 90),Z380,Z380⟩,⟨Z1309,(R Z5258 u96 96),Z1309,Z1309⟩,⟨(R u107 Z2228 107),Z5790,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 Z3160 64),(R Z7140 u94 94),(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩,⟨⟨Z618,(R Z4732 u126 126),Z618,Z618⟩,⟨Z1468,Z5460,Z1468,Z1468⟩,⟨(R u113 Z2517 113),Z6122,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3465,(R Z7355 u16 16),Z3465,Z3465⟩⟩,⟨⟨(R Z988 u87 87),(R Z4862 u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1636,(R Z5556 u87 87),Z1636,Z1636⟩,⟨(R u113 Z2719 113),Z6806,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3713,Z7575,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3724,(R Z7597 u94 94),(R u1 Z9 1)⟩,⟨(R u84 Z1020 84),Z4869,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5570 u87 87) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2734,Z6821,Z2734,Z2734⟩⟩,⟨⟨Z194,Z4046,(R Z7791 u94 94),Z194⟩,⟨Z1134,(R Z5010 u126 126),Z1134,Z1134⟩,⟨Z1979,Z5689,Z1979,Z1979⟩,⟨(R u113 Z2937 113),Z6974,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z385,Z4484,Z385,Z385⟩,⟨Z1314,(R Z5268 u96 96),Z1314,Z1314⟩,⟨(R u107 Z2234 107),Z5799,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 Z3173 64),Z7147,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4740,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1505,(R Z5465 u96 96),Z1505,Z1505⟩,⟨(R u49 Z2523 49),Z6182,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3493,(R (R Z7365 u16 16) u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3811,(R Z7655 u94 94),(R u65 Z32 65)⟩,⟨(R u84 Z1036 84),Z4898,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1778,(R Z5604 u90 90),Z1778,Z1778⟩,⟨(R Z2785 u126 126),Z6859,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4116 u126 126),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1158,(R Z5034 u126 126),Z1158,Z1158⟩,⟨(R u104 Z2032 104),(R Z5723 u126 126),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2999,(R Z7007 u94 94),Z2999,Z2999⟩⟩,⟨⟨Z462,(R Z4554 u96 96),Z462,Z462⟩,⟨Z1360,(R Z5296 u126 126),Z1360,Z1360⟩,⟨(R u112 (R u107 Z2274 107) 112),Z5824,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,⟨(R Z3263 u111 111),Z7191,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4782 u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1530,Z5487,Z1530,Z1530⟩,⟨(R u113 Z2556 113),Z6430,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3553,Z7434,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,Z7695,(R u65 Z66 65)⟩,⟨(R Z1090 u87 87),(R Z4953 u90 90),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z1859 u40 40),(R Z5629 u90 90),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R Z2836 u87 87),(R Z6908 u94 94),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z296,Z4250,Z296,Z296⟩,⟨Z1216,(R Z5212 u96 96),Z1216,Z1216⟩,⟨(R u112 (R u104 Z2095 104) 112),(R Z5754 u96 96),(R u112 (R u104 Z2095 104) 112),(R u112 (R u104 Z2095 104) 112)⟩,⟨(R u64 Z3063 64),Z7074,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4588 u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1403,(R Z5424 u87 87),Z1403,Z1403⟩,⟨(R u109 Z2326 109),(R Z5850 u126 126),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3328,Z7255,Z3328,Z3328⟩⟩,⟨⟨(R u112 (R u78 Z818 78) 112),(R (R Z4816 u87 87) u96 96),(R u112 (R u78 Z818 78) 112),(R u112 (R u78 Z818 78) 112)⟩,⟨Z1581,(R (R Z5510 u87 87) u90 90),Z1581,Z1581⟩,⟨Z2628,Z6690,Z2628,Z2628⟩,⟨Z3616,(R Z7459 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4008,Z7743,(R u65 Z127 65)⟩,⟨Z1107,(R Z4976 u87 87),Z1107,Z1107⟩,⟨(R u109 Z1924 109),(R Z5661 u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u104 Z2872 104),Z6944,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4408 u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1275,(R (R Z5237 u90 90) u96 96),Z1275,Z1275⟩,⟨(R Z2204 u110 110),(R Z5773 u96 96),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R Z3104 u128 128),Z7114,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z592,Z4672,Z592,Z592⟩,⟨Z1429,Z5445,Z1429,Z1429⟩,⟨(R u113 Z2506 113),(R Z5994 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3417,(R (R Z7323 u16 16) u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u84 Z922 84),Z4843,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z5538 u87 87),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u84 Z2674 84),(R Z6772 u16 16),(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3679,(R Z7532 u94 94),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R Z7602 u94 94),(R u65 Z20 65)⟩,⟨(R u84 Z1024 84),Z4877,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5582 u87 87) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2750,(R Z6830 u94 94),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z221 65),(R Z4068 u87 87),Z7844,(R u65 Z221 65)⟩,⟨(R Z1143 u94 94),(R Z5014 u96 96),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1988,(R Z5705 u126 126),Z1988,Z1988⟩,⟨Z2959,Z6979,Z2959,Z2959⟩⟩,⟨⟨(R u104 Z392 104),Z4512,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1318,(R Z5273 u96 96),Z1318,Z1318⟩,⟨Z2242,(R Z5805 u126 126),Z2242,Z2242⟩,⟨Z3211,Z7155,Z3211,Z3211⟩⟩,⟨⟨(R u109 Z663 109),Z4744,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1510,(R Z5470 u96 96),Z1510,Z1510⟩,⟨(R u49 Z2528 49),Z6298,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3500,(R Z7378 u16 16),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,Z7663,(R u1 Z37 1)⟩,⟨(R u84 Z1040 84),Z4902,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1782,(R (R Z5609 u90 90) u96 96),Z1782,Z1782⟩,⟨Z2796,Z6875,Z2796,Z2796⟩⟩,⟨⟨(R Z272 u14 14),Z4212,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1162,Z5041,Z1162,Z1162⟩,⟨(R u112 (R u104 Z2077 104) 112),Z5734,(R u112 (R u104 Z2077 104) 112),(R u112 (R u104 Z2077 104) 112)⟩,⟨(R u107 Z3028 107),Z7028,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4560 u96 96),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1371,Z5302,Z1371,Z1371⟩,⟨(R u107 Z2278 107),Z5832,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u64 Z3269 64),Z7200,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z750,Z4801,Z750,Z750⟩,⟨(R Z1540 u14 14),Z5493,(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨Z2575,(R Z6458 u94 94),Z2575,Z2575⟩,⟨Z3569,Z7441,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3982,(R Z7703 u94 94),(R u65 Z70 65)⟩,⟨Z1095,Z4957,Z1095,Z1095⟩,⟨(R u104 Z1869 104),(R (R Z5636 u90 90) u126 126),(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨Z2840,(R Z6922 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z308,Z4322,Z308,Z308⟩,⟨(R Z1223 u20 20),(R Z5220 u126 126),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5759 u96 96) u126 126),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3076,Z7079,Z3076,Z3076⟩⟩,⟨⟨(R u107 Z558 107),(R Z4614 u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1409,(R (R Z5429 u87 87) u126 126),Z1409,Z1409⟩,⟨(R u45 Z2335 45),Z5859,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3352,(R Z7262 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4824 u87 87) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1585,(R (R Z5514 u87 87) u90 90),Z1585,Z1585⟩,⟨(R Z2652 u20 20),Z6719,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3633,Z7479,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z146,Z4020,Z7763,Z146⟩,⟨Z1111,(R Z4987 u90 90),Z1111,Z1111⟩,⟨(R u109 Z1936 109),(R Z5665 u96 96),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2879,Z6959,Z2879,Z2879⟩⟩,⟨⟨Z359,(R Z4422 u90 90),Z359,Z359⟩,⟨Z1293,(R (R Z5245 u90 90) u126 126),Z1293,Z1293⟩,⟨(R u43 Z2214 43),(R Z5778 u96 96),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3121 45),Z7121,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z605,(R Z4714 u126 126),Z605,Z605⟩,⟨(R u84 Z1447 84),Z5451,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u113 Z2510 113),Z6054,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3436,(R Z7330 u16 16),Z3436,Z3436⟩⟩,⟨⟨(R Z958 u20 20),(R Z4849 u96 96),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1623 u87 87) u96 96),(R (R Z5542 u87 87) u96 96),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u49 Z2688 49),Z6781,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3684,Z7541,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,Z7623,(R u65 Z24 65)⟩,⟨(R u84 Z1028 84),Z4883,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1744,(R Z5587 u90 90),Z1744,Z1744⟩,⟨Z2764,Z6837,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z231 65),(R Z4082 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1147 u94 94),(R (R Z5019 u96 96) u126 126),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z2018 u40 40),(R Z5710 u96 96),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2975,Z6996,Z2975,Z2975⟩⟩,⟨⟨(R u104 Z399 104),Z4538,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨Z1322,Z5282,Z1322,Z1322⟩,⟨(R u43 Z2250 43),Z5813,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3248,Z7167,Z3248,Z3248⟩⟩,⟨⟨(R u78 Z702 78),Z4750,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1516 u94 94),Z5474,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u49 Z2532 49),Z6350,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3517,(R Z7402 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,Z7678,(R u1 Z42 1)⟩,⟨Z1064,(R Z4924 u90 90),Z1064,Z1064⟩,⟨(R u107 Z1819 107),(R (R Z5614 u90 90) u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2810,Z6888,Z2810,Z2810⟩⟩,⟨⟨(R u78 Z281 78),Z4222,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1167,(R Z5052 u126 126),Z1167,Z1167⟩,⟨(R u112 (R u104 Z2084 104) 112),Z5739,(R u112 (R u104 Z2084 104) 112),(R u112 (R u104 Z2084 104) 112)⟩,⟨(R u107 Z3037 107),(R Z7044 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4568 u96 96),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1389,(R Z5310 u126 126),Z1389,Z1389⟩,⟨(R u45 Z2308 45),Z5836,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u64 Z3277 64),Z7223,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R Z772 u111 111),Z4807,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1573,Z5498,Z1573,Z1573⟩,⟨(R u113 Z2602 113),(R Z6498 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3578,Z7449,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3995 u87 87),Z7710,(R u1 Z91 1)⟩,⟨Z1099,Z4963,Z1099,Z1099⟩,⟨(R u104 Z1876 104),(R (R Z5648 u90 90) u126 126),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2847,(R Z6928 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z323,Z4354,Z323,Z323⟩,⟨(R u84 Z1240 84),(R Z5224 u87 87),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2175,(R Z5764 u96 96),Z2175,Z2175⟩,⟨Z3093,Z7095,Z3093,Z3093⟩⟩,⟨⟨Z573,Z4636,Z573,Z573⟩,⟨Z1414,(R (R Z5433 u90 90) u96 96),Z1414,Z1414⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5869 u126 126),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3375,(R (R Z7298 u16 16) u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4829 u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1589,(R (R (R Z5519 u87 87) u90 90) u126 126),Z1589,Z1589⟩,⟨Z2662,Z6736,Z2662,Z2662⟩,⟨Z3652,Z7484,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4035,(R Z7772 u94 94),(R Z162 u20 20)⟩,⟨Z1115,(R Z4992 u96 96),Z1115,Z1115⟩,⟨(R Z1964 u40 40),(R (R Z5670 u96 96) u126 126),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2893,Z6963,Z2893,Z2893⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4442 u90 90),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R Z1305 u90 90),Z5254,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2224 43),(R (R Z5786 u96 96) u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3150 109),Z7134,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z615,Z4726,Z615,Z615⟩,⟨(R (R Z1462 u90 90) u96 96),Z5455,(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨(R u113 Z2514 113),Z6102,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3462,(R Z7341 u16 16),Z3462,Z3462⟩⟩,⟨⟨(R u84 Z971 84),(R Z4859 u96 96),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1630,(R (R Z5548 u87 87) u96 96),Z1630,Z1630⟩,⟨(R u113 Z2713 113),Z6789,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3708,Z7571,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3795,(R Z7643 u94 94),(R u65 Z28 65)⟩,⟨(R u84 Z1032 84),Z4890,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1756,(R (R Z5596 u90 90) u126 126),Z1756,Z1756⟩,⟨(R Z2781 u126 126),(R Z6851 u94 94),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u65 Z239 65),Z4106,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1153,(R Z5027 u126 126),Z1153,Z1153⟩,⟨(R u104 Z2025 104),(R (R Z5715 u96 96) u126 126),(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨(R (R Z2995 u90 90) u126 126),(R Z7002 u94 94),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4548 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1326,Z5289,Z1326,Z1326⟩,⟨(R u107 Z2270 107),Z5817,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z7178 u16 16),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),Z4773,(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨Z1523,Z5480,Z1523,Z1523⟩,⟨(R u113 Z2552 113),Z6410,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3542,Z7419,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R Z7688 u94 94),(R u65 Z62 65)⟩,⟨Z1076,Z4934,Z1076,Z1076⟩,⟨Z1833,(R Z5622 u90 90),Z1833,Z1833⟩,⟨Z2827,Z6897,Z2827,Z2827⟩⟩,⟨⟨(R u78 Z288 78),Z4242,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1209,(R Z5056 u126 126),Z1209,Z1209⟩,⟨(R u112 (R u104 Z2089 104) 112),(R Z5750 u126 126),(R u112 (R u104 Z2089 104) 112),(R u112 (R u104 Z2089 104) 112)⟩,⟨(R u107 Z3045 107),(R (R Z7059 u16 16) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4580 u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1393,(R Z5419 u87 87),Z1393,Z1393⟩,⟨(R u109 Z2322 109),Z5842,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3319,(R Z7239 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z804 78),Z4812,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1577,(R Z5506 u126 126),Z1577,Z1577⟩,⟨(R u113 Z2612 113),(R Z6590 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3602,(R Z7454 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4000 u90 90),(R Z7736 u94 94),(R u65 Z117 65)⟩,⟨Z1103,(R Z4968 u87 87),Z1103,Z1103⟩,⟨Z1887,(R (R Z5652 u90 90) u126 126),Z1887,Z1887⟩,⟨(R u64 Z2855 64),(R Z6937 u94 94),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z348,(R Z4378 u87 87),Z348,Z348⟩,⟨Z1260,(R (R Z5233 u87 87) u126 126),Z1260,Z1260⟩,⟨Z2196,(R Z5768 u96 96),Z2196,Z2196⟩,⟨(R Z3100 u128 128),(R Z7109 u94 94),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z588 u16 16),Z4664,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1420,(R Z5439 u90 90),Z1420,Z1420⟩,⟨(R u49 Z2491 49),Z5970,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3393,(R (R Z7311 u16 16) u94 94),Z3393,Z3393⟩⟩,⟨⟨(R Z906 u20 20),(R Z4835 u90 90),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1610,(R Z5528 u87 87),Z1610,Z1610⟩,⟨Z2668,Z6745,Z2668,Z2668⟩,⟨Z3671,Z7504,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4040,(R Z7779 u94 94),(R u84 Z177 84)⟩,⟨Z1127,Z5001,Z1127,Z1127⟩,⟨(R Z1969 u40 40),(R Z5678 u126 126),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u113 Z2924 113),Z6968,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z381,(R (R Z4462 u90 90) u126 126),Z381,Z381⟩,⟨Z1310,Z5264,Z1310,Z1310⟩,⟨(R u107 Z2229 107),Z5793,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 Z3162 64),(R Z7141 u94 94),(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4734,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1471,Z5461,Z1471,Z1471⟩,⟨(R u113 Z2518 113),Z6126,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3467,(R Z7357 u16 16),Z3467,Z3467⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4864 u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u64 Z1638 64),(R (R Z5557 u87 87) u126 126),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2720 113),(R Z6809 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3715,Z7576,Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28147 ok28147)
