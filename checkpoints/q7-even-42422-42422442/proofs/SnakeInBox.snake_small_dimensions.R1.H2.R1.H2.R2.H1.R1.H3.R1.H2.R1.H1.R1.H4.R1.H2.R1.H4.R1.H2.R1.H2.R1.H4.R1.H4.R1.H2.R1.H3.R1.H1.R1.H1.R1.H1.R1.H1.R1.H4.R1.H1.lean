import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s30198 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 123705863905425) (lf 113259898847256) (lf 123705863905425) (lf 123705863905425)) (node (lf 6912811079) (lf 1004392885984198664) (lf 6912811079) (lf 6912811079)) (node (lf 16443580645) (lf 104465013653546) (lf 16443580645) (lf 16443580645))) (node (node (lf 92919001391241) (lf 3227955) (lf 92919001391241) (lf 92919001391241)) (node (lf 792726454291169416) (lf 7084369466302363254814) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 61028331806735) (lf 738678308946083848) (lf 61028331806735) (lf 61028331806735)) (lf 15906726091)) (node (node (lf 44533509398537) (lf 3244397) (lf 44533509398537) (lf 44533509398537)) (node (lf 11216124835161333628944) (lf 100067101294636) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 9003002018649834406036) (lf 129751768203276) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 132507192107241)) (node (node (lf 10671546515) (lf 8855193839290336739344) (lf 10671546515) (lf 10671546515)) (node (lf 16845889707) (lf 138550679928886) (lf 16845889707) (lf 16845889707)) (node (lf 2056415) (lf 1044932980823097394) (lf 2056415) (lf 2056415)) (lf 13872496543863466164280))) (node (node (node (lf 1409392645) (lf 3408145) (lf 1409392645) (lf 1409392645)) (node (lf 125355869667493) (lf 8264961083723387158552) (lf 125355869667493) (lf 125355869667493)) (node (lf 57729796874249) (lf 1004393987374891044) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 107763951239216) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403029131) (lf 3227973) (lf 10403029131) (lf 10403029131)) (node (lf 26941055131685) (lf 9371954882630858309662) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092016033906830) (lf 8560036922513145774088) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 139104127639725)) (node (node (lf 88520417976457) (lf 3375481) (lf 88520417976457) (lf 88520417976457)) (node (lf 1080969475564830864) (lf 1736788) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 2023641) (lf 87970862792724) (lf 2023641) (lf 2023641)) (lf 1990771)) (node (node (lf 88520954929289) (lf 136349106503696) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823350956087) (lf 139651802185806) (lf 69823350956087) (lf 69823350956087)) (node (lf 16980386013) (lf 1062977066146562152) (lf 16980386013) (lf 16980386013)) (lf 8523833451))) (node (node (node (lf 1105927) (lf 3473693) (lf 1105927) (lf 1105927)) (node (lf 126456052375686) (lf 9371954879332323426328) (lf 126456052375686) (lf 126456052375686)) (node (lf 7969930299079227113608) (lf 122607358115888) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751456828358694338600) (lf 13154877508) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9731940485) (lf 3342673) (lf 9731940485) (lf 9731940485)) (node (lf 95119232770189) (lf 113260972589096) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448465) (lf 81373255860236) (lf 14027448465) (lf 14027448465)) (lf 69826438291535)) (node (node (lf 3422724115) (lf 3359103) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 113262583201856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288969) (lf 130851816718356) (lf 6510288969) (lf 6510288969)) (lf 13724936103172250566740)) (node (node (lf 1302683) (lf 8265006115321614434320) (lf 1302683) (lf 1302683)) (node (lf 1581121) (lf 9298023804341949300790) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348688) (lf 96768029491236) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 139105067245805))) (node (node (node (lf 13745036271621) (lf 3211559) (lf 13745036271621) (lf 13745036271621)) (node (lf 57728185999397) (lf 109961766567966) (lf 57728185999397) (lf 57728185999397)) (node (lf 15906513093) (lf 1827004) (lf 15906513093) (lf 15906513093)) (lf 136904835670185)) (node (node (lf 113810124955787) (lf 3440993) (lf 113810124955787) (lf 113810124955787)) (node (lf 8707709974640019669132) (lf 8855446054063609479208) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 696403) (lf 846770197829599244) (lf 696403) (lf 696403)) (lf 1974385)) (node (node (lf 954846693886673028) (lf 9371630615761105649680) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 66524816023577) (lf 139652204838996) (lf 66524816023577) (lf 66524816023577)) (node (lf 761931) (lf 1098969579281874982) (lf 761931) (lf 761931)) (lf 8523800691)) (node (node (lf 88521357582479) (lf 6715326495137909162008) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115489988768) (lf 8855446067257749012544) (lf 106115489988768) (lf 106115489988768)) (node (lf 1990885) (lf 8560081975002093977638) (lf 1990885) (lf 1990885)) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1106053) (lf 3227913) (lf 1106053) (lf 1106053)) (node (lf 1008894837821472912) (lf 138548666662936) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15503843527) (lf 122608164077576) (lf 15503843527) (lf 15503843527)) (node (lf 15906676933) (lf 130853293113386) (lf 15906676933) (lf 15906676933))) (node (node (lf 6198790635083801870468) (lf 3162431) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044931881915957384) (lf 7379562407478526738462) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 100949364644900102929432590) (lf 87970057486344) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16040943787)) (node (node (lf 10035389090457605750792) (lf 3244399) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 132503030833321) (lf 8264961094718503436332) (lf 132503030833321) (lf 132503030833321)) (node (lf 729159) (lf 747685508603494414) (lf 729159) (lf 729159)) (lf 132507192074417)) (node (node (lf 12282159239) (lf 94567664025616) (lf 12282159239) (lf 12282159239)) (node (lf 1126004373065187498) (lf 116561118134336) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2056395) (lf 129753110380600) (lf 2056395) (lf 2056395)) (lf 13872496542763149099064))) (node (node (node (lf 4630814725) (lf 3522833) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 7600923333064909127704) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 1044957720103157796) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911015) (lf 130853695766576) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3375433) (lf 11476787339) (lf 11476787339)) (node (lf 59926403964965) (lf 1376296) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523123217) (lf 8560081958509419560968) (lf 44535523123217) (lf 44535523123217)) (lf 16980517101)) (node (node (lf 114909770817677) (lf 3473785) (lf 114909770817677) (lf 114909770817677)) (node (lf 168232929878034) (lf 2064508) (lf 168232929878034) (lf 168232929878034)) (node (lf 1728663) (lf 1062937482922655764) (lf 1728663) (lf 1728663)) (lf 16443662515)) (node (node (lf 720660063086346376) (lf 105562780467216) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1432213954964668446) (lf 139652204838996) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 794719) (lf 15973220462) (lf 794719) (lf 794719)) (lf 2072827))) (node (node (node (lf 2617434119) (lf 3408159) (lf 2617434119) (lf 2617434119)) (node (lf 22542605918217) (lf 92369580261406) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 14966718512) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789404873) (lf 15839232108) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1171471) (lf 3490133) (lf 1171471) (lf 1171471)) (node (lf 97318390243469) (lf 138549740404776) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178595473) (lf 792721504743063564) (lf 132505178595473) (lf 132505178595473)) (lf 132507192090831)) (node (node (lf 12013707411) (lf 3473791) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220161174) (lf 138551351017536) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 5973286937) (lf 792723705108496420) (lf 5973286937) (lf 5973286937)) (lf 139104933028069)) (node (node (lf 1279072873453092876) (lf 9371810759746200797200) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 175926223028272) (lf 9298167919530025418806) (lf 175926223028272) (lf 175926223028272)) (node (lf 8302034753247350751392) (lf 11006312484) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 139104127525053))) (node (node (node (lf 40134926082057) (lf 3162411) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128457) (lf 138549069316126) (lf 57727649128457) (lf 57727649128457)) (node (lf 15906513037) (lf 15973736558) (lf 15906513037) (lf 15906513037)) (lf 9150634525732254580904)) (node (node (lf 927828394321764486) (lf 3539297) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 62125695672361) (lf 9298239969427482083368) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728659) (lf 8560081960708442816524) (lf 1728659) (lf 1728659)) (lf 62129856913489)) (node (node (lf 1237015) (lf 7379409277394614468624) (lf 1237015) (lf 1237015)) (node (lf 12819341483) (lf 139653010145376) (lf 12819341483) (lf 12819341483)) (node (lf 1007699) (lf 103365502828586) (lf 1007699) (lf 1007699)) (lf 16712130803)) (node (node (lf 8191075032088930599054) (lf 8264852997332330070040) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11953940565910847266820) (lf 9372062987713613070400) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 133056612319460) (lf 12617826342) (lf 133056612319460) (lf 133056612319460)) (lf 1148555360443547838)))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 1204359) (lf 1204359)) (node (lf 1008911880453030032) (lf 109961363914776) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1646665) (lf 14161117196) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 1044931877552980016) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454317793767399558) (lf 3408193) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 163834346438699) (lf 9371810767442782191646) (lf 163834346438699) (lf 163834346438699)) (node (lf 131405532717255) (lf 1098966279136378888) (lf 131405532717255) (lf 131405532717255)) (lf 68727060930667)) (node (node (lf 97316511015053) (lf 3408241) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751733905) (lf 9150485875051465343020) (lf 106114751733905) (lf 106114751733905)) (node (lf 778263) (lf 9529917454) (lf 778263) (lf 778263)) (lf 132507057660081)) (node (node (lf 48932092846089) (lf 1179664) (lf 48932092846089) (lf 48932092846089)) (node (lf 1126004372394033306) (lf 123158724870216) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 6510321749) (lf 129754989854828) (lf 6510321749) (lf 6510321749)) (lf 136905708437720))) (node (node (node (lf 13221568645) (lf 3408153) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912192706764806) (lf 7600959361861928157208) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 128107132035271) (lf 1004399485067329574) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 129754989428792) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 3539273) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 113260972589096) (lf 59926672416781) (lf 59926672416781)) (node (lf 62128917192777) (lf 9127264264) (lf 62128917192777) (lf 62128917192777)) (lf 139104127590573)) (node (node (lf 114910844559497) (lf 3219847) (lf 114910844559497) (lf 114910844559497)) (node (lf 133053122240658) (lf 113261912113206) (lf 133053122240658) (lf 133053122240658)) (node (lf 1630359) (lf 846770198366470164) (lf 1630359) (lf 1630359)) (lf 68727597867123)) (node (node (lf 972865490711134344) (lf 131951059927056) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 106115691372703) (lf 139653010145376) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843423) (lf 8560036937906308562980) (lf 1843423) (lf 1843423)) (lf 2056435))) (node (node (node (lf 13355786375) (lf 3522847) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128487) (lf 8855193846986918133790) (lf 57727649128487) (lf 57727649128487)) (node (lf 1925323) (lf 679992) (lf 1925323) (lf 1925323)) (node (lf 136905372803301) (lf 130855037943876) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9961376916589078724614) (lf 3424599) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 130304007577741) (lf 7379562412976084877352) (lf 130304007577741) (lf 130304007577741)) (node (lf 16175079633) (lf 1044923083876270092) (lf 16175079633) (lf 16175079633)) (lf 140203773485263)) (node (node (lf 5704425491) (lf 83572547584016) (lf 5704425491) (lf 5704425491)) (node (lf 35737953558569) (lf 138551887888456) (lf 35737953558569) (lf 35737953558569)) (node (lf 16711885013) (lf 1062939682751217700) (lf 16711885013) (lf 16711885013)) (lf 1135043461982863588)) (node (node (lf 1302559) (lf 9150485859658302554128) (lf 1302559) (lf 1302559)) (node (lf 106115691421857) (lf 8265042170506912530496) (lf 106115691421857) (lf 106115691421857)) (node (lf 843877) (lf 12617809956) (lf 843877) (lf 843877)) (lf 1139548160517701820))) (node (node (node (lf 79791760605869320014209030) (lf 3326251) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128104447402149) (lf 109961766567966) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906611341) (lf 6124949611188743929864) (lf 15906611341) (lf 15906611341)) (lf 7449976939)) (node (node (lf 26939175854093) (lf 3342691) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416572945) (lf 1409068) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762089264516544363790356) (lf 936852085981970444) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 62129722695729)) (node (node (lf 3691192343) (lf 9371657637358869921808) (lf 3691192343) (lf 3691192343)) (node (lf 12685041819) (lf 138555109113976) (lf 12685041819) (lf 12685041819)) (node (lf 1007643) (lf 1098971778305130538) (lf 1007643) (lf 1007643)) (lf 17114783987)) (node (node (lf 8191210140077751713934) (lf 92369177608216) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377215173) (lf 9372026966613175435342) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 96768432144426) (lf 7047258181) (lf 7047258181)) (lf 3162371)))) (node (node (node (node (lf 872488965) (lf 3211535) (lf 872488965) (lf 872488965)) (node (lf 1315106069458231300) (lf 131951596797976) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 57729796874309) (lf 14161182740) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 1044938479454978096) (lf 7986798631) (lf 7986798631))) (node (node (lf 2885787659) (lf 3522881) (lf 2885787659) (lf 2885787659)) (node (lf 11611234443) (lf 9298059819944828796958) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092566125297862) (lf 8560027915313891016712) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13429788193594314358828)) (node (node (lf 114908697059465) (lf 3539313) (lf 114908697059465) (lf 114908697059465)) (node (lf 864788446778294416) (lf 1490998) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 103367511432038938879508502) (lf 738678309751390228) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8892402629997261095088)) (node (node (lf 84628054252196339615170568) (lf 113259361976336) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 139101174472877) (lf 139651399532616) (lf 139101174472877) (lf 139101174472877)) (node (lf 761941) (lf 1062957274937262148) (lf 761941) (lf 761941)) (lf 2056315))) (node (node (node (lf 11074183301) (lf 3522841) (lf 11074183301) (lf 11074183301)) (node (lf 100066833784966) (lf 9371846792941266337816) (lf 100066833784966) (lf 100066833784966)) (node (lf 128107668971721) (lf 122608164356138) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129453998121) (lf 15570108472) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3020038157) (lf 3440975) (lf 3020038157) (lf 3020038157)) (node (lf 103915728511147) (lf 139649252048936) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396716465226540187664) (lf 114358336749576) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 1957999)) (node (node (lf 7674638256168252850316) (lf 3441021) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 30239992635415) (lf 136351656640566) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288981) (lf 9932570644) (lf 6510288981) (lf 6510288981)) (lf 68727597867093)) (node (node (lf 221203) (lf 9150404794865009737744) (lf 221203) (lf 221203)) (node (lf 17114325175) (lf 138555109113976) (lf 17114325175) (lf 17114325175)) (node (lf 1843297) (lf 93469494558756) (lf 1843297) (lf 1843297)) (lf 1711436586065756268))) (node (node (node (lf 11208417415) (lf 3260709) (lf 11208417415) (lf 11208417415)) (node (lf 31339370061861) (lf 94568603549726) (lf 31339370061861) (lf 31339370061861)) (node (lf 15906513099) (lf 130856850522222) (lf 15906513099) (lf 15906513099)) (lf 128108474212521)) (node (node (lf 87420906365067) (lf 3391835) (lf 87420906365067) (lf 87420906365067)) (node (lf 6936768500368374268044) (lf 9371810772940340330536) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085524113) (lf 90169349013516) (lf 123709085524113) (lf 123709085524113)) (lf 1080995317913796814)) (node (node (lf 10182981044251920580612) (lf 7600743184681767469072) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524279136297) (lf 136353267253326) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101272217) (lf 792724804620124198) (lf 15101272217) (lf 15101272217)) (lf 1135043461982748884)) (node (node (lf 10551960982613777399822) (lf 9372062961325334003728) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115624304816) (lf 9371846814931498893376) (lf 106115624304816) (lf 106115624304816)) (node (lf 942187) (lf 127554355527716) (lf 942187) (lf 942187)) (lf 14093884496544902529118))) (node (node (node (lf 92919001325703) (lf 3244337) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318121808009) (lf 131951999451166) (lf 97318121808009) (lf 97318121808009)) (node (lf 1062970472298791052) (lf 720654014831771656) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 7449960523)) (node (node (lf 44533509398543) (lf 3309929) (lf 44533509398543) (lf 44533509398543)) (node (lf 11215908654132547092496) (lf 131952938975276) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 134705007206549) (lf 104463000387596) (lf 134705007206549) (lf 134705007206549)) (lf 13577312605488510992432)) (node (node (lf 10268893331) (lf 7084306408210998558736) (lf 10268893331) (lf 10268893331)) (node (lf 12819259563) (lf 109963377180726) (lf 12819259563) (lf 12819259563)) (node (lf 1810635) (lf 1044931881311469616) (lf 1810635) (lf 1810635)) (lf 16577781943)) (node (node (lf 106113677910161) (lf 1245208) (lf 106113677910161) (lf 106113677910161)) (node (lf 15369543813) (lf 9372063014101892137072) (lf 15369543813) (lf 15369543813)) (node (lf 7315693605) (lf 882808892466692138) (lf 7315693605) (lf 7315693605)) (lf 3285391))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 90117) (lf 90117)) (node (lf 123708011454617) (lf 123155503644696) (lf 123708011454617) (lf 123708011454617)) (node (lf 13893181639) (lf 1004393985495842824) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 107763548586026) (lf 15638241477) (lf 15638241477))) (node (node (lf 110511187435657) (lf 3277107) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044931881915957412) (lf 8264961087021922041886) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100949364644900102929465414) (lf 747685508200841224) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 15906726059)) (node (node (lf 10035244958226898321416) (lf 3309933) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 91882494649641645356941328) (lf 123156845821996) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 9002984002601856041108) (lf 130851279847436) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 132507192107217)) (node (node (lf 12282159251) (lf 9150341744470226436112) (lf 12282159251) (lf 12282159251)) (node (lf 12013887643) (lf 139650191573046) (lf 12013887643) (lf 12013887643)) (node (lf 1826971) (lf 1062947379332612146) (lf 1826971) (lf 1826971)) (lf 13872496543863466033208))) (node (node (node (lf 2483134469) (lf 3440913) (lf 2483134469) (lf 2483134469)) (node (lf 1026915284316102788) (lf 8855256894083166552088) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 99135754527527676485877828) (lf 1004399484933111844) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 114361021104176) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 3260741) (lf 11476770955) (lf 11476770955)) (node (lf 26941055131661) (lf 9298239963929923944478) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 91268592222216) (lf 1712209) (lf 1712209)) (lf 15906726061)) (node (node (lf 97316510998665) (lf 3408249) (lf 97316510998665) (lf 97316510998665)) (node (lf 8855301943827363070096) (lf 1835104) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1777815) (lf 103364831641620) (lf 1777815) (lf 1777815)) (lf 7852679219)) (node (node (lf 88520954912905) (lf 138548129792016) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956063) (lf 123159530176596) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810645) (lf 1099005863165591656) (lf 1810645) (lf 1810645)) (lf 17114833147))) (node (node (node (lf 1006706695) (lf 3490077) (lf 1006706695) (lf 1006706695)) (node (lf 1384489) (lf 9298239960631389061144) (lf 1384489) (lf 1384489)) (node (lf 8560226109437932765320) (lf 122608164405296) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205487591464) (lf 1062963873886077008) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 11611021453) (lf 3375445) (lf 11611021453) (lf 11611021453)) (node (lf 130303739125925) (lf 123156577386536) (lf 130303739125925) (lf 130303739125925)) (node (lf 132505178595529) (lf 738678309214519308) (lf 132505178595529) (lf 132505178595529)) (lf 13503584177088541573222)) (node (node (lf 82814444134824463330082835) (lf 3383707) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105015642841255) (lf 123158187999296) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120967257) (lf 134150351650836) (lf 8120967257) (lf 8120967257)) (lf 139104933028083)) (node (node (lf 1269907) (lf 8855301925681393827856) (lf 1269907) (lf 1269907)) (node (lf 35738356228145) (lf 9298059833138968330294) (lf 35738356228145) (lf 35738356228145)) (node (lf 1585320401457315920) (lf 103365099323428) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 139105067180221))) (node (node (node (lf 22541666230281) (lf 3227943) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112224777) (lf 123155906297886) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027366541) (lf 14161576004) (lf 14027366541) (lf 14027366541)) (lf 9150666052579048063176)) (node (node (lf 711647915559436422) (lf 3473761) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8707709976289488437388) (lf 9150593959243499175976) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 679955) (lf 93467883945996) (lf 679955) (lf 679955)) (lf 62129856946281)) (node (node (lf 116558434312338) (lf 86871082516496) (lf 116558434312338) (lf 116558434312338)) (node (lf 66524279021593) (lf 131956428636256) (lf 66524279021593) (lf 66524279021593)) (node (lf 1007709) (lf 11141382182) (lf 1007709) (lf 1007709)) (lf 7986896951)) (node (node (lf 105014166282383) (lf 7084261376612771282968) (lf 105014166282383) (lf 105014166282383)) (node (lf 1613893) (lf 9150666030031676768320) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 96768163708966) (lf 1925351) (lf 1925351)) (lf 140204578824383)))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 1138821) (lf 1138821)) (node (lf 1008911880453079192) (lf 139648178307096) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13893165191) (lf 1044957718224109576) (lf 13893165191) (lf 13893165191)) (node (lf 15906676901) (lf 134151828045866) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379382255801213173892) (lf 3326271) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044931881915941000) (lf 8855301933377975222302) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 100949364644899552838074382) (lf 936836692550746120) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 15772246187)) (node (node (lf 10035389090457605734408) (lf 3285391) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 106114751766673) (lf 7600959372857044434988) (lf 106114751766673) (lf 106114751766673)) (node (lf 974937) (lf 765699907113009166) (lf 974937) (lf 974937)) (lf 132507191877809)) (node (node (lf 1253401) (lf 7379472327789397770256) (lf 1253401) (lf 1253401)) (node (lf 1126004373065187482) (lf 123158187999296) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1663131) (lf 134151156957240) (lf 1663131) (lf 1663131)) (lf 136905775554793))) (node (node (node (lf 9463472261) (lf 3391763) (lf 9463472261) (lf 9463472261)) (node (lf 1324087979945549830) (lf 8855301930079440338968) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 99135754527527676485861384) (lf 14161313828) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781927) (lf 134152230699056) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3424585) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964941) (lf 100066832859176) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192783) (lf 96766150443016) (lf 62128917192783) (lf 62128917192783)) (lf 139104396091565)) (node (node (lf 114910844559501) (lf 3506553) (lf 114910844559501) (lf 114910844559501)) (node (lf 12282388627) (lf 2080894) (lf 12282388627) (lf 12282388627)) (node (lf 2023647) (lf 10738630676) (lf 2023647) (lf 2023647)) (lf 16846315699)) (node (node (lf 7969714099905612644488) (lf 109960827043856) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953575607) (lf 131956428636256) (lf 12953575607) (lf 12953575607)) (node (lf 778319) (lf 16375873652) (lf 778319) (lf 778319)) (lf 17114816755))) (node (node (node (lf 4765048839) (lf 3440927) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241189) (lf 92369580261406) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 14966816824) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 15973449838) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 17043571204107) (lf 3539285) (lf 17043571204107) (lf 17043571204107)) (node (lf 130304007577765) (lf 139649252048936) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101206729) (lf 87970325921804) (lf 15101206729) (lf 15101206729)) (lf 140203907735783)) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986125593821334) (lf 139650862661696) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120901657) (lf 90170691354660) (lf 8120901657) (lf 8120901657)) (lf 139104933028053)) (node (node (lf 156136825372692) (lf 7600959357463881646096) (lf 156136825372692) (lf 156136825372692)) (node (lf 1441187619047669808) (lf 9371954895824997842998) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1013431976714764448) (lf 882808892064038948) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1139548161054703836))) (node (node (node (lf 79790579942186610048679940) (lf 3195179) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57728185999369) (lf 139648580960286) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906611397) (lf 16376291444) (lf 15906611397) (lf 15906611397)) (lf 9150666052579047833768)) (node (node (lf 927828394254614662) (lf 3162467) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35737416605713) (lf 9298275998224501112872) (lf 35737416605713) (lf 35737416605713)) (node (lf 1744981) (lf 96766418878476) (lf 1744981) (lf 1744981)) (lf 62129856913457)) (node (node (lf 1677910035) (lf 8855148803294062952464) (lf 1677910035) (lf 1677910035)) (node (lf 12819341467) (lf 136355548954736) (lf 12819341467) (lf 12819341467)) (node (lf 679963) (lf 882798996190953514) (lf 679963) (lf 679963)) (lf 17114800375)) (node (node (lf 8191210140627843104918) (lf 9297870665461944008728) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1459221260487139332) (lf 9372081002112122585152) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 1876069) (lf 127554489745446) (lf 1876069) (lf 1876069)) (lf 1148555359906676926)))) (node (node (node (node (lf 1204363) (lf 3244301) (lf 1204363) (lf 1204363)) (node (lf 1315075283132653572) (lf 113259898847256) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 57729259987013) (lf 14966423564) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 1062946276330897456) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379454317793767399556) (lf 3440961) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1342130966025822218) (lf 7600959365160463040542) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 113813078204559) (lf 10738532360) (lf 113813078204559) (lf 113813078204559)) (lf 68727060930661)) (node (node (lf 114908697059469) (lf 3457393) (lf 114908697059469) (lf 114908697059469)) (node (lf 132504104607913) (lf 8265069181109560524844) (lf 132504104607913) (lf 132504104607913)) (node (lf 974919) (lf 936852086116188174) (lf 974919) (lf 974919)) (lf 132506789224625)) (node (node (lf 10330428896601853558792) (lf 100065222246416) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953559213) (lf 131954818023496) (lf 12953559213) (lf 12953559213)) (node (lf 8389402717) (lf 134153036365940) (lf 8389402717) (lf 8389402717)) (lf 1121531563521933528))) (node (node (node (lf 10000375941) (lf 3424537) (lf 10000375941) (lf 10000375941)) (node (lf 100616656707719) (lf 8265042148516679974936) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107132035269) (lf 122606687027238) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129454227529) (lf 1540152) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1140957195) (lf 3244363) (lf 1140957195) (lf 1140957195)) (node (lf 59926403915789) (lf 123156577386536) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750363153) (lf 936852085713534984) (lf 53331750363153) (lf 53331750363153)) (lf 15906676909)) (node (node (lf 114910844690577) (lf 3375485) (lf 114910844690577) (lf 114910844690577)) (node (lf 1499191) (lf 116560447045686) (lf 1499191) (lf 1499191)) (node (lf 2023575) (lf 93468420816916) (lf 2023575) (lf 2023575)) (lf 66528306159701)) (node (node (lf 972865490711117960) (lf 136349106503696) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 140200686117047) (lf 136355548954736) (lf 140200686117047) (lf 140200686117047)) (node (lf 1827023) (lf 91270471270436) (lf 1827023) (lf 1827023)) (lf 2056427))) (node (node (node (lf 10134610055) (lf 3178789) (lf 10134610055) (lf 10134610055)) (node (lf 31338833174537) (lf 9297915704756752678942) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663115) (lf 1826872) (lf 1663115) (lf 1663115)) (node (lf 132506789388489) (lf 127557308317776) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9961593089371192508422) (lf 3473751) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103915460010125) (lf 8265006128515753967656) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206673) (lf 1062937482385784844) (lf 15101206673) (lf 15101206673)) (lf 140203773452495)) (node (node (lf 1677893637) (lf 83572547584016) (lf 1677893637) (lf 1677893637)) (node (lf 35737953558553) (lf 139651399532616) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564368537) (lf 1098968479770247204) (lf 14564368537) (lf 14564368537)) (lf 1135043461982863572)) (node (node (lf 34636696838159) (lf 9371846788543219826704) (lf 34636696838159) (lf 34636696838159)) (node (lf 106115691323553) (lf 8855337980866691924032) (lf 106115691323553) (lf 106115691323553)) (node (lf 876645) (lf 104464611000356) (lf 876645) (lf 876645)) (lf 9335178535360133824700))) (node (node (node (lf 79791760605869320014209028) (lf 3506477) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 97318121824393) (lf 113260301500446) (lf 97318121824393) (lf 97318121824393)) (node (lf 1062970472298791108) (lf 6493884492663606050824) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 8255283307)) (node (node (lf 44531361898509) (lf 3178857) (lf 44531361898509) (lf 44531361898509)) (node (lf 62126769446953) (lf 100067101294636) (lf 62126769446953) (lf 62126769446953)) (node (lf 102762974726248130400632852) (lf 1044938477039058956) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 62129722499121)) (node (node (lf 2080563219) (lf 92368640737296) (lf 2080563219) (lf 2080563219)) (node (lf 16845873331) (lf 139654620758136) (lf 16845873331) (lf 16845873331)) (node (lf 104576584825608356753915930) (lf 11409817642) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16577880247)) (node (node (lf 88521357598865) (lf 8855193843688383250456) (lf 88521357598865) (lf 88521357598865)) (node (lf 117111478853765) (lf 9298276029010826690656) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 103365501976618) (lf 7047258149) (lf 7047258149)) (lf 3195139)))) (node (node (node (node (lf 1409359877) (lf 3293455) (lf 1409359877) (lf 1409359877)) (node (lf 95119098552453) (lf 136349643374616) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535120437257) (lf 130856850292846) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 1062952877964492848) (lf 6912794663) (lf 6912794663))) (node (node (lf 5033271307) (lf 3547567) (lf 5033271307) (lf 5033271307)) (node (lf 15772000427) (lf 9150512888952648220702) (lf 15772000427) (lf 15772000427)) (node (lf 8191291231262545068174) (lf 90169080578056) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139104396091627)) (node (node (lf 97317584773263) (lf 3178869) (lf 97317584773263) (lf 97317584773263)) (node (lf 1080969475564863656) (lf 1572928) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1777875) (lf 747685509006147604) (lf 1777875) (lf 1777875)) (lf 1085498367919390896)) (node (node (lf 10330573028832560988168) (lf 116557896908816) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 138551351550124) (lf 131955220676686) (lf 138551351550124) (lf 138551351550124)) (node (lf 1024093) (lf 13154648132) (lf 1024093) (lf 1024093)) (lf 8523849851))) (node (node (node (lf 13221666949) (lf 3375389) (lf 13221666949) (lf 13221666949)) (node (lf 126456052383911) (lf 8855364980474223640600) (lf 126456052383911) (lf 126456052383911)) (node (lf 119311039013001) (lf 14966669354) (lf 119311039013001) (lf 119311039013001)) (node (lf 66527500509225) (lf 15972810808) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9887652990688889487364) (lf 3457359) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292621) (lf 100066832859176) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448521) (lf 127552476479496) (lf 14027448521) (lf 14027448521)) (lf 69826572574823)) (node (node (lf 7674638256168252833928) (lf 3473789) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638307581975) (lf 138550679928886) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973385289) (lf 1062952876085444628) (lf 5973385289) (lf 5973385289)) (lf 66528306045013)) (node (node (lf 221195) (lf 9297978747454954586128) (lf 221195) (lf 221195)) (node (lf 17114325151) (lf 139654620758136) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 792723698129174564) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1711436586065756252))) (node (node (node (lf 13356032135) (lf 3309861) (lf 13356032135) (lf 13356032135)) (node (lf 26940786647049) (lf 1294366) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027415693) (lf 1540179) (lf 14027415693) (lf 14027415693)) (lf 136905372803273)) (node (node (lf 87420906365063) (lf 3318163) (lf 87420906365063) (lf 87420906365063)) (node (lf 8707709976289488486564) (lf 9298059825442386935848) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132505178546321) (lf 6494001588452941152268) (lf 132505178546321) (lf 132505178546321)) (lf 1144046262788374734)) (node (node (lf 117108257235091) (lf 8855121781696298680336) (lf 117108257235091) (lf 117108257235091)) (node (lf 66524279136281) (lf 138552290541646) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711885001) (lf 91270202982438) (lf 16711885001) (lf 16711885001)) (lf 2023543)) (node (node (lf 10551960982613777367054) (lf 9372080975723843518480) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115624304800) (lf 8855365002464456196160) (lf 106115624304800) (lf 106115624304800)) (node (lf 1594336947366314084) (lf 129753378816036) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 14093884496544902398014))) (node (node (node (lf 110511187370119) (lf 3309873) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104984289445) (lf 136350046027806) (lf 128104984289445) (lf 128104984289445)) (node (lf 1062970471896088716) (lf 846754804398145544) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 7449960491)) (node (node (lf 26939175837705) (lf 3342697) (lf 26939175837705) (lf 26939175837705)) (node (lf 11216124835161333661736) (lf 136350985551916) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 134704470204565) (lf 107761535320076) (lf 134704470204565) (lf 134704470204565)) (lf 13577312605488510795824)) (node (node (lf 10671562903) (lf 7379454313390888255504) (lf 10671562903) (lf 10671562903)) (node (lf 12819259547) (lf 123157516910646) (lf 12819259547) (lf 12819259547)) (node (lf 2056413) (lf 1062946279820984368) (lf 2056413) (lf 2056413)) (lf 2039929)) (node (node (lf 123705863954577) (lf 100065759117336) (lf 123705863954577) (lf 123705863954577)) (node (lf 1026937276696404100) (lf 9372081028500401651824) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7852564549) (lf 936852087995236394) (lf 7852564549) (lf 7852564549)) (lf 3293443))))) (node (node (node (node (node (lf 90119) (lf 3178761) (lf 90119) (lf 90119)) (node (lf 123708011454609) (lf 131951596797976) (lf 123708011454609) (lf 123708011454609)) (node (lf 15503794375) (lf 1004399483054063624) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 114360618450986) (lf 15638241445) (lf 15638241445))) (node (node (lf 110512261177481) (lf 3359031) (lf 110512261177481) (lf 110512261177481)) (node (lf 8560081976655523119240) (lf 9297978755151535980574) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100948774286038799349235726) (lf 765699906710355976) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16846282987)) (node (node (lf 10035389073414974177288) (lf 3342701) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 106114751766697) (lf 136350985551916) (lf 106114751766697) (lf 106114751766697)) (node (lf 9003002017000365523092) (lf 134149814779916) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 132507192107185)) (node (node (lf 10671546503) (lf 9297915697060171284496) (lf 10671546503) (lf 10671546503)) (node (lf 16845791403) (lf 109964048269376) (lf 16845791403) (lf 16845791403)) (node (lf 1728715) (lf 11946688562) (lf 1728715) (lf 1728715)) (lf 113643491687329514818043960))) (node (node (node (lf 4630618117) (lf 3457297) (lf 4630618117) (lf 4630618117)) (node (lf 125355601207428) (lf 9297978751853001097240) (lf 125355601207428) (lf 125355601207428)) (node (lf 99135164195684672269221896) (lf 122606552809508) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577847527) (lf 127555160834096) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624254603) (lf 3293509) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416811) (lf 94569274638376) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750412361) (lf 792708304966385672) (lf 53331750412361) (lf 53331750412361)) (lf 139104396091621)) (node (node (lf 114908697043081) (lf 3424633) (lf 114908697043081) (lf 114908697043081)) (node (lf 168232929902643) (lf 1966192) (lf 168232929902643) (lf 168232929902643)) (node (lf 1728711) (lf 855771900063236116) (lf 1728711) (lf 1728711)) (lf 16577896691)) (node (node (lf 119307280490633) (lf 139647641436176) (lf 119307280490633) (lf 119307280490633)) (node (lf 69823216672799) (lf 131955623329876) (lf 69823216672799) (lf 69823216672799)) (node (lf 16980353237) (lf 15570567272) (lf 16980353237) (lf 16980353237)) (lf 16980599027))) (node (node (node (lf 2617319431) (lf 3522845) (lf 2617319431) (lf 2617319431)) (node (lf 26940786663461) (lf 9372026936926361485336) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262138234951729288) (lf 1044957720908464176) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205353373736) (lf 13960183888) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11610988677) (lf 3391829) (lf 11610988677) (lf 11610988677)) (node (lf 130303739125901) (lf 131952670539816) (lf 130303739125901) (lf 130303739125901)) (node (lf 132506252353743) (lf 747685508469276684) (lf 132506252353743) (lf 132506252353743)) (lf 13503521126143666995278)) (node (node (lf 10134659219) (lf 3408255) (lf 10134659219) (lf 10134659219)) (node (lf 855784546461073558) (lf 131954281152576) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288921) (lf 747687708834709540) (lf 6510288921) (lf 6510288921)) (lf 136905641320661)) (node (node (lf 1269899) (lf 9150449830861283524624) (lf 1269899) (lf 1269899)) (node (lf 1441187619047669808) (lf 9298086854736732602422) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 123709622460577) (lf 1044925280483213348) (lf 123709622460577) (lf 123709622460577)) (lf 139104664527069))) (node (node (node (lf 40133852274697) (lf 3309863) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339370061833) (lf 131951999451166) (lf 31339370061833) (lf 31339370061833)) (node (lf 15906611409) (lf 14966980688) (lf 15906611409) (lf 15906611409)) (lf 9150666052579048063144)) (node (node (lf 927820697673220230) (lf 3490145) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1450033) (lf 9298167911833444024360) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 792710503989641228) (lf 1745107) (lf 1745107)) (lf 62129856946257)) (node (node (lf 116558232961156) (lf 86871082516496) (lf 116558232961156) (lf 116558232961156)) (node (lf 11511308769138242289688) (lf 136354475212896) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 761883) (lf 792727003643379754) (lf 761883) (lf 761883)) (lf 8523800679)) (node (node (lf 105014032031887) (lf 7379409281792660979736) (lf 105014032031887) (lf 105014032031887)) (node (lf 1459221260487163973) (lf 9298239982621621616704) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 1990887) (lf 1044926379994841126) (lf 1990887) (lf 1990887)) (lf 140204310388927)))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 1204357) (lf 1204357)) (node (lf 1008911880453079184) (lf 100065759117336) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15503777927) (lf 14966390792) (lf 15503777927) (lf 15503777927)) (node (lf 16443547845) (lf 103365904629808) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454313395251101828) (lf 3350935) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1400875) (lf 9150449838557864919070) (lf 1400875) (lf 1400875)) (node (lf 131405666967751) (lf 1044923083607834632) (lf 131405666967751) (lf 131405666967751)) (lf 9224444023324234301610)) (node (node (lf 79724190736521) (lf 3342703) (lf 79724190736521) (lf 79724190736521)) (node (lf 132504104607917) (lf 8265042159511796252716) (lf 132504104607917) (lf 132504104607917)) (node (lf 729111) (lf 792721504877281294) (lf 729111) (lf 729111)) (lf 132507057856721)) (node (node (lf 31337759301641) (lf 7600833256674315042832) (lf 31337759301641) (lf 31337759301641)) (node (lf 1126004373065121946) (lf 131954281152576) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 2056347) (lf 1310776) (lf 2056347) (lf 2056347)) (lf 1121531563521933528))) (node (node (node (lf 10000343173) (lf 3227925) (lf 10000343173) (lf 10000343173)) (node (lf 1324114369164148775) (lf 9150449835259330035736) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 128106595147973) (lf 14966620196) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 12617924658) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624500363) (lf 3457353) (lf 13624500363) (lf 13624500363)) (node (lf 26941055082509) (lf 105564391079976) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412305) (lf 103363220275208) (lf 53331750412305) (lf 53331750412305)) (lf 16175177901)) (node (node (lf 97317584773257) (lf 3539321) (lf 97317584773257) (lf 97317584773257)) (node (lf 16308953267) (lf 105565330604086) (lf 16308953267) (lf 16308953267)) (node (lf 1826967) (lf 846766899831537684) (lf 1826967) (lf 1826967)) (lf 9224480056519836713138)) (node (node (lf 972865490711134356) (lf 113259361976336) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12953575583) (lf 136354475212896) (lf 12953575583) (lf 12953575583)) (node (lf 1040479) (lf 6494001601647080685604) (lf 1040479) (lf 1040479)) (lf 17114816747))) (node (node (node (lf 9597689991) (lf 3473695) (lf 9597689991) (lf 9597689991)) (node (lf 31339370061863) (lf 7379454321087469649950) (lf 31339370061863) (lf 31339370061863)) (node (lf 1486246156383641610) (lf 114354779979832) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 136904835915945) (lf 16376103028) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 17043571204103) (lf 3359063) (lf 17043571204103) (lf 17043571204103)) (node (lf 103915728511117) (lf 7379517376979811090472) (lf 103915728511117) (lf 103915728511117)) (node (lf 16174948553) (lf 103364831576076) (lf 16174948553) (lf 16174948553)) (lf 132507192058063)) (node (node (lf 1220629) (lf 3539327) (lf 1220629) (lf 1220629)) (node (lf 1107989974220062870) (lf 123158724870216) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101272277) (lf 103365100175396) (lf 15101272277) (lf 15101272277)) (lf 136905641205973)) (node (node (lf 156136825372684) (lf 8265042144118633463824) (lf 156136825372684) (lf 156136825372684)) (node (lf 175926222979120) (lf 9298276005921082507318) (lf 175926222979120) (lf 175926222979120)) (node (lf 1013431976714698912) (lf 936852087592583204) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 1139548161054703804))) (node (node (node (lf 79791760605864921497911300) (lf 3244331) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121824421) (lf 100066161770526) (lf 97318121824421) (lf 97318121824421)) (node (lf 14832672909) (lf 16376389748) (lf 14832672909) (lf 14832672909)) (lf 9150666052578913616040)) (node (node (lf 1187857) (lf 3228003) (lf 1187857) (lf 1187857)) (node (lf 62126769446957) (lf 9372062974519473537064) (lf 62126769446957) (lf 62126769446957)) (node (lf 64327135043605) (lf 9395699724) (lf 64327135043605) (lf 64327135043605)) (lf 62129856716849)) (node (node (lf 2080579607) (lf 9150296708473952649232) (lf 2080579607) (lf 2080579607)) (node (lf 16845889725) (lf 138554572243056) (lf 16845889725) (lf 16845889725)) (node (lf 1007691) (lf 1044928582776586282) (lf 1007691) (lf 1007691)) (lf 16712130791)) (node (node (lf 8191210140627843104910) (lf 9371657641756916432920) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14295834821) (lf 9150666034429723279432) (lf 14295834821) (lf 14295834821)) (node (lf 7315726437) (lf 792726996664057898) (lf 7315726437) (lf 7315726437)) (lf 1148553160883421374)))) (node (node (node (node (lf 80273610948740) (lf 3293453) (lf 80273610948740) (lf 80273610948740)) (node (lf 1315106069726691365) (lf 116558433779736) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 40136939708425) (lf 14966439950) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 11811618864) (lf 7047274535) (lf 7047274535))) (node (node (lf 1138699) (lf 3473729) (lf 1138699) (lf 1138699)) (node (lf 1342130966025822218) (lf 8265042151815214858270) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 131405532717199) (lf 6125057697579801018376) (lf 131405532717199) (lf 131405532717199)) (lf 68727060930605)) (node (node (lf 88520417992841) (lf 3482023) (lf 88520417992841) (lf 88520417992841)) (node (lf 132503030800529) (lf 9150666019036560490540) (lf 132503030800529) (lf 132503030800529)) (node (lf 581655) (lf 12617629710) (lf 581655) (lf 581655)) (lf 1085498367919587536)) (node (node (lf 10330573011789929414664) (lf 105562780467216) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16980123837) (lf 136352864600136) (lf 16980123837) (lf 16980123837)) (node (lf 794717) (lf 1540256) (lf 794717) (lf 794717)) (lf 136905708339416))) (node (node (node (lf 11074117765) (lf 3473689) (lf 11074117765) (lf 11074117765)) (node (lf 127005875314855) (lf 8855337958876459368472) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107668906181) (lf 122608164323366) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642313) (lf 12751192120) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3020005387) (lf 3342667) (lf 3020005387) (lf 3020005387)) (node (lf 11068532859376786292748) (lf 131952670539816) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 62127843385361) (lf 1044938476770623496) (lf 62127843385361) (lf 62127843385361)) (lf 16980484269)) (node (node (lf 6493974569610265067656) (lf 3391869) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 31339772796967) (lf 123157516910646) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002143725928598) (lf 846773496901402644) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 68727329415253)) (node (node (lf 1269787) (lf 138548129792016) (lf 1269787) (lf 1269787)) (node (lf 140200686117023) (lf 138554572243056) (lf 140200686117023) (lf 140200686117023)) (node (lf 2089183) (lf 765702100364902436) (lf 2089183) (lf 2089183)) (lf 2072701))) (node (node (node (lf 11208351879) (lf 3195173) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999399) (lf 9371702681051725103134) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893197963) (lf 116011228954686) (lf 13893197963) (lf 13893197963)) (node (lf 132506789388457) (lf 134156391448686) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9961593097067841052678) (lf 3490135) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 130304812884133) (lf 8855301938875533361192) (lf 130304812884133) (lf 130304812884133)) (node (lf 16174948497) (lf 10738565132) (lf 16174948497) (lf 16174948497)) (lf 9372026984762366017742)) (node (node (lf 5704458261) (lf 7084234350616960499728) (lf 5704458261) (lf 5704458261)) (node (lf 66524816023607) (lf 123159127523406) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101272265) (lf 11007164452) (lf 15101272265) (lf 15101272265)) (lf 1117027414004498644)) (node (node (lf 10551960965571011592206) (lf 8855446040869469945872) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115557105825) (lf 9150485886046581620800) (lf 106115557105825) (lf 106115557105825)) (node (lf 876647) (lf 107763145932836) (lf 876647) (lf 876647)) (lf 1139544861982818492))) (node (node (node (lf 84122371432583) (lf 3178801) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104984289447) (lf 116558836432926) (lf 128104984289447) (lf 128104984289447)) (node (lf 990906280788394124) (lf 846753704886501384) (lf 990906280788394124) (lf 990906280788394124)) (lf 7315742795)) (node (node (lf 26939175854089) (lf 3211625) (lf 26939175854089) (lf 26939175854089)) (node (lf 62125695639569) (lf 105564659515436) (lf 62125695639569) (lf 62125695639569)) (node (lf 119311307415701) (lf 1062952875548573708) (lf 119311307415701) (lf 119311307415701)) (lf 62129454063665)) (node (node (lf 2080563207) (lf 92368640737296) (lf 2080563207) (lf 2080563207)) (node (lf 12684976283) (lf 139654889193596) (lf 12684976283) (lf 12684976283)) (node (lf 1827037) (lf 96767761121328) (lf 1827037) (lf 1827037)) (lf 17114783975)) (node (node (lf 106113677910169) (lf 9150341748868272947224) (lf 106113677910169) (lf 106113677910169)) (node (lf 15369674949) (lf 9372063005305799114848) (lf 15369674949) (lf 15369674949)) (node (lf 7852630117) (lf 1062942977796014122) (lf 7852630117) (lf 7852630117)) (lf 3252619)))) (node (node (node (node (lf 2483101701) (lf 3326223) (lf 2483101701) (lf 2483101701)) (node (lf 125905692598437) (lf 138548666662936) (lf 125905692598437) (lf 125905692598437)) (node (lf 57730333745221) (lf 1728672) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 12617908272) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885804043) (lf 3178821) (lf 2885804043) (lf 2885804043)) (node (lf 128654404575370) (lf 9150593953745941037086) (lf 128654404575370) (lf 128654404575370)) (node (lf 8781650092566125297806) (lf 6494001586253917896712) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16175177963)) (node (node (lf 114909770817679) (lf 3277173) (lf 114909770817679) (lf 114909770817679)) (node (lf 1080961228892078224) (lf 1638472) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1827033) (lf 765699907515662356) (lf 1827033) (lf 1827033)) (lf 1085498367650955440)) (node (node (lf 10330573028832560971784) (lf 123154966773776) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564735) (lf 136353267253326) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 1044949473497514064) (lf 15101305045) (lf 15101305045)) (lf 8389615731))) (node (node (node (lf 13221798021) (lf 3391773) (lf 13221798021) (lf 13221798021)) (node (lf 126455112851590) (lf 9371873814539030609944) (lf 126455112851590) (lf 126455112851590)) (node (lf 128107132035209) (lf 950357389721616432) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205487820840) (lf 12752224318) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9731940491) (lf 3490127) (lf 9731940491) (lf 9731940491)) (node (lf 130304007577771) (lf 105564391079976) (lf 130304007577771) (lf 130304007577771)) (node (lf 15101206735) (lf 846754804666581004) (lf 15101206735) (lf 15101206735)) (lf 69826572574799)) (node (node (lf 1204243) (lf 3506557) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 139650191573046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901717) (lf 12617678868) (lf 8120901717) (lf 8120901717)) (lf 68727329300565)) (node (node (lf 10671579283) (lf 7379562399781945344016) (lf 10671579283) (lf 10671579283)) (node (lf 140200551833759) (lf 139654889193596) (lf 140200551833759) (lf 140200551833759)) (node (lf 12986944728738600517712) (lf 846773497975144484) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1711436586065690716))) (node (node (node (lf 1122313) (lf 3326245) (lf 1122313) (lf 1122313)) (node (lf 57727649128485) (lf 100066161770526) (lf 57727649128485) (lf 57727649128485)) (node (lf 15906463941) (lf 1728700) (lf 15906463941) (lf 15906463941)) (lf 136905372803241)) (node (node (lf 113809185431687) (lf 3375457) (lf 113809185431687) (lf 113809185431687)) (node (lf 8707655931444491223180) (lf 8855364989270316662824) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132506252353681) (lf 846767998806310924) (lf 132506252353681) (lf 132506252353681)) (lf 1144046262788341966)) (node (node (lf 117108257235077) (lf 9150269686876188377104) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953443865) (lf 139651802185806) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564270233) (lf 1044926383753330726) (lf 14564270233) (lf 14564270233)) (lf 8523817079)) (node (node (lf 86441664369572064459407374) (lf 86871619387416) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 869299194305052832) (lf 9150512907644345892928) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1892581) (lf 134151425392676) (lf 1892581) (lf 1892581)) (lf 14093884496544365527102))) (node (node (node (lf 84122371432581) (lf 3326257) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447385737) (lf 138549069316126) (lf 128104447385737) (lf 128104447385737)) (node (lf 1062970472298741900) (lf 720657313366704136) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 16040960235)) (node (node (lf 44531361882121) (lf 3178861) (lf 44531361882121) (lf 44531361882121)) (node (lf 11216124826914660876304) (lf 138550008840236) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9003002018649834406084) (lf 114358605185036) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13577312605488242360368)) (node (node (lf 10268893319) (lf 7600815242275805528080) (lf 10268893319) (lf 10268893319)) (node (lf 16845889715) (lf 131953610063926) (lf 16845889715) (lf 16845889715)) (node (lf 1810587) (lf 1098975076840013872) (lf 1810587) (lf 1810587)) (lf 66528306077753)) (node (node (lf 123708011454623) (lf 105563317338136) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630279) (lf 9372081032898448162936) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 1062952877561839658) (lf 6778560549) (lf 6778560549)) (lf 3326211))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3211529) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 864779649745617040) (lf 136349643374616) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13490512007) (lf 122604673761288) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 127554758180906) (lf 16443613413) (lf 16443613413))) (node (node (lf 110512261243017) (lf 3277113) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044928033423917192) (lf 9371765731446508404766) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929465358) (lf 792721504474628104) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16040943819)) (node (node (lf 10035389090457605750796) (lf 3162479) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 97318390276241) (lf 139649520484396) (lf 97318390276241) (lf 97318390276241)) (node (lf 729171) (lf 738678309348737038) (lf 729171) (lf 729171)) (lf 132507192074449)) (node (node (lf 12282224791) (lf 9371702673355143708688) (lf 12282224791) (lf 12282224791)) (node (lf 855787295240175770) (lf 113262583201856) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 2056403) (lf 127554087092280) (lf 2056403) (lf 2056403)) (lf 13872496543862660726840))) (node (node (node (lf 4630683653) (lf 3490065) (lf 4630683653) (lf 4630683653)) (node (lf 125355869642884) (lf 7379562404179991855128) (lf 125355869642884) (lf 125355869642884)) (node (lf 99135754527523827993837576) (lf 122608164306980) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040911047) (lf 129754184122416) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403045515) (lf 3342661) (lf 10403045515) (lf 10403045515)) (node (lf 24741897609229) (lf 9150359772062875484200) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434569) (lf 846773496096096264) (lf 62127843434569) (lf 62127843434569)) (lf 16175177957)) (node (node (lf 97317584773261) (lf 3449251) (lf 97317584773261) (lf 97317584773261)) (node (lf 1378164161762451474) (lf 2031736) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 2023635) (lf 1044923084413141012) (lf 2023635) (lf 2023635)) (lf 16846332147)) (node (node (lf 119307817394313) (lf 100065222246416) (lf 119307817394313) (lf 119307817394313)) (node (lf 1432179870104207390) (lf 136353669906516) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 2072797) (lf 15839002732) (lf 2072797) (lf 2072797)) (lf 16980599019))) (node (node (node (lf 2617368583) (lf 3359007) (lf 2617368583) (lf 2617368583)) (node (lf 31338833174565) (lf 9372080980121890029592) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769480) (lf 14161412144) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803303) (lf 15570796648) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 774698310208405636) (lf 3424597) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915728511141) (lf 136350717116456) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085573265) (lf 765699906978791436) (lf 123709085573265) (lf 123709085573265)) (lf 140203907735787)) (node (node (lf 10403094675) (lf 3441023) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220161190) (lf 136352327729216) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901705) (lf 765702107344224292) (lf 8120901705) (lf 8120901705)) (lf 139104664576213)) (node (node (lf 156132396138508) (lf 9298023783451228373008) (lf 156132396138508) (lf 156132396138508)) (node (lf 175926223028280) (lf 9150593966940080570422) (lf 175926223028280) (lf 175926223028280)) (node (lf 1013431976714764496) (lf 1062939679261130788) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 139104664527037))) (node (node (node (lf 40134926016521) (lf 3326247) (lf 40134926016521) (lf 40134926016521)) (node (lf 57728186064937) (lf 136350046027806) (lf 57728186064937) (lf 57728186064937)) (node (lf 14832771213) (lf 15571083368) (lf 14832771213) (lf 14832771213)) (lf 8855486620552901755048)) (node (node (lf 927828394321764490) (lf 3514795) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 35737416605737) (lf 9371954888128416448552) (lf 35737416605737) (lf 35737416605737)) (node (lf 1990867) (lf 846773496364531724) (lf 1990867) (lf 1990867)) (lf 62129856946225)) (node (node (lf 116558434312324) (lf 6715326490739862650896) (lf 116558434312324) (lf 116558434312324)) (node (lf 12819341491) (lf 138553498501216) (lf 12819341491) (lf 12819341491)) (node (lf 680011) (lf 93469226237994) (lf 680011) (lf 680011)) (lf 8523800631)) (node (node (lf 105014031999119) (lf 7600770210677578252312) (lf 105014031999119) (lf 105014031999119)) (node (lf 1459221259681832964) (lf 9298276011418640646208) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 1990891) (lf 11140530214) (lf 1990891) (lf 1990891)) (lf 1148555360443678942)))) (node (node (node (node (lf 1138823) (lf 3178765) (lf 1138823) (lf 1138823)) (node (lf 8265006124671624741008) (lf 105563317338136) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1035941177416278150) (lf 122608164110348) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16443547813) (lf 855780690384846896) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379454317793297612932) (lf 3375425) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 163830185680906) (lf 9298023791147809767454) (lf 163830185680906) (lf 163830185680906)) (node (lf 131405666967695) (lf 1062937482117349384) (lf 131405666967695) (lf 131405666967695)) (lf 1941613)) (node (node (lf 88520417992845) (lf 3375473) (lf 88520417992845) (lf 88520417992845)) (node (lf 132503030833297) (lf 8855337969871575646252) (lf 132503030833297) (lf 132503030833297)) (node (lf 974931) (lf 846773496498749454) (lf 974931) (lf 974931)) (lf 132507057856689)) (node (node (lf 31337759285257) (lf 8264916043329066860560) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126003272882405530) (lf 113263120072776) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 9224371956932425629850) (lf 107764757299268) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 136905708437736))) (node (node (node (lf 11074084997) (lf 3375385) (lf 11074084997) (lf 11074084997)) (node (lf 1324114368224616454) (lf 9298023787849274884120) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 110514274869385) (lf 950356289538883622) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 127555966140472) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7453250302387237781643) (lf 3490121) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416805) (lf 109962437656616) (lf 59926672416805) (lf 59926672416805)) (node (lf 62127843434513) (lf 1044909887320424456) (lf 62127843434513) (lf 62127843434513)) (lf 16980484325)) (node (node (lf 114909770817673) (lf 3187075) (lf 114909770817673) (lf 114909770817673)) (node (lf 16308920467) (lf 109963377180726) (lf 16308920467) (lf 16308920467)) (node (lf 2023623) (lf 90169885884436) (lf 2023623) (lf 2023623)) (lf 2007157)) (node (node (lf 972861642219094152) (lf 123154966773776) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17114341567) (lf 138553498501216) (lf 17114341567) (lf 17114341567)) (node (lf 778271) (lf 747687701855387684) (lf 778271) (lf 778271)) (lf 2089211))) (node (node (node (lf 11208302727) (lf 3490079) (lf 11208302727) (lf 11208302727)) (node (lf 26940786663433) (lf 8264898036627138740254) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695947) (lf 127558314950712) (lf 1695947) (lf 1695947)) (node (lf 128108608430249) (lf 129755123646526) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 43432789811215) (lf 3408215) (lf 43432789811215) (lf 43432789811215)) (node (lf 130304812916909) (lf 9297978760649094119464) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027399313) (lf 882793497290637324) (lf 14027399313) (lf 14027399313)) (lf 140203907735759)) (node (node (lf 1677893651) (lf 6198790635077291409424) (lf 1677893651) (lf 1677893651)) (node (lf 9076653868811560468630) (lf 131954818023496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368585) (lf 1044925284241702948) (lf 14564368585) (lf 14564368585)) (lf 139104664461525)) (node (node (lf 156136825323532) (lf 8855337954478412857360) (lf 156136825323532) (lf 156136825323532)) (node (lf 106115691421873) (lf 9372080996614564446262) (lf 106115691421873) (lf 106115691421873)) (node (lf 1013431976446263456) (lf 1062952877159186468) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 1139548161054572732))) (node (node (node (lf 79791760605869319544422404) (lf 3309867) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 92919941079177) (lf 105563719991326) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906414733) (lf 720652915320127496) (lf 15906414733) (lf 15906414733)) (lf 1925227)) (node (node (lf 9346855575561) (lf 3309923) (lf 9346855575561) (lf 9346855575561)) (node (lf 62125695672337) (lf 9372080988917983051816) (lf 62125695672337) (lf 62125695672337)) (node (lf 102762974726248130400632900) (lf 882808890453426188) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 62129722695761)) (node (node (lf 1677910023) (lf 9297870661063897497616) (lf 1677910023) (lf 1677910023)) (node (lf 12685041835) (lf 139654083887216) (lf 12685041835) (lf 12685041835)) (node (lf 614427) (lf 1062942981286101034) (lf 614427) (lf 614427)) (lf 16712130743)) (node (node (lf 8191210140627843072142) (lf 92369177608216) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13490495621) (lf 9372026963314640552008) (lf 13490495621) (lf 13490495621)) (node (lf 7852597349) (lf 846773498377797674) (lf 7852597349) (lf 7852597349)) (lf 9408965512754617893054)))) (node (node (node (node (lf 1089541) (lf 3162383) (lf 1089541) (lf 1089541)) (node (lf 10773348923201055662084) (lf 123155503644696) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 57729259986953) (lf 950356288330924052) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 936852088397889584) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739467) (lf 3506497) (lf 1006739467) (lf 1006739467)) (node (lf 163834346430474) (lf 9150485867354883948574) (lf 163834346430474) (lf 163834346430474)) (node (lf 131405532684431) (lf 6493992579054663139336) (lf 131405532684431) (lf 131405532684431)) (lf 13429734148749317144620)) (node (node (lf 97316511015049) (lf 3506545) (lf 97316511015049) (lf 97316511015049)) (node (lf 132504104607889) (lf 9372062976718496792620) (lf 132504104607889) (lf 132504104607889)) (node (lf 974871) (lf 114358739402766) (lf 974871) (lf 974871)) (lf 1085498367919587504)) (node (node (lf 10330573028832560988180) (lf 109960827043856) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16980091053) (lf 138551887888456) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 12751994942) (lf 8389369941) (lf 8389369941)) (lf 136905574121688))) (node (node (node (lf 13221601413) (lf 3490073) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298439) (lf 9150485864056349065240) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595131529) (lf 1044957720237375526) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642281) (lf 13959299128) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1140957189) (lf 3359055) (lf 1140957189) (lf 1140957189)) (node (lf 97318390292645) (lf 138549740404776) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192721) (lf 12617580552) (lf 62128917192721) (lf 62128917192721)) (lf 9298240007368016167084)) (node (node (lf 7674638247921714299016) (lf 3416479) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 34638441930791) (lf 131953610063926) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 96766955749396) (lf 1777753) (lf 1777753)) (lf 68727597867109)) (node (node (lf 253979) (lf 139647641436176) (lf 253979) (lf 253979)) (node (lf 12819292319) (lf 139654083887216) (lf 12819292319) (lf 12819292319)) (node (lf 1826975) (lf 846770199440212004) (lf 1826975) (lf 1826975)) (lf 14020088513050675347548))) (node (node (node (lf 13355835527) (lf 3227941) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 94568603549726) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027415749) (lf 127558315638888) (lf 14027415749) (lf 14027415749)) (lf 136904835899561)) (node (node (lf 9961593097067773902854) (lf 3359067) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 130303739076749) (lf 9150449844055423057960) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353737) (lf 846766899294666764) (lf 132506252353737) (lf 132506252353737)) (lf 1144046262788374758)) (node (node (lf 5704425477) (lf 7379382255796850196496) (lf 5704425477) (lf 5704425477)) (node (lf 31339772715033) (lf 131955220676686) (lf 31339772715033) (lf 31339772715033)) (node (lf 16711950553) (lf 765703206855852070) (lf 16711950553) (lf 16711950553)) (lf 1135041812513980628)) (node (node (lf 10551960982613777399830) (lf 9372026932528314974224) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 869299194305052832) (lf 9298059838636526469184) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 942183) (lf 114360215797796) (lf 942183) (lf 942183)) (lf 2089087))) (node (node (node (lf 92918464454791) (lf 3211569) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447402121) (lf 123155906297886) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062963874826322060) (lf 8559919828922833928200) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 7315742763)) (node (node (lf 44531361898505) (lf 3228009) (lf 44531361898505) (lf 44531361898505)) (node (lf 62126769446929) (lf 109962706092076) (lf 62126769446929) (lf 62126769446929)) (node (lf 134704738771093) (lf 12617613324) (lf 134704738771093) (lf 134704738771093)) (lf 13577312605488510992464)) (node (node (lf 3691241495) (lf 6715371526736136437776) (lf 3691241495) (lf 3691241495)) (node (lf 16845873323) (lf 105565330604086) (lf 16845873323) (lf 16845873323)) (node (lf 1810643) (lf 936845490254381104) (lf 1810643) (lf 1810643)) (lf 17114783927)) (node (node (lf 123705863954585) (lf 94568200896536) (lf 123705863954585) (lf 123705863954585)) (node (lf 14295801989) (lf 9372081019704308629600) (lf 14295801989) (lf 14295801989)) (node (lf 7315693637) (lf 11408965674) (lf 7315693637) (lf 7315693637)) (lf 3260675)))) (node (node (node (node (lf 4630585349) (lf 3375377) (lf 4630585349) (lf 4630585349)) (node (lf 94569275629700) (lf 139648178307096) (lf 94569275629700) (lf 94569275629700)) (node (lf 57729259970569) (lf 1826976) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 104465416306736) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597722763) (lf 3195205) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 9298167906335885885470) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125265038) (lf 747672308692598792) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16980484331)) (node (node (lf 114910844559503) (lf 3252619) (lf 114910844559503) (lf 114910844559503)) (node (lf 1080969475564863632) (lf 1687630) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1777863) (lf 792721505279934484) (lf 1777863) (lf 1777863)) (lf 1085497268139327664)) (node (node (lf 88520954929301) (lf 131951059927056) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738356211743) (lf 138552290541646) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843421) (lf 13959954512) (lf 1843421) (lf 1843421)) (lf 8523833459))) (node (node (node (lf 7231862348606289805445) (lf 3440925) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035927981128999046) (lf 9298167903037351002136) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8560262142083443769540) (lf 116010288349232) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807456308923179341512744) (lf 1062957276816310340) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11610988683) (lf 3539279) (lf 11610988683) (lf 11610988683)) (node (lf 103915460059301) (lf 109962437656616) (lf 103915460059301) (lf 103915460059301)) (node (lf 16174948559) (lf 720657313635139596) (lf 16174948559) (lf 16174948559)) (lf 69826438324303)) (node (node (lf 1543675923) (lf 3539325) (lf 1543675923) (lf 1543675923)) (node (lf 93696104703966975552176150) (lf 109964048269376) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973385241) (lf 114359142055956) (lf 5973385241) (lf 5973385241)) (lf 13724936103172250681444)) (node (node (lf 10671579275) (lf 7600923328666862616592) (lf 10671579275) (lf 10671579275)) (node (lf 1144019871287656606) (lf 9150449851752004452406) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1585320401457348696) (lf 8560081973902582349860) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1711436585663037532))) (node (node (node (lf 13745036271623) (lf 3162407) (lf 13745036271623) (lf 13745036271623)) (node (lf 31338833158153) (lf 105563719991326) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906463885) (lf 1540191) (lf 15906463885) (lf 15906463885)) (lf 132506789159081)) (node (node (lf 113810124972175) (lf 3408225) (lf 113810124972175) (lf 113810124972175)) (node (lf 8707709976289488486540) (lf 9298086847040151207976) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8855446076609906933904) (lf 8560036924712169029644) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1144045712696983758)) (node (node (lf 83572884127876) (lf 9297843639466133225488) (lf 83572884127876) (lf 83572884127876)) (node (lf 66524816023593) (lf 123159530176596) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711884953) (lf 1062940782262845478) (lf 16711884953) (lf 16711884953)) (lf 8121147447)) (node (node (lf 88521357615247) (lf 86871619387416) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115624206496) (lf 9298086860234290741312) (lf 106115624206496) (lf 106115624206496)) (node (lf 1925349) (lf 792724797640802342) (lf 1925349) (lf 1925349)) (lf 14093884494345342271550))) (node (node (node (lf 92919001325701) (lf 3162419) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104984289417) (lf 139648580960286) (lf 128104984289417) (lf 128104984289417)) (node (lf 1695823) (lf 7674512142180183867400) (lf 1695823) (lf 1695823)) (lf 16846266603)) (node (node (lf 44533509398541) (lf 3195245) (lf 44533509398541) (lf 44533509398541)) (node (lf 11216124835161333661712) (lf 139649520484396) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 8117540287063797563540) (lf 127552744914956) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13577312604388730732592)) (node (node (lf 12282175639) (lf 8264898028930557345808) (lf 12282175639) (lf 12282175639)) (node (lf 12819194011) (lf 136351656640566) (lf 12819194011) (lf 12819194011)) (node (lf 1827019) (lf 11812470832) (lf 1827019) (lf 1827019)) (lf 13872496543863466164312)) (node (node (lf 106113677861009) (lf 109961363914776) (lf 106113677861009) (lf 106113677861009)) (node (lf 5302198343) (lf 950336496316022792) (lf 5302198343) (lf 5302198343)) (node (lf 15906709733) (lf 12617859114) (lf 15906709733) (lf 15906709733)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p30198 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fae24786d89f831eb43d585e89da31394768484f909e3f041e44fe98b6a1ebc1dd87ee9fcf13942d185009fcb13942804fe387da13f27f0c5ff0d6d3f7e0e680b102693f7627284fc9fb7239c4724fd983963f5e41e88309fab06dc0b68f6903ad024e73a81968123024400480929fa716843e747978c3a17fc3cb4fd18a1a16fa7e7c1551f1b13847c64fcd8d8e1b2c2f44fcb8abe06b27e3c5ad1f8d3f264a188dc9f2b16b47ca4fc78b7e23744a18f95908e25047ca4f878abe3e1a7cbc59b1f2d3eb62d88fac837f06fc06c81e89f3314fc2708f989f8b39847e1c3c711ca3f0647388969f7f156c32d87949f7b23747ddc94312813ee62d386a90fa13ede2d6876707421f6a7dac8dd1cc13ece2d68767074a1f6a7d8c3b7030e399a7cbc3a31f2d3ebe2a285be9f5b15442ce85ca9f571f6c7d4c9411286223c1e34fa78ece0e847ce4f8f8b623e3a7d2c8bd0f753e8e49b89349f432324473893d0f75231e49388c69f3f1664270853909e63a247304f9d8b5a1e6c7b687db1f3724d449b89449f3313cc0cb88c5126e20c27cbc5ad0f363db449a8937109225147cac1d70a2e1f6a7c9c7af0ed63e462da83af0fd13e3e2ab8f7c9f1b13cc4638927107e072a7c5c61d0fcd3e263dd85bf117b22f449a4f8782fe06b27c2c0cf02113e0e39787ba8e931d0c3a485e89f03239c4274f7f9d06072a41ec93710793df62d085ca9ef712dc02e81089ef32394473892a9eef0e7c3588f75878e3dce4238f719286223a7b7c17f0eee0d227b6c79b0f753dae0db86b11ed3072c7b3c8471ecb250c41d4f6382f6399a75ec5b11d793d862a887909ebf00a410b4f5d8b460fb427f4f5b86c2152c0cd4f5981463b0a42fc06d10be24bc402462b8c5a18ac29a4f578d121b5a7aac7af1ea71ddc3f44ea986ea3aa414e4f519256239c41b4f4f8146031a7a6c5ff0cc93d2e30086649e9304440634f4785f2241648288549e630cdc30b8f309e8b188c78b4f438c521b5a7a0c55b0a693b3631486891d9a090279fc70f0bfe188c13a86649e7b18343a84f3b8cf60a4a79cc62304ea3bda2e2c51f0a42171279bc61d0dad0a4e04e8292877f0efc36880e69e6b16742804f338ede156c33087929e63091c1164f2f81520a72796c86910a53cae063800901c5229646d88a49e533bcc4294f2788be11c42c74f258066057a791c61f0bd13c86203801487d313b41f44f1f90aa241417d4f1d8a9e14d278dc6010ccd1e5e38086668f1f1e3c290879691ef247c47b4f19838a070c00a4f1780aa0902408c93110213c562d387ce9e27250c4904f1190da1fd475c47f18fe2001a787c0f105f13c3619a83249e17217c4978f0990ea0be23f9c7f3000d3c1e30586b69e0b079c0714f03923e2402780cee5060121fe2fd84ed07d520b6416891f10251176235845d0b1d20e6497887e9007066c3eac80310711f363e6857b0fa93bfe02d85349dfb18743334efb8c3a199248ec90b12393be648288fe85a700d4169821e9de319dc7784ef780aa08f277ac811120b24c443b47ff8ffe2412779c92f10bd3bc604c8ec105293bbe01e86110449218e47e86968feb1fd443148f18bb61ffc4784eed80ae125c313840e9dd719dc1484ee98cfe1a042c74ee785f63b9642f892f10e93b8e2f48015046e17a400a87791dc306241a64edf881a005276ec60f0e52089c00683309db72184435c93110d53b661368ed904463b3e2ee85df1d9d3b66004800b047a178c14e48838d060a723fcc7f911053b5e57a831315493b5601e8ed38c220fea768c5510a0521a649788689d9f08f4766c00f053911f6291834c88ef11f42bc8476902b236c40a4ecb923e2282764c03d0c22088a763c90110af247c42b48ed8fea23b42ed4ec581523b0e344829c9d831a5c75fc869125e23f275ec59d0a9a172275dc7c3059e1ada75cc047045d3ade40f8eb59286211a759c6030cc503a62c5847481cf039c00780e89d631ca43aa4eaf9366286c0328b949d5b0114588c615045d2a9e553863916213aae14482810c0a198a754c0ad0b1d3a9e314867d0dbd3a961e58ea3924a249c44945c58b6217143f3858909313a86494891511593a7e2d8855509b21722336ca7114f618d453c466b8cda17743354e9d85ee281274dc5b109ca153429a4c9984a2091464c4e998b62155c2e54e978b6212f4227849a9cff16cc73f4e9581460aec0634435886a10b429a4e938d121b62748c7e50db511263d987b10bd1110e224851f08853a3e34386850b1d3a362ae81ae9d1715740d84e8991be191649b88c48c8719142e886429d0f231c493883e9d0b16540e485bd1d0720f445ec93711bd200640088bc8a23145c28887da9d0316cc201844f0976126a73fc403093d39f63d787ea9cf716c4265859f0b8d39e63d487d29cef113c23946dd993a329412a8ca88db71b742f186da9ceb211c4a1882e9ce7157c0d84e718fb639be42788e712950e2629a87790bd106ce345858e835306cc29181a8870f0e242c683869cdb184c33d86c49cd706040de81f09cd31804331469f8d3e1abc2f446b18b5e06dc73146a18d421ac42f44e67838207aa732c54b06b61e0a731c39f1cbd39862d485390b2216fa72fc17703ad39762d484b70a8a170a052c5450b75028605080a50b1d396e2ef8e598072089a72bc1490661) (ReplayFast.packedGroup 6 0x24bc4834889925e222240bc92f102d176e47585da91a323bc2ed457391ae15ca467c8d90ae514664698518916b234428c48b391aa1462415c8cf0a311136459844c8ffb22d422641439056050a003c7fd000d1fde3fb8006a19f185411845bb8b5216ea866c17703af16bc0eb45bd8b5216f27f1c54f0b463f8a865c17b03d51f7e2d687de9ccb1d7c7324e638b5e398a7c5c5b51f153fee2d88ffaa137157c84d50c9840a40d27bec5b51ef921fe013887e9d63183c75850c78c523a4a73ec5b51cf91cb6273872c829713a40a545cd8b6217322e5c5b10b9517262d885c88b8f16c42e3450589ca141227fc4e509fd140e2728502893716cc24d45cf8b62173a24ec5b3093912662d98498893f16cc24f44a18b6612823f7c5b50fdd1f9e2da87e68fd716d43f550c582fe39ca0f7c5b703dd07a62db81e883d716dc0f541ed8b6e07b23f4c5b50fd11fb62da87ec9f5f15547d7504f876e413a82dc7a320b541161d990449db30adc76c4e7b8aaa39ea735c5b71cd5400e3c8878f20be1da480141f18b6e07c2861c4050a6943060ea856f090902960b885450b52066c7fb80a4a17f113c23c4803900623a23c6c55b0cb61e327c5c7751f1542f63a787471f9942ee3d18f5289fb18ec27e50b98d3640aa85bc1ad0362056c81741bf8b6e06fa818c3b7030e0d22803c3e30d1e11da7d7c5b10b3e132c2e44f0385ea1bf2494c69711433c0c45048c9836e3fc2462c8c9127922b62d89006906f1814333483582fe06ba3c2c5a91f5d0666034863b033113f627280690a960d8c49485170a26066c41a8837122a239c456892b084e1e241f1872f09f906662a58155207e1e144628517126e20c40cc47858a961ce481f90310f0940fe2a5859b207d429e2a5836300d218ec85350b582f6399a2dfc5a90b7d24a6272854b06c618ec85a87870a2a24a4495891511ce22b441b842703260f8c0a684fea16b152c1b180690c7642ce0cd8f510f0d42c60fb8fb09ec716c40fb8f629247248c3bf50af8b5e05b40eb4f13829a3f9245bcf13116d42b644783c88f4f1e9c3d285e89157249c45550ab9fee064a852c6a5214920ce419892711260f1a44dd08d0789211644d8844a153168480950a7a11e066a852c69b0bd1428e2d09028a1431e1c4908941928616b44a087daa13f16c47be4881923e220284ecf790f0d3f1e7e3850d0a1639c284dc76f0f29404e2d881fb202542661ac90978ebe1e1a7a9c5b7077a3d4a84ac0c1002913c627084f0a0d341a41e650938b62172c2e384dd040d42460aa8f989ee716bc7b9508f8a2e1e1a846c83d1121422e1af83ca961f18dc31d8b0ea1130ffc2144fd18aa23f427c6c5991f19421e1a882f3079542162af8790a1071dac3c847fb800e236c3fd50818b2a06dc7fec5af1ff941fe0b681968a0313942d28500a0fb3b24221507b88a6163a83cc35f1b1941de031819aa0eb05340e54e5f8b5e0e9472f503d8b6a40f2839c26b193541c641e88209193239c4644829913620a2837c943116d41b62d0819d8b6207dc2ac85ca832706742868192a0d715c42b181caa0d3065c833cff511253f462728fd09fc713947f14f5d89ca3d72832c8990799244e48a8912a0c7169c830c6a90f95417e3b686470f1941762d387caa0b716d43b587e89fa31d2c7e8501b8a7e406a36ecde104d61b7282cc5a70fa1239647288e7112e0f3282bc4c31cfd41560aa81ca9eeb16bc7ba4e718b5a39c27aac54b1ea9414e2a5859b09c2055439c84f320a340c43c14fab8b5a3eaa81fc4e102aa40fa827c5b7030e07040f8504d8c6a10a2825c44f0b1d40562d485930f364052819c59720653d560cb8f510f050d1e1d585b11ea90d161a28533068d412642188e7127940ce3cd875d09c214f439c9032a08f16640aa816d1f3139c673881d6a08b1ddc810504382fe154c0d650218b6a4082820c57b0afa0e2a81fc73909e53ec62db8fb0a07b0ee47aa503b8b36152c39c8fce9ee7075c7b983caa073123c0734f719ee20f2281bc0831d1540d62d89012a06713cc46288c9126e239c4918945127a1dfc3ec86e30f6d40c63228922a05f01f403a80149f3b1d747ce4f898b52150c2c98f88910b250c442502d92461e0a466c943119a1462815c7710eea17a27d9c5711f6514062a98500a05316c426b85550b8d226644d8898a04f252445dc9151175409635484d508f1408e0aa87391f3140863d187e8a03f01940cd501d8a5e111280dc155032d3fc62d783a51fe140662a185950b7d405e35e86f6a02b1f6c7de85bea02713742e64e678b6e0eec73350118a8e18d43c345bb8a8212c42dd500f89ce163a806c6230ccd402e0508014a0131dbc3c850078b3e13442e350038ca2400c2f44fef872a3fba802c0650329400e34d87a70f953e5630282209ecb072c7b28f949fff16dc7ff4ff18f363fc472f50018a8212cc2de4fff875a399a7e8c5a50a013ebe2ca8fae908f223c44b894311ce211c4728fd103ad3cd62728f349ffb3ebc0b688e903ae214644d88509ff7167c26985c89ff316542a28faf032e3fde4708ff5924e20ca7f9c76d0ed217a27f8ce6f1f653dd67ba81d6926b24dc49a87bc9fdf1ea43e74fed911e225c4a188e7108e23940eb85650b7d3ea61d08fa91f6d3dc67b889408b1b16d41da81eb0b1a1fa27e4cfc9108d)) (q (ReplayFast.packedGroup 6 0x14ec51951c7a38e16f28ffc60b05ae089a8fec171032d23164628f6ca3f7152c4678ff50f0e145c0cb51f980160a728fbc09d051d47d626285cca3e70b1444151978146465a8f8c5650ac639c28f7c30505c547b614d85e8a3d705c47aa51e989a217328f3cb7f0e722e028f2c86b10ed478e25b85c0a2cf16548b351e1873e05dc49283c6a37b16548de88eea3bf021c8eec17f1d15476e3ff8696a3b321a414a510fa146168426886a9221e3ee28ebc6a91ced475641e81cca3a71ae438b4fa1a07e1e6c39c8fa0a3a3155c45651cf8ede3efa8e3c94111b9059e3d491c682c7059c0068162a39b0e548d751cb875a0f628e4c155124d471e1ca8fb8a38b1cbc83151c384120c5c1ec51c18c4609028dfc5991cc246f646f883d22cd46ee26a8136a3730cb43ab51b78016022a8dac557201146ce13a831c9ceb39d472f40078166001a8d8c035018d23b60548014889b23b422651af87560f628d6c5ff0f1d001e00388a707cd46ae24784de9e0f1a0c7834f7f82aa16640db8f7f0f09468e8d187cca0ef0d8c83b51a981460a728d3cfb311b9469625f849ca3471c3c3c751a186260f628cfc8e9105204228cec5910b793f267e48e609cdf39bc3ef47ad8c3a3f023d5c7e90fda420c3ca87ad0f561a2e30e86010bd102b634580ad0539466e01a8226a3331d743c151978bbe0a728cac6070cfa17a28c6c7770da646328c9c7af07151ede3cd875d0f6e1dfc37187d8a277033c89d8486a32319843ca518f819e07528c6c3b31f821fa28c5c223001208f28c4c25b1c29029603180a4a30f229c42e51859c4213b469b46d18da61b442f448bf8fce1fa435c839d117e122272fc1b71cbd22be457893ca30706dc0eb5181881e14d28b7c8ab116a10a40b4916e917f22fc42881d8a2ff22d44a3513fa27e07528bec6011cd245ee2f28750925724ac8bccfdb0b7d45de3938750a2eb05f40465173813e031a8b8c52f088d45be02e81b0a2db05fc0d8516b880612620dfc1bf125d45a63d387caa1ab20f47d190d49fab233c4558fd4a2cf06dc0e5516580f205f48a350b98d4a42e28b1c55f22be458629981aca2bf157c8aec65d0f29456e32e878e922f245c279515987f6182423c512587fe449273bc4bf1ced218e2ed8862a2af3f242de5155810206a28a9c76b0fcd454604081b0a29f0cb4396514d8a3e14c40d7514b8ece43623fec7fd000d452632b85e8a28f157c0d751458a6606c28a1c8bb11c545060bd81b0a27f1454242513d8d7a12242438515227715bc0ea513987c61cbc7ee513782e20d6c80d51358c3a1b62828d05109e544ce35c87d88e571cac72b48b38b5a05c43b388b312961f62898c483204e1f62897c16d019e06547fa90f6a25b14cc0f550f58a921cbc28283e3085643d4212512b8a2a066a894c58908f5449e3cd91138eba444a892c0cf1261448e1dd911ca243022c88fc01102bd44763d787e8a2371cbc3c851199176213288bc79b0fb1445628b8782a2271af43ec51118a5e1e52887c58908f24436239803707f5442e01980c6a21311442f451078ada1f62882c5710fb53ece75a8fbb1f66397a64cc54d1931440e33885ed0c7e440634b88d911e943fe3cd90fd8eba1f627a8d0ef1ea2425a87dc1c103e143e6009815ea1ef212c45c89308d271a4c3db50f58a2a1df40cd50f38eba1f6a789c72f1e25425e1ad9096a0bf417c3d387cea1e3114c23a50ef82e20d6c0cd50ed8eba4052875c3ff090943a630386b6a1cf11442c750e58aae173a49bc189126d438e2ab85c6a1c305b40db81d49d13164439c8e611d1213ba3e1c7c30b1d437e2ca85bf036e437646e8eb503a9245e32288df0b7d200624186f71002245a826c3ff2099436e3ae90d98f361f6a86bc1c103d1435683587ba927324e43dd4759889e12623a9c7590bc21d4a816c53f0e72165c2798f990c8a145c8164905842e241418150d38ade1212868c6290481430674786d8a17b0e740f850b78f461faa468c7fb11a1423e3bb87e8a033105c4664fed9fea233c2a5908f20353b861198ee09fab3fb43bf4fcf919e3f3c7ea83e30e5e1412800c03d1ff318441134fed8a26108a7eac6350f113f3e45588cf0c6a108c28987869ebf42f43f34ef1889e126a75dc661088510fe201843e814b0d5c0524ead8e5e1eda018c02d006213fa028c18900a214d2742c3f51fb932662ce85c6928700e4281493783060052498c5ab218124be2a990b6924f16a47fc49258b523fb248fc5af1fa924562cc8fce908f16a4423490d8b523a12485c2ab1de1241e2d4900091ff17f47af48fb8b363db2477c5a9203123ae33f8eba91cf093c64c48db84ae3ab20ecc5af03b1170e2d485c2890b16ac24244f389c213ca277c4e109dd17062d485c08fb716b43ed41dd8b5e07720eac5af03a9076e2d781da8fbb16b43ee47d98b5a1f623f0c5ad0fc1122e2d5848a891316ac24444838b56120a243c5ab090d22ce47388b2904f239c413484391ce210a457c8e7115d202648f88088fe724c43f9489f9262227a42ac93110a9236649888fe904b245441248b5924e22d2467c9271249223649b88ce828724dc0a14573928615ca3fec88d0ff9235e446890c91ab223447d48c1911a2302453c88d114d206e46d881a9017236c40548879216221a2edc92f0bb51fc649787f091a7) (ReplayFast.packedGroup 6 0x4c6e08d80e6a633188c11d53178e460ca2607cc0f184e0ab462153159892304c1518c3aa6273ca4115530d8c0a09f40178222980f09dc9864c019802301c612531190b6202c0354c07980e098c627530f9016216a95cc81701a5310615192b8847f18a411f4c31887a0232611d30f1882308c1238c30a61f4c3c610825918654c3e12682451849242e2fb890aa61b188c027823ea61719dc14a50b382da42ca625c6bd16b530d6314823a9813310c6048c3518954c2652f8b41019e2652736c6710d2d302e2408e6c98033004135825f18513006605826118014c1e016808ca60b188c2f44c05988a4c1c9828c41048e097c6025307988a090c6118c25049a099461092ff18014c16121824504b2096c61992ff180d30161218c4518624bfc6025303809e08f2980c04f047130d61268c3498af479417f4c098486310c625826504ce302462b92ff809e4bf6311823ca44f16042ba9226956316cc2da8ab90d7a2ac297dc0ef008601aa109c87910ae084a97ccf2925c54bde3cd8fc6a5eb08dc1a552f3808a4b72978c27325df013c314823ca5db0cdc1164231808a08c2975c5b30b6a1b6a974c67b05294b9e37592e58c2618fa971c04725b94b8633b885325bf21a414852dd8c2e08ba96dc5b30b6a1c0436d52d98cf64ada96bc67b25954b5635185e89623011c58852d18d124b428cec53923394b4e3b3853920294b4631486dea59f202443c52cd91aa219a965c09d256f4adc17c52c98c523bda109c02304253cb67968294988b31146278c4104ba3092963c5590b954b162af8794988b4b14622826118454b1612c82671851023e2ad855f011d4b0e15092c1803a085a95fc683057a3cba95ec5f925763b1e7638696a573026495c4feb8cfa18a43818feaa577008c10b52b98cf60bf495bd1e505294ad62d3858ea567011c9594ef59dea02ea959c6151dcb0bf4772822ea56317442ea8696a55f01b4956c8a710194aae04c8294a55315641008ffaa54f0ffc252848497db150c2a08beca54b1ca419852a38aa216943a58fdc8d9b1b342048498a543168c22784bf0d4e0fd4239529f828e029c00a527d8a82170a8a1c05524c93f562a386351fa91f6625586bd24fa1f6428585130b7a450c241527d9292252c45d8fdb090614242de51c78a8212c48e3524b99ce36f41598e1a8caf195c3c94c9d858649d264bc6090c1a1f3255fcac50c6a2afa64acc9704ba09441348c94992f325c131824b19392c3e5878e1c992f49f464b4b0f9ba20ab467b46af872a1e8c92585a70d5e1f42553caa5161e2a9c58a529d805a023a94dc49b0db14a660998d94a4970e5481087a30fd6492c8155281a5324a0467082a919ad4a061559280a53333d46e782a71bf9492e33e868924961f4294bc1110256126a0b0c0090022058294ac7011e994a4e0ef80a701c54a463058222a51f0af41ec528d860a0f62945c82911d14a261ac909ca50f12f42e352858406427a941c60f04414a061598db6a4ff00d410f51d5a3aa2122727c0a12215380674181cc9bb7370466c82b11bb5374e7008e1f05420a941518dd31c9e47fc67c527d84ae36b284ec5430c6e42742df527b84f2087a93cc0a12172031a93bcb1906b627e293ac60b04413c5e0198164839f18a478b41c7838e15940e75273890e49c62b085bca4df053492340e181c20052936c72f1fc549ae2a284b300ca170c7fb90eea4d329ec3af8a6ca4cf00e401e84fea4cb09043ba86290fdd495e1ce86b91cf947c60bb875f0a860e948f891a7a34e16fa7afc7d11ebe1f3a8f5c8cf1fea495a7aec54f1fc63d74397814d23d5498e42688bb109616bc06783ff116a49862b38484a4bf152c0cb525d8a9a16742e552578a96495c732525b8ada120a92cd127163d495e7898196a4a315342ce924f0e52395c92842b585de1a5415a52559192277a8f5c75f23d5494e3038750a49b3f749268fe4a4a31d4430684fea49f3f947ee8149249b00ec0af524b8af615f41c64e6f874a39bc72f5249a48e137a22ac4550029491e2a78f5ca48b0a7434486830e3542e6019803709fd3d7e3d190b91ebd146645d85188e570e343958386a48717fc14251ff806a47fa920c09f01c948fe0428b96a47b15142df4f918f5e3e4291dc8d510b948e60fc83ad07b948de0e081ec888b148c29884449f933f2486652359cca3de43c2523382da472206ec40b01ba126a918cf29045d483e2f38754810b021490741bd8ece40520c0c1bd030207aa48bc591122d48be8c383e6800f02dc003522d8c7e01b4915c80b11f148a60b889269eab1cbc7aa52278d561f42912c1c30661485e0b8816d14d944b62cf92168127055429f81b70125163689685cb0a42148c2c6512d8afa15ec1da912d24470ed43f451d38d1e474a8f4c59f23d148860aa8d2aa43f18d46d250918b3205c4848521d836e42ba90dc8cf0f0d486635587cca42f134c2e652158aaa135c2e752138a960194877409382ee024c866512f87fe44ba908cd051c560ab46ee481390ae204a907c65f09b6110a5d1c739174548269049211241e37ba908c2a1055a3382907c2a719cd48266de92091b6d483615082af1bf9482e1548e1aa4130a8c66b5207807248163078226a40705b404990aea25f019489744398ac616fa218c439086214d2900c6210c3e14d2519c5390a7e))) (q (q (ReplayFast.packedGroup 6 0x1cbc88a541f87ea1412a0ec44f098211e2a0dc14d23f550666d594179b4a1df46c653e58ab24f92a0ac8990791504e17b83c8a81f0a641c7540185d60f229fbc2e502714fd605c81cca7c30bb41e6484f8d2a1ee22e2c3611b190fce02a80e2807f0fcc01890b924ce00fa297c84f03ad12662e286cf098a15e42bd84990a5e1f9a9e2c29d07214e669cc8b28a74f150c1d1875d02da4d3461c88dd27ee39c29ccc77b28024f144a58fdb281e50449d3875327314e9e9e2894b1fb650449d38a17128a20f49f0835516f6410c0a693f4a823150c9f9540fa80228c4a0753f5836e4fd2a07d25d281e1ce47cb540fa74e2852a00d4011655503616e8eef08ed502e292858ea8130fb42215407829a46f2a02c2f7019e127a83dcf1920f5500e1b089f8a80340f499c8b18a7ff12f42e453fd9dde0b729fdcf190b1d4fe61fa9328a7ef15942df51778ea616242bd917707ea181c23953f58b36072a9f9c5930b7d4fc61ce911ca0cb0e7c59d492da0ca24b2518c59f258d25664ac84af096a28c24acc957094e256251dca35147612a44ad51158a1a44529dfc42305ee4efa9f7c36120fd486e28b921a9e7b13fc79e8fe4a7db41240e653eb922624ea9f4c2f713254f9e74e8950884718d42a388cf0846144c8084841922621029f2c4dd0b9d4f8e0aa89f8a7c31d741d1879b1f554f7e1d18b2aa7bb0d549edc361141912960be84a4a7b32d8c3678b5497472e8c5d750c38ef2430a9ebc2f716c54f561788ab2a7a700c40d753d18eee0ee43f653cf82fe021c74653cd819e2802752cea50f054f2e1d18a0aa7930bdc1e653c78892163a9e2c3a321b54f0e31a9096a7831ce459053bf91260f3279ac54d1e692e965d28bb4a77b0bac57f53bb882e22d29dcc68f0f7144e61ad8b768f1320444034423919e22ac3c4913908454ede17b8b6ca727224c1e551f586c2152c3ae83a327253ade75b81068b8b1b3c26291f50b8a171a06ec4c701b94ed61508dd0a7671d7c1aa8782a76317fc33153af87460e7c5e5485f91b6011442f53ad8e721eea9d5c3a316d11fbe3ba87eea7530e7c59a53a78eba0e8c3cd87db12963e0490e46a58e9e1a943e9517b8bba45ea9d2d2010cc54e8e1408f4505152ea639c8ba8a7434c0c0d850518a7a41429cfc09f27354e760bf834ca73701340715399974636aa9cbc35b17014e5601c8224a7271e0c4908eb51f76441485750b380c642ca9c8c43d0cd54e3e01c9370a71b027c071538b881614d29c4c239047601643155387847a01641a444a5880e12929c2cab118d101de03b823305013b8e1958ee29ea3018c31b8f50a7071b8431b8abea70305241c5537f86b62e0a9bec5210a460d229bdc5df0bce1d429bcc0cf0909423e1d9908e9b133624694818f191d4dde28e858ea6eb1ca49ae53738c0e182428253718c16089a9b7c31707bd4db614c838ca6d7183c11244038b66100c2525369861a0f6223ec52108f94d9e2ee8240a6cb0ebc1ec5363819e22fa9b0c52122394d7e027808ca6bb183c3a8535b86c62b125d2c7391749483e2ef920ea6b3152c0cd878700ba18c41444b7d94320d6c5be5357a0fe3fdc91e53558d1e1cbc3e95353806206aa9a8c0090016038a9a6ceb51f764d329a7c3a31eea15c47d5534d874643cc2b890aea6973ad47dd81d90ae243ca9a4c54b06c21e1a859c54b21654d1e2ef85e30cd14d160bc814aa2c314848b0532d82fe4cb40d84073809a00ac046407180e2000403947818f02142c3c4515182fe45429a1c7770ee20cc2750c7891d42108a9a0c4c70b92147c291849b0b1607a295ec2b325794ace12892b2a67f16548d352898ebe4a2283bc54b20ed3d462a58f5095632ac455a52c385464aaa905c25b258543be150920a9d1314e474450978a96425a271c54b21dd050e27181429f2f06dc7cb44fb8c1a13ea99ec79b1f6d4a5630e9294a50f167c943527b805e49ea99dc557210540ce2d69032a65f05ec9974b0d8a9a2c32942c559250916360fe858ca1c7168487150238b36408a99cc3551eed4cde3cd83a31f8d127e42781d888ab127c24e840b08a94cd62dd84b12667238c48986fea663080c92e532f83ea3ffa78ec7750ee23f047e687ea894b139478e4483894a0ffc241449189221b6295ac1c10b6e1ea495a532d8a420d2a995c0810ccd471e3b391c6a65315342ce8fdca3e7155c2cf85ca992b09e411148e7992a47cc4738db104b63282222c4451d154c9e28b81d6a64b0c4c1f0437f86fe163a6face131bea0abc6f64e1385420aa4709525f8f521f427fec7771ff947ce64a8ca91b7e09246f0518b84f64c8a8a4c55109fd3ff60bf85349dcb061c1a64c4f86c2497a589c44907152c362ce84fe89f713ec1fd4b0b8c9a452248ac53f12291eae2ab876b0f551efe1778b0a8f731ee42b187be96171a5437d498f8ab23df24c6c1b71f8d262e2d985b11316263458984a91619263625684b31615262e2d985b1131e2634252898a988716540db92f69873158c2b88ffc984b310c6128c3881d7002400580ea986f188c1368605231530ce05191f29853011c7724c27809e0222612c2a1184d30866128c211852091c61b4c2184aa09846104c259866313c1258c24a52300d494853238c0a4c8601a82229807097c1238c02a63f30b461d82a118914c7661d82a71825) (ReplayFast.packedGroup 6 0x4e6221fc4bb087d4d060a3815ea20f139427387568fc307dc0bd90d68a630ee43d5451387821712243c489090e144c883448b81be4d040fd85790afa126c29881e883b7076c0ec85150a2e15bc2b8848b204e1f82a49c7af0fcd5246430889f07cd523e00c85ed291b107c1f34bd181da51945e884b517c13fbe2d2874b1fdd3dc61d08f712679522e1cf8177291306dc29744dd89ba4392a43c76b22bd521617b88e523c5520e3418f2ea9030554901547f83fe4542a3ec5950b7d51be1d993c78eee447287ac14d031e43d29c3c3450bca1dcc9c3537983120d22939c155123d14461d18fbb1d6a144289dd06f1d6a44ea284c84d24e622ec2848488a68b164c2e04565874612b486988dd0ac93a163a685511d094d060fd9340a66f070c9a245918a7216428a7c773229d01ce0868072a2df151c8b751eb86b647aa93cc4e524f149f62c993369ebb0d6c7ae52638952498a892c4a9224944ce38e84610e2d1a36228868ca2331d2c7f151118aa24442250c3fd0a2644cc25051118e96402273bc51f22212d661d186bd0fb924960678b588d93113c3d486c88fa718a47ab46c98d5212fc3648e770fa618349e345c382ee51ba2b2c0cf095a24942e185650ac214240ec911926f10fce05483f2a4e350544744bf19f6651e24a0c6510f2514460ec81db0ae21442498c4b324f9249625685c121a62372483c4ad019e150448383ff11ba49c48378930912f12b45f847df9282223a3eeceb51f761f743ef8571264d10e61d1888f112e24947dd8fdb0872144266bc2b119ad51ee07985c0a8f323742e054778c0a39627fbcff70329507e3038756844f4814a0f8226a8eb1ec43d98b0b08921db43c94ee3865a3b8aa39c79b0f7951c627484e70661246e48d873ea3c315141a991e08337018c0cd4c398a8a05b41d28767234e30e42b28e70a8df1d9c738546d8aa23f9a9abc54526ad066e1ab819aa817183423946c98f661b24a05546b8ca21e3a869d06f1d6a033c0ed81d90a2a434aa05c5b3089e12fca058758a27344e4507465386c2287a324c6530c9217a2a34c1a30511519e42b92baa8cb51944de84b717a511ee23d8477089e137aa32c4b30962270aa31c5931ed94d161959344a8c301ec746545f889e1272a2ec6b50fa522f645e87bc8b231644277545b8d2a1ef2950c05d035d469622791a48d9b13942d9844f097e1b34950504b8b66412a89fc4ad019e41bc75a85710ada44fa1fbc3f709fd39de2d9844f097e1b3473b86a70d3a403aa0dc30d26c944f6067913c9eab491c7f1814d1ea93f3e2a18635289a12c4470941b1f9d516622d858ea8af3a04331545587ce514e44f88f4a277033c89d544b86c6427289dd13b0a2a1222a1bc6950dff0bbc37f54078e6223c29fbc7390efd45ae22784bb22d549c64268eb5117623749388484a78f16cc366900ea5434a849e3500f8bd2112480753db8eee0ecc3f65399819e44fa939c84d1d6a22ec46e9272824f04a4093871ea04b169c812534d8c6a4cd2204c4090a6945162909144a37b18dc84c50af82aa13ca2e2c5c5163541e6258842a9e3b3c743f44a23855235a2490cd55048a358a2e2c5c520f2248495493391445248683c85c522a245542ac8920a1433eaca2583c694474554a038b7a924305348de8b228b8b500c9cc8a230b8a06dca1b854727be248431a90a0924340d450c8921176d3f7e1d18b6e9447500c2e28a232756280c0db816d1ee9288e47788e911320f1c9e588ef11d222644708ff511be20f446e8eb50b2a06dc0b68f5b1fbe07522e2d43708224e643bd87a314461b8431a85c50b423694734cf8b276239a43e54a23a732171481a903d1b1a0d541b08a228b8b171481e88ef11ba3ad435893db1b1913ee01d84fa924305b42a385af0eba0e8c9a690af124220bc2b5857127ee1e1aa28c2ed0791513e1598d7aa6973ad4258934aa89b12c42e153f79eb643cc20b917ea697237493e521b91ae219a83cd43720f2486c208877b0cd62afc6d2521ba4364e6481a90791565486e83c81b711de237475a88df0d624fdc4748899107a165426a8acb07464d2c064921aa7ef40f4555521b839a0f2405893f69fbf032402e8fdea14342841e35179a2f2225a850cf752436224a495c75d21421e1c2b1892aa1431d74850543f8b4e030c35a941ca77700e410f50af86c205b42a385af0eba4d341d18e71124220bc85785690f0e3d6c9dd884aa86f50fc9549436a893324c6aa82491ac550de591943f286e51227efcfdf079950de0419436807f15740ae803ea0eb41d47f2544b912220f48355437a86e46f2a24cd8d169a50fc1af91bd029a455455750358b4240d2a23cf7d0a424082a22c72f1e6917162e28a0291a3055c46854438e8e453aa20c24f25e550fe2e289f8a87b03247404fdf85ca3f7a9ccd399163550ee41e9166a8731ab418782e2a3bb020c8ee5437829a06a2a1ac6090c0e3f72a19c14d22cd50c626d8446a85f18d431d8ad4a85b178c35b542b87ee11d2a14c4cf07da11d2a13c93d1fb616ea9abc59326ad04ee26a813aa11b0f2484681cca84b05b40bb8a24a2b3456423a53b7a76e268a7b9c56103992ade1cf81771ee50bce1798ab6a84740f45ba4ebd89a63af248dc5db12353ade5ad80cf134520b675b81d882b3056441680baa843135423b5115919e)) (q (ReplayFast.packedGroup 6 0x3662abec77d1acd331eabe8cc70542330aabec2ad0546351a6bdcd7b05620aac6b24d7b9ade0a8c6bd557b9992334c1528cc69ce702047394f73819e06dc05c82eb020e207c41084bb107a3dcaabcc0b919d955de10085c48a2b224c4558ff50a2a407a816c155205955d67648502aae707ec7d851eb82e247aa3eec3a30fb955c605c8e010b812136428894d109a22ec06786bd090d46462ad876f2321461e8c388feaadf0154072556d842208340bd90fa81270e7c1a980928c4313942a88535069a1e54310865d1ded55ae3bb834c83bb05dc3b383a503b955a6a8e8b2687970f2c61ec2f1155130be61f8c3d066a30baab3c1b70a5e0f2428b888f11223eec41e906b0fb545560ff9154aacb165405c82eb2a71558e2d39540aac30554278555f8b4a13943a592a308ba1f2aaaec3a32101556e021816f0329556639c8916aaaf1dac88e523982da06dc1d18e70a15f0c2c91c49398b3242ba463c8c70ae224e2aaac3cd20ce064aaa9c0b30fe222741f555518b3205540e444478cc2111aaa7c3970f9d55360fe909eaa971dac89155498b4a163a93ec1b724f9551e82488faa2d315642d085c70e964a8c842878f0eda180c2309168aa8b20ec41e8fbb11be1f6c28585beaa8708047c741eb838205ec0f981eaa1af05ec0f990d6aa831ad4a72553f836e0e8c0e6883b1d6a3eec8c1851721b14fb69f68f6caa7b23bc1af88e4aa7701748a35539a5161702084d2a1021107c606480f103e20e741e453939fea4e4a1f7c3ef248e00fc9a043ef8b1615f426783ef018211d2223c55b088d54de24786daa72b183c9ca548d8be25232a9ac1c10f5e0eec1c642939de621a475c85d5052554ce11792cd0c791fbe11d8c350fdd54c635594e4a6670bdc8f184b7266554be2d183ed08e554b62cb87391f3954ae90482d915e942ae85585be9e0718dc78155299f861e12a93c0ef032954960a68f34956f06dc55b552386aa3ea2a90c17f069a06c40d69307809e4c1a0eed26303b929d653a8a7c815702ac0724a758e7229d27fec5b51ff9546ea8d8d48a85b1774a16551b9aca0a9c664499b9366546c4cd551f974a2ecaa8ed3c11651546e39c89b49f570e8c0db879b1f56145c7ba50b38c6e0d8c859520d8b3e171a877c14d038d3d062688c989b9f156410091508c3f187c900843507f615443354dbd8cce19943b78f409b6f36dc90690ef1bdd36de6de8dcf054a36da3d3c5510b4a1e9aa8ccff116cd545e1ab8e32aa2b38cc6e882471bd1544e726877d1c8d54461e783d31b29543e13d8f94aa1b0eac72b46af875e1aba932c04f24c94db600a8f1926d9542e257913aaa1307cc85a550783ee534a98dc1e326353ca600e82311e52085aa82c2c724f5540e2fc82b32575122635e8489224d54063b78348a9ff05fc1a453ff8b3e4ffaa2dc59b28b553f67c390c5005a0592a7dc76f075653e60bf834929ef157c804909b0c0246e2a7ac5dd0c461d5c3c954f384120f6aa78c165035d53be1cc9368a1db150c87654eda2f20f22a75c72f11f553a63cd940aa9cf439c2f4545f897a517a882c05b047910e64478439108e3eec28591048f4f1f3c3c787910c3e1e9a0cbc17106b6065aa05c3531f51443e26886a90b421f443e6910f0b12502aa72c7a9072e1f42856c3a30fba42b2a71c6a70bd102fe05f80c50029538617d88790fea4b8a788cf110525537e3b587eca9bb11bc28254db8c463bdaa6cc60307f5535e33b8292a9ab106c1f354d38ab2173aa68c17f0aba430a46bc8d70d89533e35684769e9b1c3c7a654cd886e52fa97cd2f90431532e007800b01190226007800b011153263738e6ca98f1b9473654b1803e52c403654c5813a3cec437c0d3103621baa61c5f3043153064338871045e001414a51fd86a647f2a5fc6030cd1136626c85550b8d4b1e10092c6a03f152480f407b8aba3c8400a807b088152f61da86aea977013492054b984064b1a245c4c7091543c60be81f301b607a201fc0830aba168c1f69247099e00fc220815b1e4202f48785175835a45d40d454b7996e107c720478b8c021e2c3a854b58022004c07254b3839e18a407386db0db23d4c2ef8fc0a1bb06dc86e85c0a9634c3c47f54af907a237c2e054ad8a86437aa55c39307c13a7e0fd8e9ea5174a2c0834f839f063cd2a54c7af2096113c2938479091e1fb2a53c3bb0382447473e85331d8a07c2193cef3107208c42eb8326a94b17c420f807129474ab41f35383851e3b6c11653538eba1d7c5c14f798a8618d42dd8f790efd4a7e0d881ad009a00b494f47c9805e181411244e989d213940b247c38f921f0a55fd383157e18ec5c94e539ca638943748e229ca71bb43758e52a04f154c0ae93528913409c24454a180860064077806ca93f17b430a84210dde18fa925c5f12922236a8a1c00b01c9335e9258cd68a2b143428a84289ff707ec7fd4185a4ca450c0c281f0831b152428a818d08513ffe84f85231ffd4bb612692ec8fbf1e6c1d181b70a5e0f2428b87dea93b41bc7dd8486a937165c9395445829a5112a4cc5530b463cf2a35c76d0ed217a43a4946a9d873b0c007823ca92f1d5c8a48750a92b025c05d4dc59b7637141288daea497525492582ad19e9525615982af19cd335e6e78cd724954e6631591809fa71e8c7e943418ece0d0225dd06f1d6a) (ReplayFast.packedGroup 6 0x16f23d6c76b29be1eb43f448a3836e14fca40419b8a8a05c40cd46cd8b461b3243fd2a30e96169464b905e90df07f47d8486b8402534a2ebc59924e5111642b88fe87d316943d18f5e87cb1d147e6436d8bfe1c0435b432786d60db479342978cfa1c148744227813a12044378296802f332c6aa80171a16366a037c18f003601ba045c615011504f677988da811718fc9668eb8802f332c6aa808b003e017400b8d950bee089c15582a5053e0f946bc8cd11b0e00d490283e91cb21784169824304da35742eb8d81066a11140b1815f09d604f41f58327113911166ae8d871b020cd402e83e3088a4cb45bc841b1b3a04ac063846700261d040b245d78292395c0af8367228a4e721f4c29f006a48146d18d8700ba0f8c69381a9031e13b4a0c85d687cb089c155868f053e0f94a87957a87cb0a7ca99408b802e365411382ab054a0a7c68e808b190e31bc8c58c8c81170a7c98695051af1005e6ca83e3044e0aac33b82a519960a7c00b8411083e10641f4808b1a92330c64083e50066031c8b980952996341c1218c83008e18541178861034b21ac14b408b8072481c43f8cc9190e35dc09280c708ce003c009808b02ca06947ee487fa40e00e4a828c6f19160f940638467002605940af87418aa63f721f4c017083e365411382a519960fa468c8c7d2a0a347a1f4cccb1aaa005c20f8d950bee0f8c11382ab054a1a3c64783e909da24946648c871aea0b4c3be824304de356430a887f1146229448e88f90e821a5431e492587d218c4a828c890efa19043c78ba68c83168c28245d794363b4450a43e99afa541464843e5824604ac64540179b2a089c15582a51996005c1f28d4905a633221f2c0171b2a089c68e82ab053e0b4c10f95050442002463785dd047a1cfc6624027924a299a00bc5f7044e0aac665829f04860fa400b801f004e175c64186150c82330c6408d190246031c8b980131a0e3ae4430889f07ca13ac0b246418bae320c30a82430bee0aac152829f04f248146448c7919223ae43be95808baf090c2fb82ab054a0a7c6a48c87240a09bc6428d7d1ab235d43be86152b023ae21f4c22705560a94665829f0c82175c30a83e91a9233246ac803504de48146ba8d0d190d0fa632086150bae089c1558ccb053e320c4f8826d1ab6331401a920507d235824f8cccb044e0a94155864113e218546418043013a090c2fb8cc3197e0f9c44e88a70fe2203409e806f0316063c7928d1893e3351c6aa8615053e09b466289f11a11351e2eb829f1a923324642803518f248146ba8d0d87d235f2320c2430bee089c15582a519960a7c3208d0d1a923324642803518f248146ba948d1af934363208d0d048617dc11382ab053e34746a3957e9a3b332c6aa4641848634742fb822705560a946658eb928aa090c2fb829f0c82355c6a48cc9006a48146ba877d1af9355e6aa8d4784da356c662877d006a48146b04c839a8e320c1368c809a8f09cc13c8d449a3b17dca484d0d8e7e089c15582a519960a7c63c8c8504f2330c683802b024645ca642c29f1a923324686802f2b0d31e614f8c81190e31bc63c89f1806a34a239fc41f003e492a1f4c77d0bee007c13583e71146229448e88f90e7e1a5432142279ace3b4c1138ccb1a8e0a7c1f4821f044200e401786051a3a32142228d6d04d6063c4f843e99ad2090c7698d6b0bee089c2088ccb1a8e1a3c14f83e9191e543ca82826d1ae235b46428d570efa185493d43e99996351c7698d6b0bee089c20882430d1e0a7c6bd8d652af600d49028d71233618146b686f10efa190c47a889f07d234746678c85010e3f8c0b143e9804e0fa2769cccb1a16351a113cccb1a8e089c6b58d0b807a0a7c7fc4227844e332c6a38ed304f635b41368d570c2a342c2f682430d1e321420f8d67191e35c4a46c77d24f7190447a889f199d3b4e1138ccb1a8e0a7c769950f1ad93b4e6658d47053e4eec6858c851996351c14f8ec91ad6107c68e8c851ace06a40c78a10844f332c6a3868f053e35ecabd8035043e0a7c6658d470d1e35ecabd80351aca48146b88d0b190a090c1138e590c0a18446b68d6b083e1bc466788a511f255f43214ccf803e5232113c29f1996351c3478d7b2af600d46858c851a3a333c6b58ed308da089a667c01b04860a7c6658d470d1e35ecabd803524f6229c4068d67031e333c20f8d6d2a6718148cd527b853e332c6a3868f1af655ec01a920510fe35c2685cccb1a8e1a3c14f802f261a35b42f6927b1af63594abd86f1240a35c4a99824304de355c6b386150efa18f44798ef31d72342cac3c10d22e554ce14f9317805e087a93dcccb1a8e403614f927a9e93022c6d0c00f018d366630a80472a65362613a900c9b07050498b4d5f8f521f2a694c09f1e91333e0378071008603b48b98d0a99970aa46b94cbf9a960aa46b34c8f853e4a0c903860f240a466c1218017007a00bc65f8d7b191e543c1368ccb1ade34a46cc8da11b12357c04c8615008a01bc4028ef30fe208c40a083331dba360a665c2ab1a3a35ac6b68d671aae107ca47818f008a229c406806e997f090c14f8cbf2af6334c6678c6f2a1e09b42fb8cd1198a332c20f8045031e528c0374a2394463642ac2c6152a65323e64782ab190932560178c94ab0735a41538d4cab034b34320557fa8aa19026cccda1083e)))) (q (q (q (ReplayFast.packedGroup 6 0x3f3e25890f51f9d570e0778972a6b72ecc9ad8a18ab83153492655bf8c3a17fc1b683050ccd56f68b98009248156ee0148904a4c7498c8c7511f8012447aadbc4b72b6d56e63358e46ab6f166c2e08f1311bd56d611a834ca1f3002c87c434f9a1a0d3aad9c62b069d5696ad29008ab63180c3008fdca3bb07fc8ee55af84163652ad6c3c31c6556ae4c882f7164956a6a8a8aa4ab4f1dac2ab933b2b4b18043ca55a38a9a3cf2ad0c5531e79567e1ce8348ab3b0044120559b8e9a195a789c59b0f3215ec41e8fa303963c4c3dd55998f2a4b142ab820aa487182c921510d897a113c88690beab2f34341a6559587464c9e99390d8ab27078c08e820cab232ae41d28a48ab1f1f1c874558d81e230a2ac5c2511621562619a8aaa8d17139c3455587850627c4552557faafe214aac0c26f260508b630b822caaff21a4985557da8a618faabac80b10f60be2ab7c5f30496185431f556d8e0a19f436c556b808603d403655618efa2b1a9bbc27325fd13a601984e8a20f1f1c88345778b0a13942bb9158a437146c9bb4e1b8c2e4b8c90d86c49bdf386c67382ab1bdd441e3039106aab317742ef86d6aa3706dc24f44938b661494249858ea63740141064f2983c6046c1e98207041a1564943931a9dd7185c7944edb84563b6c77543818cf64bcc76d829486ff0e041bf54d7803203f40364f238ee63c8a9ebd3d71339331e663951aa32707048c94fbd9f7a43fa1eec3ab07b9535606f81f9075a48da72ac2ef1ca9529604f8113091e55ba21cc3a30871513600f94a4a1bb165486e46c98b4e1b22495c5431255330e0148cc2a5f7006497d49178a72245a0cbc54b032d510e2cd9472a25f1524897543982fe55aaa14c53f2ac14e7e2fb94d487d717f41f55313854a535a783c2c31e0d3ffe0fe8ffe86db19f41b65291821a4e7a49cc53f12711e2e392878a9c571ec4715518b8592462a8c6c2d725213a162d18e84a30b3bdc2f18f2ea27b12bc89e4a3ba31a4f6a4acc9591475455e0619438a29f1504a264e2b8ee6510a708c5a328511a962d286a49bcb00e40af43eb80520faa6f0c76d0c464b126efc59522ad37160db93f49b7f00ac8b94db182aa287a6d7c7b1229d36b601580a3024a031a6b6d2832ae9330e2fe922f11fd32a600280032626085a652c5f9042d204e65288132a05329601180f30175328615782b11985122650c8a1f143a286c5088a1307fe12221fbc5a307ed327e8c28e2a8dbb329464f86dd04ce09946504c9f994a327c6ef82691bc932966548ca5049e09446574ca59952329412b8e109953093412a8253195127c64f88d6d1b8a093412a8dbe93e336b44f8825904c237826d6cdaf1b5a099c6d84d6d848a092c6b6553d996209246e455338bf24b027f4ce670a663fa2a82c081228d07260b2801502fa24ba0abc599016e055c0e454df85ce54f2897c4a9225d534e2d09530a00b16842e69005291b15641034e558172041a728ce55291a3942a67c533224522e645c89471ae1524e3af8171119933062768cc0922f055448b548d89da3502a40d56d246d041602e8104a8f306dc0ec484d895e2132a2fd1d1166d51562cf81fb1d315066a4e9478a7ef1daca4953a191d220a4082539d817233029ccc39326d14a860a692a0a7070e748c1532d8b464522966c1ff07bd4a2e0aa91fc923b3eec99e45098b2a06dc25680cf0a1244ec48e527b840a497282ac59520a9249e1b18926a4e707cc0bd9036a4b737fc70e82a51c91492e26a80c3299d3af60fd8ebca3af2c34903932892471eec7d189229c0302e470051c1876a31f28abd1572305465613282531bc528c60fb8a309ce707cc73950938b42155c849515d8e5e4cea8a1c1b722433f6483f41bd874206f287ec5432ab142760fe85ca8f9309f43e44a2394463532848c14d1f0d161e2c385810a69417e77b834ca0674a2c2de502d84ee06c280cc5a51fb940162d085c6a0070ae418d4ff99dd23f82493c595213a145c4934fb587b20f8408a81e327353d9e15b8c94889b19dc961440187fe10042264f5f8a7618d49fb4f2582ca3c5600491429dff0134a6580e4955f3bfc4f78065155d3bfe031806713fd142e9f9850b21b121fe2a8887e9da709646f14ed1850247041454e7382f639ca741cfbb107a41ac7db4e698776511a6cec61527053606064945e9afb1e8c7344d778d7a38ea6bacaa71b4935c61ff84a70d7a496c87e4d6d848e38426b5c9392ac2246e2fd891a9aaf1dbc6ab4d698ede45726b3c1710ebe425c80c84e29acb1dcc19683489ac33a0c0e34d5d8fba3ed255bc355156d355e2ab915c83b712bc1d186bd109a033c0ed4d4786c240b26a2c155206513760fd84dc83bb033c0ee456ba4c622d42b5918e905b03244164d278a924012435c59f2971131e263886a9a3b499c9024d198b324152686ceff273134261a990909a0f06dc48a4cd1836e459c7b381d699970304a6c4cc58a56149c87341b383660e4265fc27725fd325e2d391d699231ca472b4c8f9aba09846a24c8d82fe4e82645c76d0c8e1e52642c71f232a1c72641cfd7032932063d28f1498fb0c5c0fc83de98f300b48904c6f872a2e9e1d583da96f316942a8874b2005285629987a3294e07041dd950921f61fac1c886cf296a4d0a4f8cde504ba377a492c1ff26dd24760ea88dd0a1a) (ReplayFast.packedGroup 6 0x32868fc8222924332844904c77872a497a461c16d1272230c1ec8eb527051f3e38d861d0e3d1d1e2d287a50e8e1f3a113c67b044d31c66388251049e31da638cc7104d2337a639cc7319b6095c6744ce1854633da152cdef054a33841518cf499c337f4152c2b1054a33829bcd21b1fb947562ca81b723aa07629a3c3ab26dd36d6272954892432a946bf8d63124209447ca8da4924324846bf4d519b6a35426f6c55f19161d24a3590849b77004400481649aa337b46dd4d498aa64062669c21f27763b6a664c71709b64d1a650ccc9194235441568cd299933524a278cc8a5b74f8c590514782c6488280cc5a52002347480c4f379a3a3f72671c2a1055a338a6fad1471b81371e33e87011e6d36d66fa8db5054a371a94bc0992afe540a948c0870cc20a2a920c55f0e5e40228cfd2010cd1467605c8aa4a327004c00680c6a28f37c41538cea9c4f389c895c2b319d5440e66c8dc1054636e2016c1a3005a057a709c6470e9137b67098deca1cb00dca6c4d0185ca376c15782ad1a01436657e82ef136943566d383d51c4d42f67c983af0cca3bec3ba87ec9f170ebc6cb4e8b85ea2db26c3c62326063a2a6adc3b32871352ea8883da991f352c6478d5a9a9f0d5c59c4d4b9a96361c1238d4e9a97092c12a8d4a9cbb12dc8cf8e5c9d1705fc8628e8b0cd53c161a286291e093d36315930295b72ba431a8ada9e570c145544d9da72a1f243c74ca999523672792c7a91e3b169ca2e4f15927a210c0e34f05847608f43bb9378844b17841124aabab222aaa76dc1ff00fa06a2748c17d28c139b63d78f8a90c7168c2a88fdc8ff3169c23d47f78bea218a287c3a321b21d843b2850f0f3616b42cd81b71f2e1f7c3fb953f10923e8c44694430cea17d415888628fef06dcaca414f8ebe48d41ad9097029e138c02187f70ff61fe44328d8311b60cfa6cfc7af1e3931f6a5a8f2490331d4ca8e8daa82770c5c09d47f3875a31f206bc0d70fe620626cdc1fb1f1d313e2ca93f5280255940da8c4e9af71dbc8424c4f819242f25a6cb4d228d30769d0919c969b06a40bd820c95f7155c9434af78b363f64627450b9f763f6c285489b9a1a0d2a42fc89b27e9204e14e80ad038a163a3f2cd7b2af51f8e15988128e5b2c2c3c746878b364352212c54911563fd489584248a270eec8c944e7809a123c08c845c892b1b8c736446d8bee00941f3446b8dc6440a22ec0a901c910d62f98263042d10c640494d6877f095c0f342c781320924153838083cf006442f41e582224902029cf290c3a1c24029848f023e54dc74886d901ce16d40f281e7183a10c4747859f09bd014e384861d092a180c1638111013e00dc02983bf0db21b5c2d984970fca10d427385e8886b180c21a85350cc615441fd43bf858e0444a888709063e0aec168829f0642090c04f8f391e5211740f280e3077e01041998d631ae63b6c6d3445d9e52125430182c7022211b434386852436172438495110642179c18f82cd05a200dc1f1845d09ca0fec33087550f9a2c8c5938b211d122ca222ed04b16990b1ea8887091e5211ac18d845d058e365222ec46b08ba045c79c8f2928922aa2235c45d2a22125430187090c3a3ca413d83071d8a366c33e956d06da1b5c06f846b225a1f8c3f28c1d20962bdc5a18a630bd2144c5b2874906f61cb257bcd9f1aaa33546b982a715f22bec258866115ed2bee57a8a570a262bea6cdcec515e235be00b8cd31ade0a9c6a8445daa2212543848f29064209fc22e4b4d8c06187436d8e9101ce16d40f384350cc63bb429a85511e2a0fea22ec45d1b3e572459245558b46412a22ec6030c3a15544ce8d9f192603f466a40a78c3a19f436b87e50fc64b6c5a68053014e11725a6c603086a14d4331855107f64d440f2845c8b9f168c85f4495a1ca125c2e78495252e18745a684770df23d34183836c969b439424b85cf022e125494b95c7169a18743848d9b060e199c2ff84769b370db423b4b4da1ca125c2e78495252e1be22e7cf2b08ee187438485cf0dae52bc7948b4d075e0c8412193d880a7014c78245cfa95e173c87284970e12187479485df2a362d3414f92910642090c13f8d9aa5230eb418292912b8e199a5a6c31f169a0c72a8dcf2b08ed52be795918b08ed3cae795918b059652ba795c61d0e1219f436b85cf1e563e4c1904f2b8e123ca4121827f2a363cac18f551b8b9e09fc75d861d0e1219f436b87e3079e56fc2d387490f9d173e7948d9f2a360eb42e78f390e123ca4ae5847723164a445a694492b89572ea8d90e5092a18747a6830506da2d3437c55c9896e2642a8dc7091e520c8418f824304f64f6613f8f2b853e366e6cf8c931b36355420d8cc2969b027c1d683051e55173ea8890e51e520324172839d0b9e037c8968b432a36298a37cc5a708e9173e384832104fe0c7c872849708fe187431886b91e520b942e784770d1e19f42ff86d70aaa4f644ce86f9122219146cf84b5169a3aec22086b516ca153c2ae8b6716be40fc50145cf8e12173c18f50e58c3a1c24ab690e52b96572418f55cb875a039cae4c11108ed571e2ad8440a1cb1874ab684770b9f3ca41668d948aab43942e785550cc5571655a84b712e552be30e867d0e020db436c84950b4e400423a42d58c160b5472c51e5854a03d498991e505f943d62ca94af038d)) (q (ReplayFast.packedGroup 6 0xe8ca4d89f89f9755cc52d452f874606dcab3852f029a05a47e54ee59dca2ca27d2c53f251527ae1d0883313d53b9669f8e7d1dca06dc7f88b189dcb155c7d292a91dc93e967fd8a5c9dcb53a47fd89dc9cfb03145954d3f818a34fa6b5c7a11ad534fe69f8da916560e8c2eb8e7d1da749f45944e7d96ce280c9208f969cdb1dbca7c4da9836e36a41d18e6d16f649f45c04e6d9f9254626d4cbb12b222e0a69fcd3f14b53506275914713bd27864f489ed13d606f44f04d3f9b5251248278fb101be047408d86db164a13ac0b192db1a7e35043768d369b5324740f590d703e60e7406f86db1b522eac59b8bb725a62ed26d4c39d1b5214945918b1925a62caa48ecb191646364c730817111ba287c48e8a1c9b27364c50f8a1d142e398e1d092d29b270d4c41991c907422ec2419c1550a7e20ca6c7c397243135e61cb831e818b03145934d598e220c7a215c639085534961a88f768d671acc96a4d23ab5a38f2643c72f122d0ef63bb83bd1dc9226e6918d8f09da364a365c3bb1cf91b1e89183bb0a6643ea107c3bb03820e42062c20f23a20312356cd591af2095c643468b836e22fa062c20f1a4a1ebc8a986c70d9e1dac2da84eb018a3efc96290850abe05fc6f6868b113503163d791530ed61b3c36586c72aae521c2da9123258a1c1c38487010ca23efc842855f078237b43458e630d5a08346ca83691cda50340628f1722e939b600881792301398e1cd82211cc63b4c7ac8cd69cc70b6c6db8ed29a4b083c8e88d2509d6058c1e081d1041648844fc4d25a07a552c48cc4eb02c60f0410589df02aa34841a98a6c8eaf3e949f944c78a7214fc4f4420f964a083c73184c705ee1dac3d787e70d72555c1ce855f2b4e1e54318875721c6128c48c47578ed61ebc3f3876b09d64cec3ca87571cda40b2263d5a70ed61ebc3f386b92aae0e742af84eb26761e543188e6d20ce131c4da90e3094656ac48cc6fd282a2462263d543098e34943ab50678ed6157c3ca8e6d26761ebc3f387b50eae40b62f392870db13dbe8168d869cc72c945919067041e0f04aa5820d132216642758e631f0e53f40a48f6f073a2baaabdc6b112c547f61a88ac2958b0d445625067841e2c8ca84903d1cc714e42cc85bf11ba3ad452d81b71cc62c62824c13108ed0ea682487b8841f0ea410783c12a96081c8f9480f86a647f483393c8841f27e41d4903d041e552c0aa853f0f0a3dfc407420fa07a4f5caa583c1041e55ecabfd563063d55eeabf8a62a0b7526c5e44d258bce1b621d4d54b0752349482d89df0782082c2759146a0b740f482d839d036e175cabd5591873e3f228aec1b714420e7cabd43a993f20ea4692c5571113134c90643a9a2ba0ea40aa853f14c61e14407c8e11fea47f452e43a98782082c8ae815501da1f5c2cc84eb0666058c53b878511be20f432294292b22203c1dc888907523492ac8cd230396071c1cd81bb004a0a7c05d515d9efe2c8c8ae8d06aaff024c5e493a9293555ee4fd8fc9140520ce1a9883323f955c61ce9556aaa71ebc1dd87e90a4222b2930c5ab0a96484c25483ff105e41bc9309492a3a743fc8e99442aa9307dc85a548187765202860c1c10b4216c41dd90211cfa14842938775250e430228ac1fb0a29546e25a88b911564132a88c0ab0a69109625a8424a09b152c032904ca7cb07fc9f254f784d24262982c29b26090f761c9830b07b953c61c98d94a9c716242c5838aa9b31e3c3b48756917f033c1ff84a9117d533e2348cf6a97f232459b50e587620f6223cc71f08e6439423c53eb897a03923dfd45b27d61efa838c1c720e2042aa57ce1d07a638f2a4ec59b28b641249fa5461840a44b2a2ec55f0f2606bc65f834ca89f03fc2e0502586964094008823ca3c716548f1508d81720bac8464b4d810e2d32575caeb23c5226ea7b889aa89752fc38f532b81064caa9ecc67127b151260f98fb099971dbc7df8ded1996426a848c5b903a2459c1069090a8730eccaab53fd85de54e2925c69d29c5455e3978f24a0bf457c82783b720bd40962af8c8b22be50e2792c3971e49285650a91228d5b1ab48ab830f2496030c1b493fc9997114435485a709aa40946658472a87308f4981800929e1455e9258eef22ad502e25b9570a7b3184c3fb5077a0ee145ca2553b5895652729d0c4d518994e0e41e927191be51f28e1c5dd23721e3a8c3d1c307b545e61b18e329c271aa4812871f20c611447095095817a4252898d3f50ae2516a319c353074215141e386332815407e1c994a69ceb02e40e346338ac645e228ad4cf1ccd10969e48895104a224c7fa82f700ca145480f819302161094319816b02de054caa945699cea138a2b3c5690acd2bae17b92708a2b019428a83cc95b72b6c57545678ace44c26bfc15d1db522ce8988567116514966258b74835715640fb817b0355083e1078d7e8927167c82540ab80ae14942c7849301550fae8c383eaa45b2c342318c98a31332dc6e882631c8d301e60389f0a15715148554ed3980e2a92588cf01162137f6022861524590e3e3d4838e99eb3874670cce11bfd301e6fe8cf5180e3b4c70a82451bcd3b4e1238ed29bfb37246e08265049a326c6038db29bdf33d46e48dc104ca326a67accf5196209646554cf584be4622674c0d3103621ea66fc5d30d89336e6ff93b51c39) (ReplayFast.packedGroup 6 0x416c51044c7818a131c4f0442787420e8c54143519aae2a849d580e0835747445b440e195422fdca4d8a40816f03140de80b701c206ac213835109ba1afc73088e9113235ac61e83c88d7f41b42db93d50d7e1e84ab186c08f4347f45bd46bf87422cd226ed15f03821ea42d38cc528d5109e2af8c8b02f6109a1a8c1c120da137435f8b830f420d4456547a19f8a2da2360c0ed07822bc418c80b9187e383c7068ce506d20c9c1698d508d7f2e0c0d580ed0d7e07042af8c8b09ba08ec1e08ded08a2558c95a831928e230ba35fc39d09e20e5c69144dd8f52457c6f685a7198906ae0d58990884f1dbc82f42dd872e0c620d5c1c11ce6512486b90f1047206aa0f4c2b3199906ae73981f302f6157c93981ad2282367408b8073023237b434d871b12421a2416e40e1816e06f427580e102f607dc0ce857d03d2541c262921509ba31f40d591631dfd10062008265084d038605b86c10d7d01fe03f80e08d8313ac1db8e6c8d7f03145958b231652398446e8fbb267a2c62278d3bd134902de0de91d1016d120e3cd8f1a86831cbc6d88f8c816f06f405b834114064f8c24144ef8d521ea42cc90632ac61cbc4fb81cd09de500405883e32842254a241c7a909050d060de80b70f5205541a08483a38a3e7a1a0c0b7037a1ea41e08341016e06f43d490630e5e342459a4341a09e3ec4108811b021e047470940b7837a03141a080b71651115635f86c111e102de4fc84550b320f040aa853f101e1cf459193f311ba237c474906f107a19147d181cb038e50a4a21856f01620f8c347942104223ec405b445596ea0f0450f8db10b3214fc5d88b8327e6413c7d888df042220f43228fa3021e04748359429200e1ef21a0c0c508aa120c1a08a1c890711541d0876729d2364c50b850d202911566c98171143d02de34780b10dc2264c05b80b908ee240c25f84cd0d2e2cc459786bf090506f659281bd08aa03142788b2b0f42550c2cc8a5b13221d66ab187588f433e3c2ab83c10d77222410344f1837a1154062906d1b3613c435d906d09d6058c9f18c191b3616842ab85b10f5207043d0876f030e1f66a88904e8f4313ac0b183c113f64fa40aa8d371af234f235dc9f92b562472278d06d09d6058c6d88d9b134a0bdc8368a0b0b42155c2d883c10f5207042788b3d0ede061c82780ab0a6a55fc60b44f18f52168468489150e5e553a22acb250fb21fe40de8b230abe1ed40628b2b15d605fc73088dd0b320f0452d81b727be3f1c6ae851116b21e843cf86b90d76032458f84f1029a4cdc0d681af041a01f4097845495d714e42cc8a5b234e2c623fcc7d902f6157c0de8b231cc223a44148aeb209e512406487f90e5e3e7c0a681af132256ac7bd47f98ede40c4195904f02f60edc1a694490abe13ac3c9945d0c62188c78b81651dee00ec799859913224ccc34787f895d71f640628b2b164635ac58c8e6111d222642cc9087155239cc57589909ad70e8458c4d358ede53fa63fc76f02fe5172521c7671cdd1f664fc87d916463dfc52d4a3f8e460d2a48dcf7f14d51f664fc80c5165606f43da834116460f0458c904f1f62084406f8e6111be20f40aa859920d641542b787d9163d24560aa8fa51fae24523acc1b707461d620ddc14d1ce9035e2b78571037606e43ec80d6918f4cfc50648c582fa01d40d848318746559a0dec1bd16511fee2cf910c8eb34234578433d897a1d620dec33d037a231406287fb16de20c453295ab0fbd20c68588b372b563dc23fdc33d037a231473e899105ee1f7c7b88a5b21622c62391c5350c564412351ca6b0caf522c59e433d818a23140de833d1652195c4fc876f0aae16640aa853f223613ca32bcb6f14161dbc2ab84eb02aa269417b87fb0e46203c3978daf02c62b2c79986570f262e64a3a8b0b00ca12d414d8d3704fe1a8c3468c7f097a1b6a407c599118d1c8e4d282f702aa13ac1e0816307360c7c69a433d818a1384407891b17f6290c59b85ad06790d062d684e1067b05c429f87671f4a20bc46683a106a622141a0861b1a120cf439188310c8a3eec2cc8d6b1f6d246e4078a09118a203c0628b7512360bdc59d891d87423e941a993929237257c4dd8833874220ca48ace7515e1203e46280c5101e2cdc48a8b6e901f23144078a3f13262456a7493e71ee1203e46280c5167a203c4d248c7922a231c49c480f9416055429f880e8ff70d740319554816f1f5442281cb038e06ec0dc80b70ff605bc02f8194837b231427583c1123a157c0de876f213635ec300817f237240c41a5820d1edd06f606288c5037a246c5b644f19cc2237c322853909e1246e7d480c5118a06f45b389a31ff6166457544f19f3e246c2784ffb87422cea7d4c0c5118a06f40628b74837b2cac0de8b37267a3dc44a58fdb1cc24f5a0dec1bd147f0bdc7b88b18837b26bc29c81bd134d247606288c5123a0f041088a3f09d6058c6958155143928fe1e082111f6228fc27581631a5605546a0927d142d28fe1e0821113d713ac0b18db11a552476062891c93c30e844f581b701263f2451f44c7a9d2232426389e09e370d447d44ee58c06199a69fc7911e361e52462cd3f255223140628b751ff63b920c4c189126e3c64a074ffb87463f2e2eb8a1c9dcb34fc772957314d2231669f92a91dca34fc7e58e7c89e723142794fcb9f96))) (q (q (ReplayFast.packedGroup 6 0x155c2db842703e71dbc0c383b703e5109e1fc94e9163110967b889fa881f103c3b78187076e167427285570b6e07ce0f99501249e1d34224862b0699103e4c994e912a50fe6aa583f916c207dc7d643fd83ee49721fcd54b1416103c27591d12a960fe42ce85571cf6139474281c10b6e2e0c3b78187076e06fcacb43f99cf60d4c5db842517310a662cd8fa680af024c03f805683e707042db856e83e30e840f983c880ff0fe4590405783820a6406d85b701260f0459084e50aa22c8c213817b090607c459d876f076e413c1a4853500ae01fa0f8c4f90906168c742817b0aa213940e085b709ba07c429a83b70b82413a0f8c5a31d0a154427281c10b6e06fc26e853507fa07c45978fe3080a14420f8c5a30aa216dc259893111be23a441e8fa3113223ec3978b3128da12140a681f1038d13e6241817b0b2a154427281c10b6e264c3b783b7209e14d41a6862b1dee0384397874d11f6112449e80ab1fb613e42df93cf0a82265a2e0c34d015618ac224448396520e843b385950f364cf47b884831f4e4054aa2894b0e5e15047ed85c10946194407f81c7029a51b2328c5512b5625d44d5865d010e45c47df44278ca2036c1e082111f620a64591842713f5194614c8b230ca218cc5044651853253a44fc46478e1639122b7c76f0fb114463a2850e80ff0d34195862b0e4603843a68449015613e45a681af00fe3432287c4e51d0a168c277c44929cd13aeaa589b6890b16542e088dd090a237a26ec76d1fe611248734485a0de1214263c4e50ade112c789858e837f412c3d984491fe6102206dd45501262c8406d81be83e7223c7418890837f27e40bd81f3037d11e62be81b520e90d761a98b3481c31dbc7b040db81260a6406d81c103162c842db863301c20d741db8b1881c32c842db8427030e0edc82780df16521dbc2a884e50f0a237c7d194630e5e03843b7855109ca3cccacb44278c662c6206dc09305322c8406d842686bb154427287a90b4a1d2c2c7924f29c60e440d983971d51036e82780df076e061c3b7855109ca16dc06d847906ba1e541a68ac30cc2343206dd04f01be036a23cc7d70db62d8c6bb8b54884f2c845bd876707420d4ca7490a1029a3f445d7440faa962d82200d00112850fc61f8850281b7154427284d50b6e1dbc0c38fb1209e036c29a43f98b6e07043d4955e81b7045406d811b07f23bb420786470e390fe632d940885cf15443a59082859b15044ff4299aa962caa0decee90d6d06ae354910f115a147c73d84d10b3e325c2278e97217e1fec1fc8479059a45ca097c4b5021503169508102816f07ec690409381262c9a04dc29b053217a400a877925e9024e0de91d11cfa03140de80b7012606ac1d1809b1646357473086b911ba3ad48c1816905ce157c27583c10ede35ec8af8c8b0e5e1d0c2638f9f06560534a7e81af041a04b409790a50e350b9e73e83a31cc223742888d5d0d7206f40498e6111ba3ad48c1816911be20f40db8fc90a72157c2cc94ed22ce0734172814d01e237b40d781ad134e1a6c097871a813706ac769855f1b521dbc0db85ad0dc216642708baf1f2e1f7c3cd8fab2a7e143c39787350e7a25144a3878d0f2620f47d1888d11562e44318865d039651cc33a809b0a762b0c2768400835713ac1e081ab0486109c17384c7065653f4665820c898f157c645817f0ede4092173c2e714f9109e5758b2285cf0b9c47d893d1fb6398453b42e7884e1dbc3cd855f0dc2166439787351b5e1e4c53b86510c8e39842f488dd11be23a43378fbb1f462264a3987f907921f6c17387650fed06ae0d5876f22be292a0d5ca4b0782457c8ad872f098e08348b0814d0355131e8af85330abe322c32e84eb062a02041458289035e00e4ace8164884f29b47318a7686a3232459a434186d20dbc1a44161953e53a454140e18e460d32049c1bd016e031427583c101c2024c849820b02c605843b78fbf068248841d181b71466166450b8e610872237c41e864509dd0d061e090930f5247144ef815503573e7c53b416189d6058c1e0820b123248848ae8539118d024e3d4816101261dbc7df81ab036e0d4451c90630a760d021a8cacb06ba471482341ab82c213ac1e089ed14aa05541ae91d102c6082c6904093812606ac2dc891882c30f0432e915b0e5e05843b7959913d505860b08093943e024c5c1416193da342454340e1837a02dc06280e106a2058435189dd078216e4105842706ba292a213c15509d6058c6904161818a06f405b80e106a2109c8e8876f02c20e8c501949b11460d7457241618782082c2758a9f13d2293c0aa880f06ba348439781610f1a2a5494e80691911109e06281bd016e03842138351a3a20d442cc8ae7154229041ae81b702aa14fc89041aba3a22a82070c0b7037a03140d580e1098e137447886a3a4fa557450444dd9aae2c8a263c0c5037a02dc0d580e109ba16e426386c114b9137606281bd016e06ac26e80e181c20d4648d8a1e81c30d4435191d101c11a8e1e080ed040e36341e186a2835702dc0de80c503561afc3fc88f124fa3f2a478c0b714b51fe61d18a5a8d8349f4aae8a248d7f0f042dc820b09d6058c6d889b7143e348418a8d1f14fe0f0c84041ab818a06f405b81ab09ba355c35f8a630bae280a35fc3a314c513760de80b7084f474421384c71506) (ReplayFast.packedGroup 6 0x133403d952e846716cc3bc840883e302c48dd40ab815611443a7838880f7114c92383ed099a056c03d41bf97ea2f1c54e88c917e506ce3d78f528283118472440e1a2461dc43d781c1077640f40c2817b21f642d40d18e57041e144ca5382b9057e387c6f18e15274637bc19b8aba81271d3c73c407f80a22c9a02bc3ed08ed014604991d10126015c03f814114b603840d9872f0e9601447cb8b6d0e5e3e5c3a5876f02fe3a6c2ab81bf05e620c4856852f029a312c100840b03e106fe3978f97074606dc6e793b7215a127c35c8d81189501462988b6f0e9614c45ba85b10a621d343a2872f0ede05fc27285570782014451f8723069a0d9c954832104663872028c59d09ca155c6e78233037e0f244488687029a20d49e7803100a106fe0bf876f073a0d347708235037d08ce17b89a483e3167458681af006210bc04641bf8aae16c40f841b382821dbc03f809301c205fc74d859d09ca155c2d88f3526521e4c0ae95b1085a48040d9866680a3155c3b785b102fe06bc02893371e3200540df84531a1a163c1a5837d069907c6287856d1e3106ce0bf876f1b5e143c78c8ee104660dec1a54161889206cc2f44141812601fc02b80e1028205840f89169176907c60b08b370d6221444a6933d176e058459b86bf029a2c343588eb5111e0e7c2ce84e50aae16c43d78c99258e267c14c83c503e22b1214ccb0d0b3a13942ab85b105e22ad40f8c3f708ae45949fd416182c207c414c82e705ee0bb40ed8557106205347e8928717890bb68b48bce85cf1674963916913750a661738b3a83e305840f892a9134e0bdc3ef865683e73c6428741f1836e16743b595570f5e1f9c64c92c7073a264c17b9405291205a474d848d166105860bb839f0b3a522496395aa8283299452e814122d229a20a0c14102c21cbc14c8a7e82c33cd40a692a912ca0bdc0f88a7e828329741738a6926761cbc2ce87af2aae0e74963859b02c220f47d186870f721eec34a86910ae21e740e6814d161a32642ce84e50aae16c494384570b1e167427285b106fe0dac1bd80e71a2a38b46ff809702820a544368881065105864248891282655ea070c057012601fc1e0859d0aae1aec74c409381c2024c5bc807e8127038402b809302c22c847e8814d05ce0d4c176835d1fbe07ca1aec59506ba0f941d1843928a22bc21f2cfd1029a459c41e88df229e44645cc42ed94ca3f441f283c10aa216943a5876f0f2656c40bf8595254600ec272835d20320bb421286670c3e292418d8c04884b0f0421b803f041a4312176c35d1c561ea42a885a50e961dbc3c9863102fe19843268b0b0d3e295c5308e7905da1504258914f29da238c1ce891306921bf41b786b90d190f9652d8fd1254600ec87c89370e9616942a8924f0b2a0b9c0a6876f07ca459c41e88df0b7e14349e58cd087cb567c840435396422eac53182e706a60d763a58f2486a73f440a68bb116060bb4418416180ae03840498b2102c20d4c7e8814d06ba0e8c0f9435d85ce2e0c2ca8fd1029a3daa1a9c35314f229747e8814d0e9607c41768f2514b10d4e1738a6a82c329dc5d582e717624ebc7e8814d0e9606dcab382ed02c2158c2e18f25161105867b58b3481c3015c04983c1084a08340b080e1207a1a8c1a984831f0e05342ca83c1212220f446f85bf0a1a33441d18b7486a740f493e8b2a81c32d7c531903d16ce13e40704161884a015c049835306ba296c0b083c1041a0f9426e86f7165249f459e44dd936e49f44da43e58b2a06dca4393f72aae30d41ce8d951ac6211c1b383c707923614126958886bb296c0b08baf09ba521c3d085c086a7024c02b842502c2296c1a9835d0dee2c621aec9930b2a0f043588d251ed63ad44d88975029a23745a6914f13550d4e02b842514b62cd49eb948a82c30d4c59081610ade19ba0b0cb2106a60584536856f14fe18cc4ef41618aa205843b593f721061a6c1f2435386a60d7458c86c10def16540db86b1109220f40e68eb511ba513ca4546c1873e42044a9435d86ba0d4e531896514da277c2ca8353290a29e2212c07f084a1a8c3608ed316451b062b78b2a8d7f166c7b546a380ae296a34dc5510e9a2502328c93d1fb61942337c4eb0d46287c8f08b828ca31e144ee416193d2058455045c19eee2cd22b7d3f70aa2420c3a2874d1f99109603f8057084a2c8c52d86510d3617042b7859516ea0e8c21c83c905e646443378b508adf35ec3a6872f213605fc2a8927d0ade4cac01f81af16a605348a7868711bd17062e0869b976e49f45da466f8a8212c48a78ddf11be05a441e94332a09194602b807f084a2c8c81e8a5b164a170658c803f0d624d2c58e456fa13605fc3b7855109ca3784900834d06960d9c630456d82ba0fda1c3c387244a0e32288c5a30d1a1acc68e44f98e5e3e5c5b444eb975e13765bd848591922ec2213c6f7100224442b68934884b015c2128b2314b6109c241ca092aba2ef2213d27d14164f7c840442580ae2c8c52d89f92ae24202207c5510b460516a36924d249e0514a80435d94064ea40db816d06ba3dd20f9d16719a220f4286927080ff024c5904057812601fc02b40db99d6311ca2c40578126036c02b8b210b3a067459491d103e50fe6a5a8e6a83e70fe4590859d09ca155c2db842703e6103c50c82f70849109e590859d09ca)) (q (ReplayFast.packedGroup 6 0x2ca40b7819303ae42c452d41d78f3602ac03f952316662974a96839d1ec5064e2cd807f01562c8429e873927c613ca0b7c07f032605bc1e083c6832705bc0c99423036e064c0ed9065284a075c4258ff514120bc603f853d02aa4fba0b7c19302de2dd44d1851514d1064e03f819307820bc41e3d57702de2642178c19303b605bc178903d093e0ff2178c07f0782195c17841938326076c0b784f9078e4aa427c83c72a92258a1e3c9510a2a27720f5c355078e2694535839d03d505be0b78b2b207a18821d4c69507521102310c49f16310d76229915882df076c1ae816f14d203b4aa993b7207a18821dcc15506c20ee2310d54900fe18841aa83cd11263fd489b8a088c43001c512416f83b60d743108a5b00fe1ce4055805102dd188627c89dd207a13e4aa98e9d00fe14f439c816b07fb13e44fd416b8ebe0d540b543b99f32145c828435d96ea064e1ae81db015601fc028873914d605be0fb87531b5505ae4968782800f01fc1b081550b3214f483483cd0a2e05ac0b788911126414441e86451fea3fb439d81c709ba064c20f800686bb076c5ba82f189f2282a0edcb21015701fc05581db07820d74178957713210bc6954896483b739ec1dc86210d1a06dc05583fd02fe0bc4715854d0b3a139423c8b1d03b60e8c17b87a9096a2c7c11984bd089e0b9c34f90bf093602c4416468d86ba296a337c6bd0dfa243c8378fbb1ae1195eabb89a48c430ff4204d03d16550ff603f83c101560ff4abb83b90dc2102422dc9a72b56522a204c3fd0772101e17b948b16310ff6055835d2552258c1dc807f06ba108c2048e7b14c10ee62a6837d915a2c921aec3fd01550ae68f6838c81bb22e450040ab9cf601fca0183c10a9a0bc41ae82b901563d0403f8051080e116c3108b2b077219b453c87a906fa037445c8a728c4325941dc89b6880f0d74310840713b918861e0854d05e20ae4505435d815601fc75e835d06c2254a1aec6210a9a0bc41e0835c8c4301fc2ce82f11e8202ac75e895109ca26c44d589b70c6a0df445c81c10f52412c4d6445b94e20ee45cc40ab8a9a0f0407680ab040e427c17841078946041a204c4b5081102ae22d818701da0bc42a6859d09ca16c40e087a9209e0edc71592b50156058230fc5e90ef2544222dc0ed0782116c10382f10a9a427a22dc07f27ba15342ce85c705e2139495a956308b655e457845c194ea29ea24ac5ed092915be15492968adb1dbcad24563812e1f8a298d3bb1ad914be3748c0a8a4b095ca4f420f8f5e083a21ac01d0869143e0868dbe89f3351c03f44dd8b3250a2265c01f273d127e99c807e88f3154c2b641d991de01fa028c77b00a1056608f9038827f1e6c2cd807f0746436c4a28fa30f7a11e40db875d1ce21f7c4a58f8103b203c441e81cb00420ac404b9239027e54b40ac44938a96359a248c76f0c4112362f294f489131d2c3d3448381523ed223cc59b2a7d11ae2a5949288af184c23544418b36371221cc63715b50bc6178925c885f0d544fd442d86c2277a205c3551705101e1d1807f0eba4d3c85083c7029a224c88a8f34877301fc2a581b723ea0e8c3979525240505862ce854d0b62139492795c11b5e4fe40e1818302c10dee2408e1a869f16742d88b0d1e6a0d3c1fa917b26f60dea0b0c1610ef256ca1bdc1c508a6403a1a7c59d0a9a16c42728f352b460fdc3b98729126e0d3a178cf41080e2ed4178807f080e0ee459b933906f607dc53244079932132c1bd81f7080e102c10089a314fa326425182f700fe2ef41d18831079205344498b0d1e6a0f8c3978fd5172d108e1aa8a6c8817101c178c40b05e22caa205c37b03ee296a204c07f0b3a15349df440786f607dc10084070772102c17b807f081229a2205c07f12de26ec9db8ab688132adc59d43b980fe0dec3bd83b8880f1ebc1bd859d0a9a16c4272856d0812491c1f684cb02b6068c220840720f63c82204c40905ee01fc3bd837b077207dc216840b029a3cd43978422885b01fc212c3551631108e17b807f079a224c46787810c6a2cbc99c8a608817166c03f877b079a2244449883d119e072c0db9269202229c2204c37b00fe1dec1dc81f7040201fc4c9933912c50f961aa89a687731ebc2ce854d0b6213949e883b90eee3ff40bf862729fe0cb479e815d069a016c78c858f1d1e12421bec8cf23f651143c0437b87820dec076820706fa0f945b683e50a9a01fc9438a0906c21b6c2928e3a87cb2c9417b807f0a9a1dec9438e7b1932128c1f28a1f09123dc4064904f14190f962ce854d00fe0d841e6888f11263eec2118b8f224e2e621bdc37d073e0dea1e2c6f11c8d0dee73d854d250e254c4d8807f06c226b44db89ab06f622e21cfc54d11110e2680091d686fb0f041be807f0ef6081c1dd87af038216c42ce84e50b1e412c22883f92b8245ec36c86ca86fb07ec1be807f2672296a1bec1fb207a2cdc3d78b3b13f601fc1b0854b14ba06dc0b68af7029a03745868f35248e2cc41f1872f165e18d425383ff1d410dee2ce854d094e108a1aec8ad21820ae21a9c72f08f10ca6ad8866285e742e4916919302bd0bc62cd81b707463e5c3cd872f1e6a05347b242ed82b64cda173c49308163c6206ec4d30b3a1394227849301ba070c84a942b1e310afe2cd883d1f4643bc7c142b98d763df214cc6a900f7) (ReplayFast.packedGroup 6 0xd543c341099d925082028c109207a064c09f805102de0764474889911ba01fc2ca93df03562cac5928b5928a22c7ca1f8af08357150cad594ec832704fc084903d00a206dc4fc816f03b2237c41e88dd1d6a16549ef94790192064c0d58315010207c40e641ab82de01440ec88dd03561f7435c8109207a3ad49ef9479019226442b291a5163d06ae20481088327076446e93df11d2226403f8b2b0fba1ae40c98aa906be537c845892b15e20b94318863b0d561c6426d8b1c832701fc0d5835f155104fe084903d00a204fc59541098c4201460288a5a81c3020ca18405193f20384028816e818b474c03f4051837651244c881bb03b60edc82780c92892070403f81d911ba3eec0bd85b700a203141e195ab187a0bac0f590f315e22ca43cc839718aa0e2c1c6832d053604240c940c58376413c06481c103b223a441488df107a05ec2db81eb1652558c5789565018a12cc2ae8b1c83d7076446f8fa311ba41bc03f946327821cbc27285531b5e3f8c2d18b1d1fba131c95383f5163e08cc27741db837651244c8807f03b22384467854323321cbc0ed82eb05ee2bc4792807f03b22384467854323321d743c388df1f4623747dd8b2921fe510c39893d883b723940ec41bb80fe10946b58fc303b106ae4c881d911d222641e5419386120e5c3d48f1d0d921d54758845d0caa0154141410982f616dc0ed4103994e03bc68740e193f203840c981d911d2226403f81d1020603b4a24950903d5040e081817b021240f40ec88e9113201fc0d583e527c2267a0d5c1d911d2226446f883d00fe313c17584b7079a0d5459b410983b223a444c88df107a2edc0d589b6818b02e406281c68207040c0ec88e91132237c41e829f02f60f0408484f105e226dc05c8c4f038e12cc0a693cf173106ae25b8c4e820701fc0ec88e91132537c1be83cd06aa237c41e8007078206ac81e9481019225dc0dd810286fb0bac4b9410383b223a4414889911be20f403f94df02f625dc05c8c4f05d6040c259805d1d1a2b320d5c07f29be2ae20c9c9f9035654240c9435d8a1e027c8d88280832706ac07089f9207a001c1ae83c106fa01fc0c9829f063e38521bec29f078204221aec2eb133906d62d1927882131ebc0e08a1507760e6ca53838c81c310240b789f916560df4a84899101c2542408483c1000e520406483bb038201fc2ca8543166e0bdc25b9033160202c42d386b51e4a0e5ca5481b50a2504260ec88e911322384467807f0a860d549d993c90e5e3c9457c40e1aa12264400383c122461484a84948101921ebc1dd81c1030a42d40ec88e9105205ec1ae8b3705ee12dc070810886fb0eeca84837d142a42dc1cb86cf2246144c1fc934286fb54240e087af0776061485a899116320d760ec88e911322384467807f0a861d7c1aa93b30f0e0f34397951d0c620b942a98c3d28d23f9a0f5c1eb17050bc603f840b07990806ad8866483ef002c1ae41db8aa61694352861e836b0fe495241ab800e2ec20c9c35516f505be0038b2282d71e6ca2d40b78d7a4ed2055d03d27ba3632003c0ab078201fc00380b72aee27e2055c0ab000e2c842cc81b702aa3f6417840b7932205bc05b800701562c842cc875881bb55643fd40b7816e03740b540b781ba02dc370845b000d037620480b7080e001a05bc07f016e03741f2816ba07a26da06ec0dd207a2dbc0b7903d000e07441e094d3200a2bc425184c51ee62d7206ec07f016e0d5400381d102de0f0459b94d3200a2bc425184c51ee62cc206dc8ad176d02de05b855906f902de1e0800703a2081c6c64007816e296c0b7906d02de16840038e9f13f203740558b212ae620cc597400781562c844fc80db2b56001c4c84107894e06aa06ec0ab164201fc06e81070e5e0d840b580db02de55cc0da81931e4a2bc20dac833166d03760b5848b01b601fcab98a05085e1d7480888cf01b906ae31a866e832701fc3ae819282d702ac59080db13f205ac083872f1e4a05ba0b5c07f06c21d74578816b1362064e8088ea327c1036e0b790a901b605bc85180ab164228444d594d315e205ae175800681b705bc05590a90356134459087a929a6418c578872f020e254c50982eb0952388c172816f015642a40d584d100fe2c8429e87a929a6418c578872f020e05ac4a98a13141a02e4254904f2b7a33f205bc16f0b42036c963807f032602dc0da816f0b42036c26c80511afa27741b0866d1c7106d653580b781b607ec0b78e6901b602ac59080ab00fe058c6d88653016d064e06d816f206a08048548193093202ac59084e102de428c03f89df14e229cc81e85ab07fe29b4235882f1f49064e06d816f215229fa083c599077201fa06dc16f01b6041ca6995aa820f2bc4175899081b7036c81e8107216229fa083c0db207a076c50f8007136d036e1e3849f03260f2444a882502de2bc41e381db0b3201fc29e87a90b4216c41e08107131e552498d8a6d084625941fe885f01721cbc0da80db1ab21f2a083c55914fe26dc0fb87e101721724064810683270f1c0c9849f873a3d8c52d419382de0e5c1e3807f03b614f40c995491fa61cbc52e83fd8ebe0d54752419383b62cf40b7839700fe14f43d4875f06aa064c75243c783b602ac03f816327ba4f8c69c41938e5e3c720b7c16f032604fe09f8b2883af14f439c84f28327))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c41fa83fd01720fdc5c083a506e233e40a6922c87ef06dc3cd88c9293a517a1fac1b724f62ef44db844110763ad48c78afb174107c653e8a7f03e225921eed25d03fa0a7c1c4927b0a9a16740c582f707ea0ff405c83f7029a43e4885837119d633645c0879b07b90fde2a6859d0b620a7c79a95a30e5e1ec493c83c107ee2ee21fec9a7119226d21fbc0b907824e5c67643f5977a2eec5c189b723d620fc22042f794fa0bdc53f43e5a86a06f21eec59b055e0ab478a87bc87970c441ef43c98d7a2d521e3d0f9221503160628b2287874c5c10f803903510bce200821e857f05e449741058aa6400468e8740818b031403f816f078604141ca92850b4206dc14f94611cf6254c50880b919ee0764590910f0b3228640e684b51076391475a906f097a44f450941d98a9a0bca082c3c313f2080c8f982030ab2167c95488ad1f5e4ffc2e484a303b22ed45d989b1020a2e941e041d983ba2e5c5cf81d9177107763cd945b126624f47dd8843088226cc88989ac820b080c2ac859f0b92128c9ff8faf115a4aa40db8bb517662e4c4d88b9b0f36151c05c80cf03ba0afc59b8821020a45b21e1c3c3250a3ffc4ef43c38786080c2ac829f0b3e47cc9548faf27fe172425183cb07924cbc1e343cb8ab222b49978a78879343645dc8b97020e2e7a1e3c9650f36516c49d89130f7e50dc35e8a9b0c6a2a4a1e1c3c307920f1c8f943c996420f1c2cc83c91f5e287450d8a1914221e6c3ae87390a7a18d449143c9a3d20f1e0fe89de878715342ce909d13b90f06aa38440831312a468940c580fe06240628b6887533a1424440db817a24bc0bc817d212901ee23c807a818b031450f820323e64a142ac9331177a2eec9548ba9136e0ea406d43bb836e033c72a881f104212ec41e856127e907be94f81ee85cf481c6e84189818a282c9978a6a80ff2bc40b7807f05ce2cac59181892ac62ca20c4c189036e3fc42cd8393077605340e58845163224fca7591b487770d840b68f350e5e23ec4998eb524f606dc4c8918f15f62c7a0c4c1b71fe2166c0c583bb0396247c422839d127e23ec1c987b5164e2c640c4951c87770e4c0db8ff10f6a062c0a6815516423cd439788fb12663ad490e839d03122c621dccf6921c10ede23c81f2873307fc1f042e785ce2c8a1bec1ff07b90dc60db834f1f6620ec835434f874a170a173c16f06e227e20c4c59b0b3a153427285b102c21cbc47d893d1086072c0a695a3248e0fdc3938725065a0d3c0c482e686e32bc410194f086d70dac1b8834885cf0b9c29a42eb909a1af48c7913d0a2e22ec4a4911680ff01fc175816f16462bc41cc83610a9a553452d4361831606aa1afd3f922110bae03f816f05d62c8a15cc44905710bc60a6815528da2c82175c18b05d60bc453e8a7f03e22594102927b1a822c820f8c79b0aae474453c8e7b15f648345388a730946152403281f114da1dbc8da87950e5e18c447d88af211106ae0d58b2086ab0e4c8d742f1831607f47d682f085d70bac53d8a7d14fe166c17b8fa116410bde53d875d0f36166c2a5859d0a9a0bdc8148a791fc60fb4923872f029a1a1c49189450c62449c21f8a7285ef49ec4b2854d14f629c47a08a792a364a1c53941d782aa166c9a981d726fe414a175c1fd03160bac178d14716410bae0fe925c83e315243b386bd07fe22ca0f5cd3d18f232da0edc773065a40c20ecc75d0d7a07641ff856683b31d742d6863511720ffc8b741bb800e2d1203fc07f15e1064e2a9817f2b423f943b98729069105be0038b1a81bf001c5a3407f81be01fc501932f14c5037e03f8007168503662cd8f9c818b001c5a5407f80fe0e4c04289dd04063652042c1fd1b2901fe0288a31000e297a028c9fd000f01fc028808502da05bc0ec88e11fea3d6c1b088e911320f340db859511be20f40e680fb0782001c0c581d1041617144c840ab8ef256d2042c07f00a2062c0b78085018a001c1e0820b0155031681e81c107761ebc0c2805103b223a444c88e11fea233c03f8361079a06ec17294df15522c643af817126b102160b78a5b00fe01441b081d911d2226406f8193000e0f040c58fb104222bc49f094df11c2233c2a580c515522c94595875d23324d2439780d903b2237c322807f0b2a01441b0818b16424b6c26e90ab07c6107c0428b1c81b31ea42d29060818b0764474889900fe01441b083cd0326413c7d880070782062c108810f023a036408d80df07362ca40ed9245018a338457f41bb95e2037eab180de8357058c09fc1551a79037e09f816f03d6037c03f80510376508a06fc13f02de06ac0f58007078201440c5903d209e3ec4064821101be0764474889911c2233c46e8fbb20de01fc0288361079a2dd43ae9349164a2d6c37a86eb090d07ae00383c100fe01441b0818b03d6082c6c641eb827e05bc0d581db80fe01441b081d911d222641e688dd1f7656ac81e904f01be2c9492c8b2a835706ac09f877700fe05bc028836127e254a20ddd3a714d106ae594816f1656031603f805106c207644748899079a0b9447088cf11be3e8c46e8fbb0eba03143189348827f05bc0d58b1900a207644708ff500fe138c02e854b119e04fc31888dd1d6a1ac43d788e911320d84a9483cd14b60e7417294f703822aa40c28288835705bc0c9cb1900a218cc595413f8ebe) (ReplayFast.packedGroup 6 0x11420d949125b9176e02180f701a5176679f862304ea17fc38786831fc217a498c87491b5d1726720856188de33da278c1230639119e2fc867109e2390423384630dca3912278c02925f11256243846788c61254722837b1a290dfe6308c5d092a04440518e3306fe119a24ac0371a51119e7228e491c82132c20d88a7221620340378d3c86ff3cbc2f385e30bbe02b408880a30e26119c18f837f09de0f6c06380092525121e65b85611c81107613c82b709e22a92209c2bb2351102613f8dd10bf219c42048dff082637a430b841d1a2a5454788441d8bf201340398487082210dc7228e41298e00a445083e688273ce42e28d151c8a3cec75f94c68813048c0158e9487bb3ce468a8f3b10da215c1ee9532822b04546ca43a18a1e3452116c0f1256501267248e4708c60124116829f1eb2496a116c5ed1c3a1bc42048de904a218542148dff024b0b047ac40499c8239247238e1d18b6317c72581251bd2176412886130ce217b43788457092a107420988fd12021ffc77988d30bb623dc43e822d045e1b0c3b1879f0c7a0bec1d0804922fe43ca092c125005e392470e804f04de023420885c90bb30a7c6d6925a8b93122422b4119809a0462203c43d080d09361268e32885319dc8ed94c087d718a43448241207a1b5a17ec6f301f230a417e8ef925610cee7198245055e17e410a82af0bf2214c42e8ef310721ffc958869725da176471e83791e1a38b219ccdd10052392470e82af0bf218c42e28de9048a329466183eb10a6217429d8ef30ffe5324725833925c237fa19cc4a300ba316c62f84e71a2a011c75c804b0456186421488a9119a0cec19c84a7894e38f22e2c04f04ee121a118c10108de46347208243083608c472386f5199e513445288f90c8638cca89818f240e34f2118c01f048609c47198de9008a01b440288071de6227c1f385d10bf608c47268333066a3b7471645c388fe1b622e0ce810db116860368805100e3bcc44f83e70ba208ba2b3c6290d12123c0e7903d0dbd1596a649441092a17dc2fa8de91c8e39047268271007a4daa2b0d4b7199e514c213441f88c639042fb94c911fa240477988691d9651046678de91c8e188c1389323058237fc989841e8a93520c67045158236365227ccde909e3095471944db84d638ca26cc47f0d89131e1298e32880f1c1c20344c5823a365225dc2651c65129e1bc8e2c842f1bd458840018be61854ab788f311ea3bcc42a822f0002085a24fd2e90006085a24cccb71c8252dc00f85f12ad648ac973448b9c8e12261338e32890f00ac0928c3088bb1bbc722445b8bba08f2217c6150c7e2354a60442d9ba20f7465b44278dc64b92200c4010d2d109630582cb1929108e24a8e4a883f3bdc68a411982320232205c2591c65102613792ee880f187413e8836880319dc6ff439b8132025c1cd8dfe87fb4a6472243f7821e36521fac12d1b290f7612f8e3287930b1c6f4429186425454795428f9de621a48fb828f0522345400285d50cf608bc72592c91bd10f1e619918d19b50e7e2168a7a8097186c025822e87374afc68a4371891e3a4a1b0c24915490bde1e48b6885cf265c034897283e323fc6e841eb854e33da0eece331ba2545412f92f1196d041e2f085e70d6d03162cd93ec80ff01fc0b080c506c20e7c591407f82820584062818b00fe0a7c0ee814d02c643e48858cf701720b9c4d789b7271e1aa464c8e7b1ba226c423084bd03d626ac15692a3135a041c75741dd853e0d840ee89af017233dc92381f085cf0a7c72487cd05660b9a0f4c15f26824e020eccd9103d235320a0c1d9018a05841b0807f028249ec591414183160a7c0a089af017233dc0f883c7248d07c64d7818b1722019465b802b1e91050614f8c99071237440ee90f9221633dc15982a7028239246ff932909a21a0c87441dd853e0e246e88c99161a05049168cf682830acc0a041d982c203140c5807f000e2e2c0ec839f02c604fc5c441d983160a7c00389a903ba02e469e8cf702aa2e242cf81d883bb0a7c0b183891ba23264251854d21f2001c8858cf701720acc4e489c71cf622b49438e490b3631e44de89c3137e1184a5b86bd07fe109a097c065025d075e23b84750b1606f20b0c161072a05ba0b0c07f02c20314591829f07362c840aa85990a7e075c43781f1236a1cbc68381dc83e32c840aa85990a7e062c0b187531a8617040db816d039634ac41d883f040a0f5475a8ff5133634dc87080f50329075e14f839b164205542cc853f0316058c0eb82f7242e34ac10283d503e234dc0db81cb107620fc75a8ff521c2065407a83fd136d075e59081550316058c3a981d71a86479c1ee83710b810f7659081550316058c17bc1fd1a55077653e84f314fd075e5de81d71775058603f80c507ba2c8c14f839b0756062c437925d1932153493d83d5094605843b791b503e21e54397816d07ea18c40ee89b511f624ec48991d115f626c44d68695202d077614f80b9080216748e881d9176a43646754161853e0e6c93d854d10de062c17b816d07ee05844da88ad250e07744d841618172153414f839b075649741ea838924f616740b088ad03b24decac78d0119d510061e0872f02c10fde0db854d177a26dc220883b1d6a463c9438ba087bb01fc0628b23053e0e6c92e927b03fa0f541e8921707ba)) (q (ReplayFast.packedGroup 6 0x317c00383fd19ee03ec00c82b1130625fc6fe83030b2a150c20b88790b7a1fd440488dd219e11ac03543fd8e3e195c7234249996e39242f68e1d1ba20abc21a8aa510ba0b8c46a863f08c652da001ce1d1c92001c1248361000632dc1fa87071c8a0bf468a8e491c3a0d8430e94cd1c821f245528dd105c6330c208807287eb392470e8361154a1b84003871b1c9610f4a708d15023201cc01782e280070d8455286e1008a1ac472587071c8a0404181887910ea215c40488692a66374437b84110c6601b467b800305824c2c6ff4361853e0ac41578cf726463742124c24d1c390426017936a807b3b9c46d4023849239246f48cf70fb200f408480231ba211dc3ef4023800e0acc0119503154a216c185880b15aa2b4c1b08cb7022e04c468a85631c890d86076804500da12c41fe4109807a1f641248cf71c920d8401e87d9049233dc7248dd10566187a01ec007049233dc724803d061e0c5c57a82b30212374201ec6e107ea1dec3ec8007049233dc6f48e4908ba374401e84f11c8e18542f6863d11ea23642008979061a1022200c5ed01721074200445d8dc21dec00382b30eb22a94723830d0e26196c56989791c8a12cc56843f58fb2001c1248cf71bd239243de83f50c3611dc56a87db196e1ca4098845d1c8d11de1858ec91b2a04cc23b47db803203b40038ad70fba1f844038811113e11b47208ec9053e0adc6ff80990175186e67b8e4906c3186c5528ec90172260434a836120b226121fac7bd0fb2001c1248cf71bd239246e882b32a062a9442d880b0fb603b41858ad70fba0fd43f0c0450d851f760038411285e56e23edc7d9049233dc7248dd105662a9430d87bd8fb2092467b8e490fba37443de8e49049233dc3ec87dd1ba21f8401e84f1000e38cca89860f0fb6325201ec6e119ee37a47248cb7003200f472385ed0fbe0c345528ec9017252dc6fe47df800e2ab201eccf70e261f7c01e84768fc3001c56b8983061a46723efc0070e261814722822301fa0c344bc47dd800e0acc55287db861a2af23eccde92a2a131c65b8e3304aa1efe3e48e4687eb0fd465b47298c0a4e44394866b1ece391472584371bfe1b944858e408f7b0c3c08444f18dc2001c6f487130e1218149868e451c963d9c14f830d0c2e19c46ff8099052a26545a18871095a235a204cc95261a183c3c743618af644a2124c409049217d415d8e491c960d84088812b1a2a391405684810dca12745ab436185760c72148c5a718ed09262048291022204ac0918e491bd237fc68a8e45196e092418583611ba2462c7648e470bda095c37794b701150d861548360849337a40038123196e09246e882c909e109261248aac8f77001c5f0429188120c74164829089e337a48c58ec91c8e390439f84f1196d102620485f5057637a472580070f76044409583171a2a39140568481093a2d023ddc5f51c96392405182bb2362031c6e88037005617e47208cb70492121c72387130bc23912204c409231637a472380070f76048c18b8cb709b62ab23ddc2c91d9239048c58e471c9246c4026873f0e2a32dc26694ca881310243848e490f670134723440988120c347248dff1ba20aa4ad444099c9237a46ff8dd11c96001c1548aad0492092c65b84091c8d1ec602c8dbc8f4f40f461a47a18c0a3bf2342c629259230d411e83b30eee016c3f485890d0a4a6a3cfc12300564d7a3cecd311a5a0aa469d478d9be638c41548dc28f030f4c51144479cee111a3b9c00908b503ce6598c7501e631ea173caaf05ce25423a2c7451c7d1d9e978870923111cee39d8e428ec72024484408f805e5604027808f19151d6630a85f30c7a48ec95d474f9d6e29a2261c073098652ea3a2cdcb055237e239dcdfb05523732081c10319cd069e0d381a10a69173e2e78ed48dfb1d147b046c18dfa1b0239ac5a32b611ca63028efa8e4f40f476646fd820203ec67846f78c3a181433446c9805e309a362c93706950cf619e851f250d1b0e00c806c8d8331d407f8cb88d7f1aec63a80f118f51aee07a80fb19790dee338837a8d633b9ca2046a58d4a32d41328e2e8d4b09a41338cac8d4717e476395328d370404482468d821e0f82337c0f5120919b633e8705057a204c3d487af2ab21ada332c67705563c42312c7f511b513e67778e4083cb1c2c0ac83712a6e1894891404d809a136c65b92f109f101360268dd1059217b40f28cb702464bc413c8de91d92390418e86e10e16391420c808b074107960268dd1059207946f48657042a391232bc4630c8f1cfc72042158a4a23d444f8ccf200239020f2c05d0c5209b4964823d1d9234540208e41296e333c00f88a7101a01b407680f70c8e0c72026c5f51bfe19dc1548653196e4bc46f4824b25e237a430a85f51bfe0aa433b85ed1e22345402681e5091e391437786971202215c10a46538bda10d442d885d114a1ffc66786971c821bbc321c4631c8918ce2088ecb101211b4a6b8e4108663912310ce49231607748c58dd10bea37fc15485f90c3a1c243108d150526214ca9988ff196e390413f84371dc918868c58dd10e12044471985fb196e09fc30fcaa50c373cac19045fba582214c77980451b2a3ca471e8337045517d634484128be3184c65b846908de391472094b70dd217c4abe8cce8bcf069443084c725e517862fe80290492) (ReplayFast.packedGroup 6 0x392400081b9024609e40158e951ba237fc1548af50612013472586e303750cee65b94b70842190a0dcce471bd206e4371804d1c9506e60dd85ed04860c240268e4b0ce2125200dc0071c92000412181b90cba193400d8e1d06761b9c3798e4b1c8a0f9c67b82b115ea0b8c16f827d06e232dc68a86bb003210f617c8877102252521f3ce490036387419d86f31c8a1b9c72580010372198432e82430b7a09f465b812506ca345408991aa86cb38740038e491bfe496c33b843c867700040dc865d0375006e00081b90cc2193432e877b1bd2001c724824304f609fc00d8dd1196e38cc67b82b32a06011457a885310b2216c18382e11de6221c405837b1a2a0cec2598e4506e24bcc725433b800e000c5e9806506c906e60038e490002090c0dc8e1d067633dc1588af505c609f465b80fb07ce21e417c43e7800e06e470e8de91c920cec67b82b10002090c57a82e304fa32dc1fe8e4b0c3a006407d80451c66086c10e88090c6601ac755818b031e1c1c6ca8d3d0422082c9a0815f026e078c0a48b12867706e470e8e490002090c19d86e10dce1bcc7258e450c3a118c72085f70b7a09f465b8eab003e10443018d1506e237fc92d867707ce4b7c44e4603803e17dca51956a8b7b118c720861d1c3a001c72480010486374415788ff15ea215416d887706e2345419cc2f901ea0ce465b433b9bd20cec0dd856384fa32dc7248e1d099634541218563058210dc76281130e35158e0228e1d000e392492d82fb10f221dc3fa88d909e34ac4117433b9c9237a470e80071ba20abc57a833b05b5088e2fc82af000e00741fe89051c96040472287070445132e00382430996374413e8cb723ca03d46ff830110f21fd4a2081251c95132e00382af05f621e443b87f511b24ac475c41b99bd2001c7248c5b18be0004121827b04fe374465b8e33008a006c67b82b32a062bd4429885b06120c1c1708ef3101606e41bd8d15096639141118e4b1e6238f4ac98d94896703f4a6b84ad896227021bdd50310b62054159801d085d06e6a8188530566007400387bb17c6000c2ca854301fa02cc2de86a30fe2237433a8673037215ca00dcde90002006c370837b022212b46ff82bb063d12b60008de906f6392413d8dd10bf238cc13f8cb704860aa42fd437b84f6374413f8cb7003a39242fc82431a2a01cc6ff85f525f2392a039c2a900e5006e0588de9000209fc65b804505ca001c1bd8d150222006c3dd80030b2a1884a9c8bd1095a45ac5ed401b813e044413f8cb704f6001c724824306121c4c57a917322160dfc01b801a86f700046f48e49048606ec38987091c8a0dec725447793aa47544b541038d7e040a235cf012881115e1498f08889b0fb4759443781460b048d8442f812e03bc05d42fd8172267a124c2c92361088e30e83708233205c4024115803a4c44a9940ff800e2652039c29310a654ca011c02319e203bc689402381fa03dc65e401b8f1a1cec3a2879d0836132c956806e8007001c4e14001804639246f48e1d0006006c72386f104a20924000802f00e62a941118cf705be03fc1168d1509ce0464725841108ad03fe70e825119ee39243788e4501fe4acc4c081151a29088e70e8e4704a22a940018e490de2092400085ed00920b047228dff05fa19dc208842e80e7008c6f480030036391c1248e1d1c920004017829f24b60ac4111919719ed000670e82511c921bc40038dd1055e2a94171800105f6104443c80730fea562c68a42499c3a094472486f1000e2b542f68615196e092421b8aa507fa392c2268cf705be03ec00c8689256637f468a8421296e3914308953708bb40ac7c8444d84a22a940228e490de217b430a803505824dac6ff87cd1c9a19dca608ae9280e561221bce1d1c920a7c92d82b107eb33dc8cb9320849332dc72485ed1c3a1bc40038dd104920abc126c01d0d36391200dc0231bd2000c70e8e49049a006c65b83f5156a1bcc3738e45080e392a1fac01b196e392470e8361049a2a946e882e307ea391423183391c810fd61b082fd082210dc6618e408037000c70e824d1c920d8400383f5003639141fe8e4b0f4210442198e41089a33dc07d87e1255a11b2226c01b1c8a001c1b0824d07fa392c3d084331c82007c2fb8411154a0b046ff83e7051e227221ec0f52595006e022824d06c2001c379810115c21ac41818e4b10f21e844048633082201b4038801b1ac21e121face491c3a0d841268aa5000e374416d83f52a661044429885b10aa3bcc45288772882392c30e8efd0c0639042658e4506e2345407a82f8883b392c1fec6e70d610fd60228e1d1c92374416d801d2a66214c42d8ef310165104036956b1c96040468a861d06e23912001ce1d1c921b84001877b07ea391c38f87170c2a17b41288d990c7a34544798ef310d20ff420e84e7009237fc2268cf687fb236c65b43f59c3a3924003865b06c2093455283fd196e0fd4383843d0f920b8a21ece451c3a392417ec07305fa34521fec24d06c21b843588e4b0e0e3914080830310f2215c7659533099613e46e840038dc2387472480031c8e1c7c38b861504a20ff420e804919ee0ac455282df09ce563468a441d9c3a094472480071ba20abc55282db09ce3454200cee72b150ff6001871f09aa1b840018e470e3e38741288cb7008a128c72485ed18b6))) (q (q (ReplayFast.packedGroup 6 0x2a9412d825d196e32fc723404b804637fc6e88e490552000402580471569012e1868aa5008f38cc12f82610095008e00380010046090c023826d04e209bc70e925b196e2bd41b282df1a2a0164a52871f1c8a04041fb89c280b31c5c0dd4047804639246ff8677000e00046e882a915ea0b8416d827504e6391c3298cb6804737fc0038e49000207740118e1d24b62bd416f804725923454989886910ea0bfc07a80f9196e39142038048808f0774011800724b62bd416f8e33000e3874000804715aa099c132804b9c8e4bfc65b40479c96387472480010e2e1c6c2e2841f196d008e0ee8001004618a497892c9047a08ec68a805b00b238cc65b800718c231740478ad50096011a047ccb7000e1c243858e471c8a09ac07b842112f22b44187907c804707746ff800700462d12023c26b1c8d008e7198e4b1c9219dc000822319ee0aac023877b011e32dc0118e470bda184c13591010c79008e79c871325fa34547228023008207c2023c0071c92088c67b82ab15ea0c3c7198c6118ba00041158e470e2a011c65b826b155908ae72580070c463ce438986050cd234547228e7f09022d02111d18b05921c54095831883bb39246ff8677000e00046e882a915ea0b6c11192f1196e07743514223800e37fc7248dd105522bd416d82e10bf219dc00086971c96392415488fd120221a442b8f3b1a2a044479c83211c8e1c542618435196d0856392935c83e31204a6241e580aa078c9c641b98d4a3864706826b194d064696487a7026e1324968418f897e4b420acc1e307e503ce81e81ce8047008c079410d8c464bf402d87b081a318a43d38f56811b18a4761408b805e013c36494d1011901ce1368c950bba4c0a023c04f0d9200bc023808c809718146de4047a6064c040bf843b0c5500f61249321001e116a00dc2751e721c2461a946f2ab21b6c7408efc800b09d418b92fd000700246d040018002090c7248de9000e000c00d8e1d000a00f467b82b1008e391c37884011a2a120c1f340479c92387467b82b1000e090c0238d15009609f465b83d907fa03ec725861d0d120ebc7ab86df0dc2197c38383031c8a173c43c8e411d96106c236404b9c92387467b82b1000e374417195031d8a215472588770dce0bea023c2b1000e316c62f8243008e03c404b8f0f10f221d442b87f51012205ca818eb9009608ac0688dd10c3206dc0bb827d196e38cc00c92fb066a1fc40c8818f028620aa01ece1d000e37a47248243007a391c37880731a2a022c141843705820434762841d196d022e1218de91c3a391c37880731a2a0a7c287828880e7001c588840101ea03e414f8cb71b5a391201ec0a31c3a3924121803d0dc21b9c3798e4b1c8a187434483711a2a01cc0928e1d08c639040038dd111fe215443b833880e70a7c14e403d9c3a090c2658d15007a37441118483196d00f63468436800b006c70e80071c9200041218dff24b619dc0028cf701324b0c2b792b710d2374407d8875196e0bec13e83c4800b006c92d8dff1c3a37a472480010486001472386150bda1bc421440058036001416d80b11bd2387492d8003000e3924000824304fa32dc1f083d906ca0ff41ce83ad1a2a392c08790391c8a1bcc080856308ed001600d925b1c3a001c6f48e490002090c0028e470de200f420083a1196d001600d925b1bfe38746f48e49000200143798e4508c639040398d1502260d72039d25b1bfe090c1b28293196e214c13e81f0800b19dc003824305f621e443a88770fea21a446c8295000a13c200dc0031bd239240008243060a0c4400d8e4700e637fc0158cf701161b8c3778e4b1c8a079468a81591ba209e465b80ef1312392434a8291134505660238615048648c4a81408b84860c14188802b19ee0c4c17e8af8805717b47ac8e951c9600dc015848680e737a430a83050626090c03986e30dde392c7228e33009a33dc15586651a2a54dc0ac83bd076a38f419b8af280e717b418883050626090c57c82a90556374467b8279006a0cec8b9808b1a29006e0018001060a37a4724824304f609fc6e88cb71c6617e40398dff003633dc159950306f6214c68a8ef31d8a392c7758f31066a129a039c5f9055201cc2fd8d14803701147248f591c960dfc2338d148007001c6f48e490002090c00d8e470006387437881b919ee0ac41168af51a2a0b7c1f3821517190f9e0038cb701f60c0c31288788373006c7238e490006387437880071bd2000412181b907ce108c16084370a1e03b45888d148847392470e86f10bda18546ff925b08510f9e00d80030506000210ac71f09ce1c5a0dcc01b00060a24000403d9c923874378800724b600f2001ce490036391c6f48615000e000412181b919ee000c13c8dd11c660acca818af510a60c241708ef3042a1b8c3778e4b1c8a139c75c8d14842b540c42e87ff056617b43ac87bb0efa4af434c86731f11000e0dc8cf71bd2006c72386151c9200041218cb707ce000c37086e30dde392c72282151bfe199468a81592a6a54da10ace471c921bbc72286e1056e4a6418f4003996e001c2118dff056e2bd405c82151c8a125494c8002892b0c5407f4423800e0aac57a830903750f9e0dc8cf70036391c0038de91c9200041218dd10566540c57a885d05c21ffc46a837b0a4a345472281e5084506e600d8e47000e) (ReplayFast.packedGroup 6 0x7c623094b681e703cc78341dd800e37fc6708456832309b41659274831f46bc9d1412b8cfa18a436b83b3039d04961619482822b19f47a1410d8c5219f436b956d09821a12079c0230e921cb2078c00717c503469578cce818715e43e2849b0a3e420a045ccdd19e631d439f8cee80b317cc00e8904808f1a0c023404d801e46da025c2c30d063282024c65d1939011e3d4881280830a248c6402b8d82329c67380fd1c2d008e3a18c808037181c8d64005ab063332000c0011c92001c00d80051db23874011824304e209bc7238cb70de200ac0928cf7056203ec18188771022011c0208d14808f03cc2b3871f0fa5010600c8e1d01f639241589494805739240028001004609c472385ed00363b6470e86f104de32dc12180071c961c5c01583e107b2010468a810f02b233dc076811d05620c0c7228879084223dc2134041873a03d45b1899f075a07fc0248a6480570014000802304e2391c724801b1db21c5c70e86f10375008e000801b000a3b64011802b235e30d2015c001000a006c76c8e1d1c92392c373802b156a000400d80051db238740208d1529b6122a020c005003600047248e4b008e0b0467b8ed91c3a001c02084f88093420450240479db2387400391851d92345472083f5008317dc37382b101e2532477c82fe8057392476c8e1d1c961b9c003871729b60d843e48d15196e03d417f887910ee1fd446c856480473b6470e8007004618a496480d12b02049435f81911329008e76c8e1d000e392472586e7168a392476c8e1d1c961b9c003871729b60d8468a8af5058233dc07882ff10f221dc3fa88d90f92159465b40058036000400280230082011c314802b26ca3d5a015c02b1ba1011e01182431ba239240028e1d1c961b9c15785f9000e0bec43b88d92991010601182431ba239240028e1d055e006c00080470c5200ac7ab83eb01e61b1c020804f1a2a32dc07a8115031656ba015c2431c92387415785f9000e1b84045871f0ace34540158629009e090481e818e808f00140038e491c3a392c3738b451c92001470e8e4b0dce008c1218dd1055e001c000871704ee32dc78f95328047374472480051c3a0abc00d800100922a9417180231c3a0abc2fc80471c961b9c55a40239c9238742fc82af008e392c3738007004500ae0158cb6809337442058e1c808f001c31492c901a2345498186e1196e096c015c01d0cdd008e38b871b29b6118c2e28d151c8232dc07a95ba800b374400d8001000a00ac3148023060a0c4c3938f568047392400d802b0bea33dc000862904e632dc13a8e470486008c7ab80f306f63452015c00104ea391c121801b1c92392c33886e30056012c1828311009100ae00082751c8e392472586e30ce2090c00d802300564af467b402b9c961b8c00382bb005602b4088812b1a2a391424e848117b5008e1218007062a0c24015803d15e90016000801b000e001497892c9011a17d40688cb71a2a0c3c67b830d0ece03bc4bc4005803637447248e4b0046011c0028e470dc62ad41868317154a0126015803c800b000400d8e4918c2317479c93772632345465b8005021a177c209837b19ed00161868005154a00f61598cf68047001c0238aac803739246308c5d0002008c370801b007a38743788e4704e2077201ec01b00461b846ff8e4918c23174000826d007a392c97892c9196e077468a8e470dde3914024805909b62a9418582c92b8633da024c26d25320c8201ec26d0dc2318462e86e303ba391a00dc0230dc237fc0038e4900023744154801b1c3a0b6c37986f10dce2bd47228e471c9600f4121827707b232dc1b28d151e8a0ecca9b403d88162a9200dcdd100461b8472480010036090c13a82731c8e32dc37186ef1c96391401e8311009a33dc1bd8d15091e52ca01ecdd10002006c1398cb71bfe392415482751c8e19dc0038af50ca60b8200dcdff1c92374415480010092011c55282e1007a392c00d87b2807b008c6ff8e49007a0002023cdd1008e0002024cdff1c92374415480230dc2001c57a82e101860c8201ec2a90dc61b947238e450b8a0f7465b40239bfe001c0008023007a090c024826d04de387492d8cb707c20f641b28d15021e33dc04c80fb0032079677a8302821f043c0f24049807a090c0118e491bfe19dc00380011ba20aa42fc804b1c3a07c472580490516013c1ec83ab21a101266ff82431c920aa433b8277009107c617d887910ea215c434849e8117090c00382770e0e093465b407390f2215c905404b848609cc024c6a3196d00f601e8dff1c3a496c00380491c8e012c17d828f10e9012e2448e1c80930004025804918c231740ee4049807a496c70e804b1bfe001c724800100e60b7c04592c91a2a4c4c434887505fe03e407a8e45196e1c1c024408b85be387438b871b0c4617147198cb71dee09941b28d1480e7387472486771d9239042fb807325923454760931280e73b247208e490e2e4c8c4858cf680b30aac0268cf6807b00047248dff0046012c01e8059156a318462e8e3300e60c2c0ee8e4704d632dc980808b26050776302808f821a4c62039ce33186e391c1358cb7192a10243079513162901667248dff053e0aac93f8cf6807b19dc18683171d9230dc039803d1c82391c65b8cf7291e17dc1558928809739246ff80011ba20aa40258e1d05b6)) (q (ReplayFast.packedGroup 6 0x438080531c9501c60b6854521bd007e70e8cb7003e391c01b800101c6063c725813d1c8a108408086eb04d2001c1808b63169e21e422188f710124b9c03885ef122e0fb4590413d800200dc071818f1c96387465b801f1c8e09a409e8e1d0002063c72586eb042508666ff8059a906049414f80591ba1084e262899e831f04ac1ec40e39c3a32dc00f8e4704d2001c68a80f501c6392c30986eb09320c0443c887511ee234c0c78e450842120466f92e6831f118400040e39c3a32dc68a80f5003e391c01b800101c6391437a8421133e2d3c0acc13708de110a071c629000219f470e80f50086391c13480070db21b5c23f804118661c9c04accf7053e012e04b8ce91e1d010670e8007000237fc04e80d3102e21d417c846919c1007e70e8cb7097600dc3118e1d196e010400f8e450202012c77b806f806e09c40c7404b9c3a392c72286ed000217fc3118d150902014c56e8e7f0ccd007e0208e4b0c46007c68a8ef700aa3874003827107c20f6408e81e302b2043c0718dff19b633dc04a80fb25b1007e0208e4b000217fc3118e1d000e03d40298667003e202c43d804b05f1014e70e8007000209c46e88053186633dc58782131e1d014e70e80071bfe336c96b404180020f641d78dc6806f32dc0008de900a6010418b87050e220c4c3878e4b1c8a391c12b806f1a2a4afc6ff8277006e33da037c0f712e5010602986e11bd232dc00380011c3a093c0378e470082392ca208ef310ea0c0409ec0fb051d01066f48cb700a638740378e470c2a093c3708045000e00043818e4502022c4468a8041045d01be127800700021c043868e4b04ce3912029cde9196e0004037821900a6391c12b813d1c9609ac68a92bf1bfe09dc147c5f119ed09de12b800107360b1c1c08dd1053e3b24323426b84ae0114971828510ca391440580f70842093209eccb704ae04f413b8e4504ae09aa13bc001023e123c18e84df08c20a7c16584111c82330c6e8413d996e095c0228d1503ce391407b8421049a04f440241e7800211a467b8cb701de095c0f34053843201bc65b8de9000209dc95f8dff00a6392c33d828f1c8a00dc67b839b0bcd00de000918d05a234a46e880370bc23902147c001257e37fc08f846919ee0b1c6e882cb0639014e00085ff252a371c02987ac84ef08640378de9196e345413b8e4b051e3914263848101ee011400092f310ca202c40d824d01a6106c1cd85c8851f131c142c00108d233dc077839b008a4bcc432880b10365284069841108fe365409984de84ef000410c806f0f2e3a04116c61d2ad908660378de9196e001c0008e1d049e086472586172882099c4338e4511aa09dc72386eb0d6208b42f58609296e4b9a13bce1d049e011400380010bfe09dc116c001009711a40258000843337a4037822d196e38741278045000e000410c8e470c2a01041428e4502021bd42108303259e0932142c24f008a001c0008277845e03eca67422f9e1608ba020c29f1d8a336c0208ce0843338741278045000e000410c87971c8a104408082312aea093600094d700da33dc00e918d1ba108b665b8e1d049e001c0008d1501ea08b472385ff01e6392ca2082671de6391443a82f908d2012e67a804b161d08b670e8cb701ea093c00380012b162194779880b10ea0be41e3829f196e33dc58794a11d9252da079c0010cfa1e5c30e85c080df37a465b8001048603cc11692bf062237fc0378e47049a392c13c8cf707360e0405c82fd04ee09f63748e4484f317c40004277996e079e0f38000849b32dc079822d00de391c00083050622090c6f4824d04df3914135c421008a000446d873f10ca3904405846f29ae33da126d5372072123ca5e942d2ad901be00092bf1bfe0c1418882431bd2011413d8e331ba2093472592f3058e219467b880b013e442c23784691a7a3904722841b00dd09361b686af1b8d08b60798243196e37a4022800700023874921822d1c8a04041338e4b0462093472382850dea1084020830319ee10c443c42678202088a126c0010cfa11746e342319c3a000414f8ec519b608c4670422d81e637a465b82891c3a090c00380010432392ca208ef310ea11a467b80fb05f20a7c2a442198cfa123c89a40f3996e000468a80f3062208b410c8e4501ee09341208e4704bb10844ce899f132e12ac7408998849b391468a8e4b090226744cf8999096239fc4cb4219996e37a4079822d0432391c12480008433090c000827b1ba200741208e4b25e611844308e4110aa17f410c42418bfe1874a2b956c845b03cc1888d15196e090472280f7045a391c2238e770842273c4e684ab1de2272a116c31105ca000434786310cc208b2120c00101e634546f48cb70482391c124c4610c8d090618882e500021a3c318866108d233dc077822d933a267c4cb8595266903ce68a82431bd232dc00380011c3a490c07a80f31c8a088c725867d042e391c30e8dc70db23e4ca2b42238dda11aa079cd151bd2387465b80f50002490c121800718c2317411180f3045a392ca2088651de6202c43a82f9053e007c9d8942d0b4e11a402381dc803f1044219956b003e3902116c67d0c3a170433140f39bd238741118cb701ea090c000864d050203cc115c46903b903ce34180f2844737a470e8cb701ea090c0008e47050a010467b81e783ce) (ReplayFast.packedGroup 6 0x32da020c2430082391c65b826f03ce3452020ccb71a2a010c1218037003e09ec6e8801d009639140208e4b09024b8c432880b103601ac06a818b1b2a074410540419a2a012c01b8c6118ba000433e861d008237fc15e866d06da09046e380c30db101060258e45196e00dc13d8dd1003a00040218243003e010467b846f1c82106c2d0404b806e09ec6e880010486007c65b8c6118ba11a41428cf71c9601046ff84650cd9010600382a715ea0c1c07f4037806e387400f8cb7000e010472382691559010601b80010bfe010462e8c61011d010665b8e1d1bd2093c00f8007155a00de70e8cb70002026401b82431c3a32dc0038001008239140258e470dea016402580411c8a387472386f5003e001c65b842117a6110c1f18be10002111c078846f07da33845908af51d121ad45f2404b8082391401b82431c3a001c00085ff0096188c13880530d06520c14f8f45066640f408a8e4b0dda17a41818721065a21e471688810649014e6e88e1d003e001c66d952b1e8e000447f846f1c81012e0208e45006e090c70e801f196e001c6f4804504ce392c1188af50096014c6ff404b808a001c00082f9045e21e443a85d10baa215c434920b2586374416b8cf6808300dc00f84c501fd00de70e801f196e001c0008d1501ea00dc72380411c8a1bd421089c302b22f4a020c0371c8e387468a8243000201040c78e4a8083012c70e8cb71a2a03d40218243000e000402087d3218e30cc393847f0129010631480010cfa387407a80430486170c020404b806e391c70e8cb71a2a03d41218007000237a410b82491c8900de68a82431c3a007c65b80070096392c01b827100e639143768b4480e700042348dd1003a387407a800719ee2c3c21e40379c3a34547258001196e03d4021800718c231746f482230c2e3914117829f006e1a0c0718fe08097387465b8d1501ea010c121801f000e00040698de904e2012c7228073218e30cc09b89c11d025192039cdd11c3a03d40038dff19b64b2c17c85d300e5012e0008e1d000e03948638c3308fe33dc587804a81cb374470e80072a56336c23182f91c82111443c40d38c3a000433e85ff1c3a32dc68a80f50086090c6308c5d01a6014c2f4836d0f4a169c40940d3800238740038dff03ba034c8ff8cda81a708bc2ea92ca80a7001c000829f058a0b0c11782f919ee37442e8946710f100de1158000803f32dc0008037003e014c18b87050e220c4c387830d1c963914723842101ca2a9406992bf032237fc6e882a7051d034e7258d1501ee120406940e5803e0004029870f1c8e136c65b40d392f6415c4be4053803e00dc65b8c6118ba000402980e51bfe034c9648f390322392c7238dd1231219ec077831d053e0b4421a8cf710a60e6c8ec40ef82220c2c67b82a71549034e65b80011a2a01bc0008c5d18c200dc00f805301ca37fc0698cb701de136c72340ef80a600dc6308c5d000217fc04740e58d060af476786b701c7169c02340d3996e00dc00f80531a2a034c72580e31c8e010c0728e45084214bc3b1824c81cb014c00f8cb7006e34540698e4b01c6391c000846919ee006406840e3808600042ff8d89082203946ff809d01c63914240824d0232176a071c09d082200042348cf72942038c40340e5857a1762071c67b0349034e029801f006e000433e8629022a043436c8c35063a0b2c51d89730bfe4622029c01f006e32dc000824304ea09b47238dd100a64afc6ff80d301c6392c13c867b19ee0e6c05c8f2d0869038e00081cf022a04ac9e340d3803e000402992bf1bfe00dc1368dd104ea391c18283110486034c725827919ee0a9c4c440d380a600dc00f8e3304ea391c1828311196e000433e8feb039e0454722904508420a5c35b878f2a26182422189d080a732dc0008d1500a601be07b80ef00dd014e65b8037003e09b46e8801d04ea391c188824300a6392c06980d1996e3454021800108c23904a5b80d081a709f44cf40539a2a007c01b82751c8e09b46e885f3060a0c441218cb7000204543938dff009209747224049803a00042348cf7054e4aec42d8815085d007e01b8cb7000e000470e801f0dc2014c071825b04d23744723918d0c461c043868cf71c96391401580491a2a04946ff8ce10cf6315c9554049a31a182c37080070086025c24080d3103a205c460887505fe338402484b9082219a2071c053003e387401b8cb70002038c68a809907c24b24a6d871d023a25ca071c053003e1b8470e8cb7000e03d40718e4b060221e443a8809102e039472391330931039602180010e1a3914240824d01a6106c04b85c881c703d402186e1000e000438187011c8a391c210813d0499014e70e8cb70002014c04cc0fb020201be67b84691c89014e04c8e4b006e014c02a8243003e1b8470e8cb7000e00040378e470e3a184c10c80070cf631041808cf710ea027c08988d309b2039204cc0530486007c3708e1d006e32dc00380010e061c0472291a102020a2c1f08125021e37fc67b8ce1003202640f240538486007c70e8037196e000468a80f500a6391c0718e4b0e3a063e230849881c7345470e80f500a6391c12186e1000e00043818e450842038c6ff8c3319ee528409ec80b10f60c02071cd151c3a03d4000804304861b84003809d060221d440b80d308fe4d9475340538486)))) (q (q (q (ReplayFast.packedGroup 6 0x4842047cc99164101460db83b8808b38a468182a31c1100de01b859f10d64b1c07f8007006e1564943886b168239ec01b886b012a1ebc00380450ed6023c0db88bf1709011673d803710d6167c0ce8559115a4a1c02880950f5e026481e80070b8e128c5ea8a8d177e06dc1dd804502ee22fc57a883b0eb61dc4ab1926317ce14ec2cd8b2103960534a4c4099800e2f8c5458bd317b61dac3454051811e0254003859f006e15642e384a3250e21ac9638e7b1352001c5c3903d019e001c04c805116ed02660038b84811f001c01b859f033a21ac52f405187fe151c2d781770ebe15ac87b4045a1a6495ca854037806e44b41028051006e22242ab912d040a037c01b912d03f608142698c99164201142dc903d02c101160039139009629ba01bc037008a167c2ab85cb07a21eac04a40698b720502022c59f006e155c2e582072a96025201bc59f0b72023c01b84bd250e1734290816107a2447201bc0371436011401b8950808b00dc0478e7b012a026402289590b1a39ec1c98af11432277c0348a1081330e5450e4045a3d20f4404c4037806e023c04a858d0b3e39ec04e925d072a0f443d787e90ee2568c0a68044813b00dc04780950b1a39ec5908155008900de04780950b3e39ec2d8803709ca326492e854d09a20f541ca83d1013a1ebc3f487eb211e1dd43b883292b46447c63c809f007208549a0835f0b1d027e145823f11ce25d204ec08f006e49741e8839507aa3264268854d012a167c73d809d0f5e1fa43f5908f0eea1dc419495a3223e31e41c98389051608fc4738ac0813b023c01b925d07a20e541ea8c9909a2128c2a680950b1a167c73d87af0fd21fac84787750ee20ca4ad1814d223e31e41c986b907120a2c11f88e72b0e02e40e3883b107e44ec4558a4d209a294201bc08f012a0e54590858d0f5e423c01b8a7d272e012a04cd361115901b60db816d00d901a631a8068812b16e40b0408f8b3e39ec2d880950132023c19e84bd089e4a1c2e68c992636146c28f85211d2e078c0ef90210f860372047c0951cf616e4003809f200a081c251909f0a42023c4aa8a271452278c03f83ff036e1e8c9b1408f800e027c103925d164239ec0aa809d000e027c103925d1642025404c859f1cf606ec0478d7d288e0e742eb921f1511027e02880ff000e2d1c0038099012a023c85d809f03762d0425a8007209a22c43ea92131659027e0038e7b167d026604a88ad0a9a167c0038b210d5253943d48af520ba1cbc50781551272232c42281c7017226a204ac59f011e025404c409d938a2f545ee912f15190266003808f0b3e39ec81e8099040e49742e58b210a424474984839d13fa175c04e8a8c8133023c3d7903d0132001c2cf8e7b0b62448c0e086c70d961484293875b0eea163c06485c706e2112c251820f24a22c8404f8a2b145a289c5178a291ebe22dc875409f89c214fc04e8bd517ba2efc2d583ff21d605c428c409d806e271c5ef8bd724c22f0204ac4bd250e02542e64099811e47a44568095840e1484891408f8b7201fa039c3fb03ad01be29f81551906071a036c53f1a320554641406b895e3e12034c441108250da033ca390782279202cc4e507c9014e056858e809705b40db859902aa3f6480d4049a2f61b62022c9b314f62e548978b9c808714f439c859709e501062cb93ac806f1ce4407401d803a018c0338a36803b2744034895c8033010c1134001806e000400c801f0a2a0c82000c019006e007c18d8cb7008239140228e47084200dc68a801d00860064000829f059637448c48435261e0932022c0491c9632dc01b8019003e0c6c00082d1008a33da024c01901e5010665b80370002345400e8019003e001c0209299006d011600085ff18c2317415e82cb1bfe023c1e48dd080830c8c4bc82cb0859006600f8cb7000e000400c8041008a39145e880fd0ac2110a022c0411c8e00dc0008cb70032007c003846919ee02e457a82cb1ba210d442d88a5199e11847204041996e00dc00c801d1a2a03b400f8007000201047228bd101fa365467b8211041a0784168809f22163a32020c27b1ba232dc00e8d151e7237a400092bf1bfe11a467b82c71c96123c116401d80de000200cc037003e000402092bf1bfe00641368dd1009603fa00cc041006e007c0038de90092391400c8e4b003a374413d8e470dd214544e1401d996e090c01b800100824afc6f480191c964bcc432880b009239140228dff003e001c00e804b00da12b44e140198092391465b80450082090c01b801f0002014c72384210a2a0c7c14f82d119ee0e6c00c80bb0f121b0a029c0010cfa4afc6ff8243000e31742ff827b0c3a371c6e886d9092e012c4e189c1063e40ac7e084b1053e1fa466180a71c81012e0038307022207ac57a4049996e011401b800100824afc6ff801f000e11a408f8cf71386012472381f1077d0126003801f13821654000846919ee090c1728cb70d1e18c413d93351ba226f4153843329623902020c037003e32dc0038d15008237a413a8e470092392c0258e450dd210842408bd31cfe2f6a025c037008237a413a8e4704da374465b801d04860342024c037008237a413a8e4704da37442f98cb7003a34540218243000219f431481150db211fc0258dff013a0124722842100da4ae4402404b857a1c9a024c2430092) (ReplayFast.packedGroup 6 0x614357819526a600948d39137143d009659b8025141906565dd933f16fd063629c8155118e36c202ec05d072a0564590811d1cc2237c41e818d22ce0eac0ff83d7062247740bf8b21029a06a476d81ad22c24df41a6832d260617741fd8755113501760ac8b211cc22384455818d06fa477402e8b21237e047202ec1ff0ea614e40a6915503520f0c02e81972a3e13b40ca8bb9172e10e483c41978cd6362c6a98da3157e098456341958a72547c2768739172a2b1c258842a831b2c8408e8e6111be4b6ca1d418582b22c849f18169aad23e7a0acc0131f262c8408e853902a32cac0a1d33f1631004e2dc83ab00260e541ed83d9025a007a009cb21023a004c73088df27c650ea088c3950b7247340888c6e827f017c53f412b9f46165439c8f6c824b4e5408481a8823b017c52d411580be29a2088c12d000100960958e6111c23fd446f8645107a237475a81b70a72055448b816d21c2554426e8197124e009204bc16d0221009639981952ab6025ca508025100a20e43f883250285035e8ee8b528027157c0ff88c528fe53f43b78f87002600340a486c502b208f2069d1dd14c1029639e8692812712dc9fe40418b2a01042df405f804605ba024c15111a1004600480110339008e997816f0092008c3d7805f076a488c3f586cf07f24d0c0d9405f814a008c1da955713f21e1402f88e11fea52f40698b811772024c0b891370ebe0d6c7aa8b2081a702944fc878500be237c32280d3207e2c8406b8b3716fa05c4935875f1eaa2e4a06bc9f90f0a237c32280d3207e2c84052805f11c23fd402485b9096e2c640cb835b029a035c9248e3681af034c4fc80230f5e1e1446f8645207e2c840e0818081a7008c1da9557164d029601183b52aae27e43c2805f11c23fd446788dd038252f43d780490b52269c4d990971cca065c271835b0bde266c0a980a50dc206146288de709260632052c9b127863d744d54093977249ac5cb40618a421dc479e405fa8de008e04983ad014a0e540e087a9071651c41c689f90b6e008c06981ab0b4a011c3e8402393f21e1447088cf075a070405283950f520e34011806100be2c9c8ab8e6480bf0e54947805e80c3024c58c405f872a3fbc08a402383c627e43c288e910520eb40e080a5072a1ea41c68093009216dc0e88125004604740b8878511d220a44708ff50a8a055489b819517662eec582806100be12dc05c8e5501ae2432011c3ad072a07043d4838b1fde008c59081630662055457891932739049604983ad014a0e540e087a907162cdc58084b71caa03247358331254a320208ac1250f99024e1d880a513f2024c0e083950f52413c1c680a9027e034e6c795310e5e169408a4093876202941ca81c10f520e2c196838d209e02a406481e313f2061c06980ab027e0a6c0498b2122ae245a049c5a50d42024c2f4413f93f204fc2db80ad11060a746da920f0f99034e59280d3155104fe0c383b10ede44441a68b21072a245c872872f23461f343c790090036156c6c4405580aa3bdc97e91c281a7018c17a8e5c814b2ca459581e3014a034c37089f90f0a23847fa88cf11be191446e8fbb110a1514593875d207e43fc590813f24ee2c640b492290f0e46640b8926b03360c4c2f7861326b218fc11488f3067e20e46c1413f8f0a23747dd90ff21da070446f8fa303a2001c19983a7111616547b681dd0d9a2c7a069c1e3014a0eb44fc878511c23fd42ca8b27164a41dc04c8aa915e20c141c983d8814b27e43c288e11fea237c7d180a501a604fc0b4cb1903362aa209fd4eb22b5034e1d685b7030e05a482740a5827e0eb44fc8595164a12dc04c8af10726034c58c80a5251a2aa2069c3930aa213941d681c10b6e061c3b7834d03b6034c31581de827f27e45908163164a02645788393027d078e024899082d31dbc248834d164201540b4891683bf566c15c41b3841e407c28941698e5e05a20c0c4e50aa905a68ad92fd0f1d02de069834c809305bc0d980b7076a555c8e089f903f20604a5e87af0b6e07047f48e6729aa3e2c0c2852302d214a40248b2102c6245c0aa91c91a360cdc8f340498b463a3c024924c836706cc05bc16f0fe605bc0fc859503820eb4a6a81ed0192077c592878511ba032459580b7163d07869c4823b09ca05620efca051416280435e84ab2831077639b873108a9010646f8fa30081075e46f941081af165406b40a78b26029a070c55d01c1073e139879e83931da437e41bb806e443a0a7c14f032d06962f18510833b07240af4191849632a20c7c4790531063612b8dfc82f7361c98c41598eda123209ecc7118e504ae3c288e11fea22ac46788df0c8a23742a285a9096218d4808818d022104966438b20823b02b46da8b2082330cdc6f44115922e2c82089cf9b02d50446270815509ba233420a819480870554021410f82f607bc865410d81220b9c6494101800e2a4207ecaed0186261a07dc23b180d03de6ed8d012256435207acd011c4e376a079c31307bd03c66fa8ce3220503be499850b127903960038bea81c71cbc17840df962e02644ec40dd82f2480206ac5930ead034e27285510e4502662cd809881a31a54174934c8187166c700941081770f546d540a7917a504200bc0171b4d027e5518a8527862a6204ec54f07e102668f188df107a3e8c89840958e72)) (q (ReplayFast.packedGroup 6 0x29920cbc1dd032e07741ec839d02e653c4104805d0aa61394477854311c2233c0d0820d167a29746218b3a834301742a984e5189238549c48de3180e465412a8cab1c4a068c0d08605248e467a106c3592132314c12893891bcd06160c28b3683bb0ebc3d787ef03ba3e443b88387056e54520eec3af0f5e1fbca78820903ba010459141dda8360ebc2a9800d03ba27c2105c2471935081665881fb9cf602420f8c3ad26d107be6ec8e3904be32ea0b0c16107b507b601b83da83d70d6450341e981220b9c3358cae83cf495450541e596d20e9453141e397962a0c1a88bc883bf2cd42428a62824b157c092878f0f221f248a241dd8e6a42f20edcd4b07c1075e1d2899283ab387400f8de9048a09443df8dd083a7012c4b841c197fa2f3c5238f5117f506e659b875d216506ce4ce82f516c506ae0aa853f20fe20bc75a89a51cbe264a0ced02b2239066e7de88ee832f13ac531417394ce05cc5b841518a8605420c6c05d175904de02e8ae2801b154c0068136830b0bd44c9400d9dde4e549b584ff001a4a9482041378aa63bbc3a08503208205741128e5682130e4c02e80390b7204dc1ed81450b4604240c94145813a05fc05b876f0e9a160c1a68de1057104de02e8393007216e42a983db026e168c02e41379fca04260d1801e819705fc2da87770e46356a064c09d016e1dbc2ba85810b061e4c1a6838d2b624c1201cc39300720c349b28174813b0cb49c3403982ea00e41c983af251900e60ba839300720ebc2dc805f29e500e61c98175075e3e4c3d7805d06160f5c065809d03d200e4006803301920b6417187ed053614849a1902b208250d204ec3af0f5e1fbc7c9805d0b2a027409b81450e5e04244f88ac7246a2aea084c1090dba2aa209bc595028a1ebc3f78595247a23844678ff5031a27c455440cb82ea0e4c1d7830b07ae3e4c3d793d11e0a0cac0c280c98d7205340f4802d007200cc171868f252a03240dc916713ea20f40eb40c98b2a48f403880cb26ae238c064935b122604dc25186fb04ca2aa20c2c05d02ea3e4c4fc8595247a23844678ff5248e06120cacabf158e2ecc31c8b94831b3bbc281854f030b2c9c55490a7163905d60c285b900be05d41048393174d05d60ba8185836e05442a28a0d1fe2287a0bac30b06a902de3b780b682e72ce44648b7281bf037c5fc409d8cd642f42ee809c82d306dc2ca92f716e6504446e8eb502b3433459e415791922cba0a2c9ef140e27ec9448a04813b42f47a5809c828715140b68803247904ae30e87ec819b0d8c6a740cb8a8a05b47fb923c816707fc82140a5836e16543cd9463018a0354499893d0a1a3ad47ed947b03a9025e41e83530301024e2a8814480bb01040b3801280930d6471a401380261abc0204013964a2cac0098b210a7216542df80410092047446e8097072a1ea48378eb50eba44f44fc8b1f0a7216542df88df0c8a2384467805d15e23c743978f790efe164458e863107c6157421f405d8b4e12dc2ca85bf11c6244c47088cf0172024c02e80c90c6a3a0458e404980922c9a02ec77f26aa1bfa024c04902ce0102024c143023a0104357801301da2c8429c8151075647343b7817f21360d3402e91b280832ca40098041023a01241d787af0fd61ae43678509163d012659085390b2a004c2df88df107a047422081b70082050c0248b2b0a7216542df88df02562c9a024c5390b7e23747dd8eb529f601249cc839d1f924c9c5c140499602469c5834041965204740208049164a2c8400984b71f261d4c29c85950b7e237c41e844111c6244c47088cf028655a45938af11f3e05340528b1902ee056486f943d163902961c98f93164e0ebc9e887771b5e4cdc35c86d30da23c0c3598aa91dc2087405f91ee8093010459085390b2a16fc46f811d11c2233c7d188dd1f7605445928049164e1ce43db8b2a8093050c1d58013164206dc0bf847f0a7216542df88e111be3e8c41e88dd1f763ad427085a916561e6c993844f0166032406680cb03a6128445a87650ec2459c052814d009231fc3488eac816714e42ca85bf11ba06dc2d484e10f3615cc25b88df107a055c7dd90df0a2e05d40b991170cf205a405987fc82d314e44868c1d029a54ea020cb210a72165400985bf023a06dc46e81691f262c7c89f8041164d05a658f8b2505d62caa08cce33023252ba0acc75f1ebd050e59085390026047473089f9012f23847fa88df107a237475a81b702aa05b487095272aa101762af83ab0ede47340bf909b0ada53bc182834d0c464bf43338dbb1d21004e0098990804b0eac1ef4013804a059c590811d0a72004c02e81ff012e1dec40c409782862c9c7c98b2a80bb059c73088e11fea01743bd8097226e27e204bca0d23ce245a02ec05d1efe286a02ece6111be20f47c9818d22cd004e0128167062e2c8408e8e6111be20f40db8595207a0eac009805d03fe05fc1be83db22ce07340a680b122aa45846698341198e2bf40958b0680bb01746d890fd1779017673088e11fea237c32288dd0a7216a43ae805d246640fc26e8363012e0f8c91f8ac880bb04ac50e401380262c9a012c05d1642047429c80250d5e0542012c159164205a40c28025029a455402e8b211cc223844678539164a2c648de8aa8830b0564593402580ba0564590811d1cc223847fa85390b2a) (ReplayFast.packedGroup 6 0x275a066c0b3016f164c2b8879b01fa037c06189d701a2274a059c0d51f1215045f6809913a1025e0ff934681274c1c1a5404f801a2bc43b7804f1ec21cbca3780931656473c3cd9463127a3f6c3c282cd01a9024e1d5876f1ec200342a88d692506322c0bf8d35069a32340ff80b7047a3184616800306de4c72027c023001a013c04b8af10126025c02780cc812f013c53c800d14b2025c3978651109d013ea1c800d01a6013c57c83ab01661cbc63f814d22ce20f446f8fe328fa15045a740b38ede033c07788df107a1a1c220814d0166275a067c79b078203544cf854123ba2d3a027c04f018b0034578404f8756164c04c8695009e213ca39872f18fe05348b3883d11be16ec06b89a4809f02641d5876f02fe0d342a884e50b2624f47ed88430b764d148b384ab029a410c0d781ff009e031411980ce81a729940068a572872164c04c869501a616ec46f8fa328e629aa069c0d312c503be0bf947d268a15045f791dd0806225c4eb40e382ba4f4a067c099075605fc6b28593127a3f6c42185bb268a459c255814d208607fc06285b3076d031692389ca812f0eac2074093836e50e42c980930f0a237c5db883d1f46072c07188fa812706dc1d594390b2616a4522879b0b46024c39783c111f6031406a895b126602c428385410ae6025c51a40cd836e1a541d585930b46024c39787b9127a3f6c42187850b76072c9378a10812f112c708400daac6003203fd24d249e060c1a44069980e4c046f7400d8726003201cc5a30e81003600690af0072050459481db007200340ff809680733e4c01c405ba2962cd201cc00d06160f641f081ff00d20e7403f80392102016c53e4069801a0c2c0344039943a00e44ef40c99e8206ea052c5531dde499c9b58740801b558c00640919bce328c12f8db281132ef45c08c3914f900360068b2880d30e4c9b2404980822eba006c00d060a012401b936500d101e6a6c879480c731ac63184ed1831015e0ad814a8093018c006830500ae01e4064804880f3017c0248393001a0224992820900ba154432e87950a56322c1c981c9003e01e41db408980920034044805f1f26024406680a502ea29fa066c59b0f36263408e40a580be017405288dd1d6a29ac0db8158814b478c498934517de128c1f680871d75024602f805d0b3626943cd80ef11f626343978fe30121025e0ba8a5a812325ac4b391c712d10226024805d0aa2017c7c983930b360034182839d07ae0824048821b0112033408e81b711922cdc8f182eb012e0292044cf9300be01742a889a516de29ac59e91e3096e06dc0bb88df2b6e437441e80cf0111024602f85510b364a44048879b019a04740db88c902ae2cdc2a0893105d6035404bc8df2b6e025c59840cd83ae258a048c4792522017c2a8859b134a2dbc5358b3d16a6478c0db81772b6e237c483883d01132d748b38181029a459478c404980c6012202dca7b21da29fa024c39300920034182805707b201fc1ce816914b50126591800d060a017402f8393295601241d782090aa613943d785b50112087410d8091019a03e40e1936d00f205f4144805b021214d2048c55309ca0464048864f01f104662da81c326da1294084c77120560a6c1c340f9871a0a6c2da902b0fda03e43148627034e0a2207cc38d07160ae4749832f26da05f49c540cd8b6a4e943318533025502461c6829b071616d42f4902b065e12949b640898f5e16d42d1808901220a0c932828a8123154c272917d2b624e940cf8fe48113021c7f1828b1da21e2c2524063801a0c141aa40578726472a006c00d15510156266805680930e4ca0d400d8726003402485b9068e0502024d4f1001a07f410180631f260224186804900aa545c59b8b3b167a29740db82eb15f62cc2044c55723a2015404482f5030a29945b788c916d902262d88e15188e4e248ca81fb1955018ea78800d03fa080c044830d0122012402a8063019a2cdc59e815116720d8c31b8d45196238e4590939119310336031820306ae081202ac05513450246a78800d01120c340fe82031f2214843ba8091019a2ce44c98b371f221d6c8598a5c819b080c0b88357019a018c10240cd9346267c4d08637204638e4590859d040102464fd81eb140e281431b8e7b03d102260fe820326ca012408481450232018c0668cb1012202249cd84d71a2203e471b414592c605140d581739e822c820a2c36306ae26e2084c20303fa01240a289a303820544745810882a32f340dc8a84828b080c0fe804900aa018c08c818505ea2dac532856916dd04660848b3906c63852084c3571c2901564c9896311922692024ca0903ce27ea006c049001a04242db83b1030e02dc3b7834d2a0201548274109801a53c40f880230366008c4ce810900c62cd41ab8cb126020462006c049001a0514a1c8140828b00340248b6701933e4c0ef400d809253c4104855f00ba00340bf83ab028a0322006d4f10092082402e855f02a20c341e9800d2a2a4c040004151981207840ea4049809205440118b6482a30124a7891790213008c0fa8a0280930124084814080930124a788151061a08246ad93db25e20002084c04914b60eac0848b2882a346bc02440cb8aa61394065404983ba53c40cb83d302a206fc0f181e5009105460cb830d03ba05cc0d0815114b906862ca928902a2))) (q (q (ReplayFast.packedGroup 6 0x1ee3bc817f09ca154c03b834b069a08cc2d88c2300f62a94ac382810c96193c040898b09be319203dc379184901de630862a80ab1ad42d280550b021f4202ac01f09ca154c0bf87790a6a103435a805505c60b6c05182ed002901562d280a500aa05fc27285530ef214d420682ed017d01562a9817f09ca18ac3bc834b01561ad41bc82de803f16940bf801e80a74c7461640318e9635ea011d317043e49d47ca80350061005e011801702ce0442027caa90cd606540f74031854a04d48c286ad027a0ac46c8402da4ea033200bc01702ce008e0008b28802f0eac011805f0b72005ca79402380020e54594401f8aa6038a00bc05d002e16941d5817f1aca007c055869f18ed007e006839507560c741ec4017801a000457e811516da06dc2ca940b1345000ea1685ff2655000600087b50081000606280230002007c189800d0b72000c0168209002e00c480084d528421c7c32a919a806340049b891ff005e13542d184752376113c0754017800616e401682090756007c0008313001a01dc8d0801701de04a4093871b0f9e19547ac84490182425478c832b0721005e2dc8209006203c41ba836f068a08d400b403180ee0484060828b05023c64311801789ca168c353869d2496112400b4003801a032c01683ab003e05fc0558d650aa651fc0008313009e13943da800d234200c407780b100064e342d1847929323c640a681a30d9a071c145883d0caa237c27788ef182a009c4d040318f6a01fa016c3ab003e03cc000402583fe009200fc001003e00340169001043e49d401a9420805b007c000831707560f64029801f03fe000418b83ab28de013c3da800d09aa00c4016871b15961ae40cd8ac680631394018851d0a42148c9be836b06820dcc04c40318d3a1a9c2d184d5006202f4060846f1dc624dc7ee8d65069245ec3c58c8480631a7435385a309aa03c41b7808d068a1c748c286231e4646ec33483490062491c0c1815e80a7007c1d5936f0001007e027800107561ed42dc85a300a608240bf81931aca068c03d805507aa007a02ac5a30756064c0a6817f1aca11e4052800d00aa01fc07780b1018e43d422984a30f9e512c239407f82fe35942a9924b24a61de401c834101a611bc98a405588f2015466b8f4f1b6d01562a9817f09ca492c9298779046600e41a68d0d08de303a029c5a3009e00041d587b5001a014c02a85230a6614c403f937b013a3cf492990f922160a746b740558f6a013c0008053075600346b280cf248e3f8c87c925322160152067c0010f6a013c029810c819b0b4c3f240538b460eac272800d02fe154c1e190271aca014c03dc07b24a63f8a029c3ab02fe35948b681ad001a54849af94cb0a561de41a2910b249635bc1c2838300a500060118000813349d479380f0805b0f7c07781211bdd0006006800115e1005e1968d65072214b44094001813200043da83ab005a013c066801726fa0cac0679375001a40046f28640819f0eac3da801726fa0cac291852106220f641d58ee106220d0484a80f0802f0eac0068017200202dc2bd857d019e140c87c8de51cb605249e240cfa6f64dd490291f90721005e00683ab002e0c4403b80ef02420a2c14086230b46425439a844d1fba060c6b28750819b026400083ab079502de8008f3680030314a378000802f168c05b4001802e0eac04c8593001a16e400083d9019a1484291853708fa0d049f988df107a3e8c067821f0ee60882067c0f1016204840e68def0ae206dca2d8a50800304b400040cd801a14c43da804f005a0eac00b80990b4602dc07780b10242030405e8def126e2b2c6b28f3d029a071c41e884511be24fc3c2816b13e502de083942d24a650d4927924d0bd211240e18683072102361b7808d0689005e04c804f001a005c2a780d0802f1ed406884cf1fc645dc60f84e50b460fbc02c858f015a005a059c5a328690266062804f164e26440618099036e29e2016c04f001a154c059802d03fe4774a3f866b1ae900b600680cb005a16e4066808723be02dc000c3d5000102de01680cd010e05fc3da83ab1aca013c05b40cd801a02cc0168aa5019a0c746f781a3248d0336006831d004900b600680cb01660eac2dc804f0f6a03342a980cf005a0f5400081a302fe3594a4c402d8aa602cc02787b5019a033c0bf83ab015600b2067c3ab066645b401283db1aaa09fc1398da5068a358c2f9836f032235ca066c55302fe1394006866b0a622a945538dd91c72319c0f782471e9a37aa05bc28b0cb21d447f140b38aa6013c05b947f01664f3ca37814d001a49b434388df11de037ca31893d1086459c73a896c816751bc00680b30197168c08240b3801a013c2a980b728fe02cc39787b50b72032c06683d5000238cc13f9513164d03361d5817f0156154c016c2ed1aca168ca4c8329005a0a2a065d16d004a09fca0b8b26816702cc2b8879b01be033ca0840b7809e02dc0ff91dd01a102de02787b501960eac176817f1aca00342a980b70e5e45ec3a8935d24a6180430680cd063a00940778003293208f4016901d069902de2a9800d05e63f8c05b403d9c9200f46e840ef81ee0f6206bcd551b4e0acc66a40b7801a02dc068866b032a376471c8e4707aa38941578259014e2b1a069c34906820dcc0da80f081a319ac0ca8da4819f237c0618fa3109e) (ReplayFast.packedGroup 6 0x2bc4016803480470c5c12181ff001a2bc40248023009200e418b8243001a013c61980a31eb200ec14e404f862e00345878af080930c5c0ff836907bd00ee664924480730c5c0ff8243024a157c64580fa8067090c1d5806880530204006878115e1007ea13816a8023003c006810715e20044883860724a6563ca0f85510cfa19fc34185a3034a03c423790b9292e4c7c23784690cfe0034193801f1c9e4b349a04011801e0034019803908d22c94008836d1fc21a0c6f88e050dda3822008c03908de11a40198029001e0034a168b251ca60044341803b0d6d00466fb8db91c0638140088e06807711bc22f847106ea0ddc90d94351642013c0318e510b1e412c2da86d4807300a4007800d15e200dc078868306ea0ddc7f086b70f1e182459280390b462c840248095031900e601c803b00a638546238e211c4a163c00884591c45014e1568c1119fe163c37a845919f900ee6158dc11bb2163c37a84591bad00e66168c13055a3122019c029001a2bc4007828d01e211bc238942d006e00ec01984e9009e3f8c01c8fdd10c6057c28e85212762464c1938f9107be374c0fc8121051637bc046404f89d2003478b8163232600940ff83df064e4bac03d8c05270900ee0068af1051a03c4a6e8b21193e0a846ee8dd509da34ba014c00f001a041c57890011e0e47fc16a809b1642327c01482a31a0a330467d40299c1634cc2768e02802317f40148261083248bca61400f801e0034083941f079e02ec01b805d02822e8caab8bac801f003408385a30022003c9b9809b0d6e4004341803a801f00442d184e5001a2bc416a800f009e014c28e854f09ee154c2a88ff907aa31e464980bb282e3aba029d43500b21adc3418052809f0b54008837500770f54006808715e1003e16a80110b460f540068af1009e182427a803b0d6e1a0c0298059028e003c0e28014809f0c4400885a3079e0f54006942d020e003c027809d047a047c23a857f0b12162c02c839108fa395a049c4e5285a041c303925309ee02640de404f86220b5400885a3079e0f54006942d006e003c91b823d009e181c049958f0d0211d40988091011a365a027c3d5001e0c444318fe300724a74027409d8d060dd41bb80ad21d24de204dc5a3265a494c2824011a3fe11bc2d1800d020e00449298fe30a0a00e401990f9018e0c44091804e802311bc2d184e507aa0034a168107003645244758c1f0066168c0f98e4f0142004204cc52b1a7d0246048953d04a6082a03bc3cf001a01dc5784093875e555c9bd819c811b2aac00b8ab2810f35cc6aa82a719a9020616d8db715e101fe0a981cd016a053a01ad275043e00d402a407b83fe003418891550102003c03d8ed126ce3962007c00f002101ee1449477050101de1e9800480af0034578805707aa035a02bc00d01ee2bc202ac2a505be2bc2018c2e125022bc200fc4511dd211ca00cc0310032101402a85e50bc6007c6a48057046a021c327828680af0c6c3248056803f007c02a801909ca154c0bf90c30b020bb401880770b0610143bc85e50bba16941cb807b0686489c9758c530c5e193c9758c69014a0c84616808318062ac203bc4050ef205fc055834d046e188c02b839726d9015e18c80e1063500c60bf801900aa00348ee83ab0156063c18e4019811a01fc02b80770b4a00c4052801900aa1de400f817f0aa613943d482ed01260de419086ab244e0b8429a80a11dbd024e3d4877926da103429a92270641023602a80770062006418c407f80ee00c400c82dd00a9015e03b8031003201543bc85e50bba007c0bf855309ca0d2c31585830632015c03dc39701360e3a03bc031003201543bc85e5003e05fc2a9807b07a601dc8b6809322e901ee00b92850b4a00c405280190aa613940bf8779003e0d34315862326be3004559407787a654348ba403180aa1de42f2817f046a02ac1a5803107a65434821403180621694aa0403180621de40bf823506960d9c055403180aa006418f864b0ef205fc11a834b01560de412180310d5201dc2c08fb880ef154c27285350c4e16942a984ff063e352438a84632502001c76b403180aa006418f82351a92192c14381a31b29006602a877902fe154c27280ed00620c1c11a80ab010245446a4834b0266046c1438379240218746328c69182a303400c8c3a806305fc2a984e504661de42f2803100ee411494281ff002e059c821807b069654341a6407b8db618ac62c82f716c501de01885a524be01dc02a86b5063501de01886a90b4a497a018c39502fe00c43118076806300c4314807a806301fc176803080ff01fc02a914d025a410a03fc17f02b601fc018c0310ef21694052817f00aa007c2a984e50b0e14d43178237002a02343e582cf0d520c6a046c5830afe1f1c6008131039e045c38a9003015d00c63bc817f00aa154c27280310f8e023429a8c1f18d204cc38a8ab0811b05fc03fc62d00ed00c6018817f0ef2007c2a9850102b602642d284e50a6a103400a84531abe3c643e1405580aa1de40bf85530b4a139403f862b0c5208d431180a5188a02343c9809998a631b4ab08c66811b1f1c38b938480ff015403dc17f00ef1de41a68367069501563bc801f02fe154c27280551a9201dc1a6834b00f6480429a9587081a0de42a985a509ca48246db846f0e8213fc3e0815b2015)) (q (ReplayFast.packedGroup 6 0x40ec0b940298b3e404a013c029000e009a014c00d0022167c8e884d1019200dca3094b9115a40a4047896112be257429b89570b2e1ce43cd875d1246036431d839d2342253a013c00d13fa4aa407f400d801a05bc00dc1fd23d10036076859f09a200342278e7b004e03144568c990a3e3a5c9a8801a804f03b401c401b80364562006c0c9001a009c07680e70b3e13445ad90291a2e12a45a8402781da1d3a006c0ed0b3e474426880371932171c73d8559007600340138b210b2e281c0148a9702aa0142014c02701da039c0328189153602e40b6806e801b03b401d859f09a2171c2ac8e7b01ce00440068029011e1ce468b803d0952019a01eca3d0782279a01dc59f09a2171c2ac91e9018a081a006c4d1193200345904029a79a2772006c7390019004645684d1002214842cf8f91224600a201cc8ad0ab2081c8f440118192167c45685210ab2432480984d11932001c5908033002228bc54793f10bad00464fe8739207e341c46580110faa44da019d1d1000e167c8648b468053171ca4685cc802701ac40f8eb520de4492008d03d150100360aa89391d0e39d2002c0371646001c58d805f14b601740028f93072a004c00880031436287400694108023031402f8a5b000a16d43d7805d00520ebc2d180111f22367c29086a70066015a008c0c500be296c00285b50f5e017401483950022168c062803700ae342c019854f08f500a60db8595016200a40e685372705004e02f8a5b00ba00141ca8785001b237c41e9167029a0ebc7c985a300c24472002c05f14b6005c1ca80390006004c2a2800d17022e0c3cd800527e603545bf88df0e5e20f41789166801b005c06283950072000c009805f14b601742ca81b700762ef43c288df107a3e8c8b381cd001a05340588bbb0b4651b42a880330e5e4ee402b403b80be296c00b83950072000c61c8012807300d402f8a5b072a06dc01c89b71fe226d201cc05f14b606dc2ca80c50172073441d8eb51cbe2caa01ac0171631003e062816e800b150c3bd87d70eba001458d80390f364fcc87680a711ba238447483a30d1e3eec467889913be0e7c88b9349079a1ae431886eb05ca1c5c5924005818a1f5c2a18017001e00d402e879b01aa1cbc002803b14da25947f1926b14e100eea0888df107a47c422089a6807329f45de8a1d274e2ee201ac089143900ce14f80b6805b0a7c0234029853e06d2012c29f1105008e14f950e803f0a7c9b8401b853e45ca00cc29f0639005616c8af0802728745068a1f00be4952006c05f000b150c0028003001a005c007c8c713bd0036002800d15e2005c007879b0f0a066c05388e10d721a3c34a88cf164a0c5c26a87190c62425c58c400f802e00149cb88ef11c23fd446788dd0082150c3ae85ad0f061e1c3978fe3001e2a64542809f0926138c26a84211899003e02088ef11c2233c2a1875d0f061cbc7f187871fea22ac2d188dd0b2a16b461c816d028641fc5e18421082e3f3c46693a1166d00165ba946116d2000c50f813f002e164c0068af102da48f446e88df11c2221441e88cf1fea01c40db916700fe2e0a001c0010622009403d400183fe36541ca81ff000a008c0b080030032008c007927b1afe07fc2a988c5000a043c00980010032000c0068af1007e2ae400a801b297e294200dc59b003d005652688c91599004e5728ae915de294c00b81b7159e3c64521834f0d7a1e640c08ade801f00140ff81ed0032004c0074005a5520eac1ce80230032000c0068af1000a006c0098ae115ca044c02d4005801a07fc0018019004613942a988c51afe3c6400280b30b4600a455881bc800b35fc0ff8553118a00540068af1000a0f3c06d80f48053168c23c81ff0aa6231400c800d01b63c64014805925d6306a014c019001a2bc4002941d079e0da436d8044804700647c981ff1f2214cc81b80d08033000c0b393e500320104561401b80822b9a00cc1ff01b607fc09d807509aa0c5c09c8479001a2bc400a8cc701520afc476401583fe00341e14005800a0e62007c0031565001618881ff001a0f0c00281230352003c2a9815b22da005478c80a300521caa007c1ff024606a4954814d0622000c590816502f206c42af8137165243f4561400583fe0034578831107860762001c0030046090c0ff800d078600d2001c02d0246003c12181ff001a2bc400181d91d9200ca001c0230486020c001866b005a07fc0068425000a50b49818c8e800b001401684250046090c04180030cd604c40ff800f07b601f403a8123001a169c8ac85770e8e1a7c00c82391842011c03b4005805a10940ff800f0246003457880ad0009000e011802d001e020c03e81310072006c2af8123001a00ec001932b0b4e0ea48ac81f70b0a15fc06e902e8077008c016800f010604c401c855f03fe048c121800d0f1e1e548b084fb00764a8c2d180e9012500ee3c7909b0abe1e548b08c910a56149c00d807d010600ec2bc858b015a0e3c039403b8f1e020c2af879522c213ec00d86f900f100e60068409024600f4578400f83fe008c00682430786003c01ac243012205ec0f7803504c2098c6584035a0e63722007c02d004600d41ca800e806b00b4091800d03fe090c1e180568067048c824402d84860034669802500d1008e04b8023062e00cc492402380460c5c12181ff001a) (q (ReplayFast.packedGroup 4 0x5bc0008b230b3e16c405c80ed000a4a143d487d11cf627e40128c33005a2c74032804d17fd000e0b78001823a000c00e80008007000c5938f931656005400d8990802b2c940018b271f262cac25b8017163216545f84003964a000c0138b2a8007031400b8b19036e1654477817711ba237c47094ad110a20f47d188cf1fea1abc594945b018641ac0e68991016a0084001814f13f1000659381d1018a16e40028029165606dc02e83e916520ebc0618015132200048c34029964e009e8f88034803b3e4c5958005002e2c6402e88c910fe2ca200dc00313f2005c61c8b18802b00148d0401199ea0052006c007004e062c006859f23a2134401b802900222714814808f003625b42eb806d073a00748d089828023134401380110066010c04740338052003406489b48053167c86480c9000e2d240198011004e3d040218b208023001c00680110b3e474401c802913b243245f44039801a00442cf80c913b643240724029800e009c008859f005200e48648ad90b360d8c01d8a911d3e3af45ec8199164100ee1b1854b0b3e450c025814d1642491c2a684fd17b100e60148007004e003400884d11392261c047801b06c6074a014c007004e003400884d1006e00a44e4808f00360c4c39c88c312e100a601380110b3e43240148101036e) (ReplayFast.packedGroup 3 0x899100062c8c00394611635000600780050012000452d808502dd00060058b2505de001c58d8009000202c473d886b163a27e425a806502da042c0098823163e3fd49438d270a9a4b6a005c00d0013000c591400181da00140018b23001a002400c8001201a008c685826d0172022a000c003164600340b78b2505de00040028031017221ac73d89f9163a12d40328cf120e211840a68b0d25b500260018b230002001402a8011003e00bc004800b01da00ac9f58102800305bc0008b23002a0034592401585de05bc0008b2301720a3400a8b29056a21ac73d887313f22c74413812e802b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30198 : (runProg 6 (evenMask 217) (s30198,get4 s30198 0) p30198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h26 h30 h64 h78 h87 h90 h92 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4369 u23 23) u26 26) u87 87) u90 90)
  have u81 := (R (R (R (R Z4370 u23 23) u26 26) u87 87) u90 90)
  have u33 := (R (R (R (R Z4371 u23 23) u26 26) u87 87) u90 90)
  have u97 := (R (R (R (R Z4372 u23 23) u26 26) u87 87) u90 90)
  have u14 := (R (R (R (R (R Z5102 u23 23) u26 26) u78 78) u87 87) u90 90)
  have good : Claims4 f s30198 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3337,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z821,(R (R Z4972 u23 23) u87 87),Z821,Z821⟩,⟨(R u43 Z1792 43),Z5972,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2550 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z184,Z3557,Z184,Z184⟩,⟨(R Z1036 u92 92),Z5248,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2006,(R Z6764 u16 16),Z2006,Z2006⟩,(R u113 Z2713 113)⟩,⟨⟨Z372,Z3813,Z372,Z372⟩,⟨(R Z1226 u23 23),(R (R Z5431 u26 26) u90 90),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2204,(R (R Z7033 u64 64) u128 128),Z2204,Z2204⟩,Z2867⟩,⟨⟨(R u107 Z551 107),Z4795,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1507 93),(R (R Z5596 u26 26) u90 90),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2320 109),(R Z7348 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3074 u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3393,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z931 u81 81) u90 90),Z4997,(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1856,Z6296,Z1856,Z1856⟩,⟨(R u113 Z2604 113),(R (R Z7672 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3635,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1096,Z5306,Z1096,Z1096⟩,⟨Z2048,Z6801,Z2048,Z2048⟩,Z2769⟩,⟨⟨Z390,Z3858,Z390,Z390⟩,⟨(R Z1252 u87 87),(R (R (R (R Z5515 u23 23) u26 26) u87 87) u90 90),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u107 Z2229 107),(R (R Z7178 u16 16) u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2893⟩,⟨⟨Z596,(R (R Z4823 u23 23) u87 87),Z596,Z596⟩,⟨Z1579,(R (R Z5637 u26 26) u90 90),Z1579,Z1579⟩,⟨(R u109 Z2358 109),(R Z7388 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u45 Z3119 45)⟩⟩,⟨⟨⟨Z88,Z3455,Z88,Z88⟩,⟨(R (R Z988 u81 81) u87 87),Z5050,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1885,(R Z6456 u92 92),Z1885,Z1885⟩,⟨Z2652,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2652,Z2652⟩⟩,⟨⟨(R u102 Z286 102),Z3696,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1127,(R (R Z5345 u26 26) u90 90),Z1127,Z1127⟩,⟨(R u102 Z2079 102),(R (R Z6916 u64 64) u128 128),(R u102 Z2079 102),(R u102 Z2079 102)⟩,Z2804⟩,⟨⟨(R u1 Z414 1),Z3880,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1385,(R (R Z5544 u23 23) u87 87),Z1385,Z1385⟩,⟨(R u43 Z2247 43),(R (R Z7291 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z2972 u26 26)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4863,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1625,Z5670,Z1625,Z1625⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7433 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3189⟩⟩,⟨⟨⟨Z152,Z3500,Z152,Z152⟩,⟨Z1004,(R (R Z5226 u23 23) u87 87),Z1004,Z1004⟩,⟨(R u102 Z1981 102),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u102 Z1981 102),(R u102 Z1981 102)⟩,Z2674⟩,⟨⟨Z341,Z3760,Z341,Z341⟩,⟨Z1146,Z5408,Z1146,Z1146⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6962 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2840⟩,⟨⟨(R Z507 u78 78),Z4750,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1432,(R (R Z5576 u23 23) u87 87),Z1432,Z1432⟩,⟨(R u45 Z2299 45),(R Z7318 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u43 Z3011 43)⟩,⟨⟨Z755,Z4925,Z755,Z755⟩,⟨(R (R Z1677 u92 92) u128 128),Z5779,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2508 113),Z7507,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3353,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z825 u78 78),(R (R Z4977 u23 23) u87 87),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u107 Z1827 107),(R Z5996 u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2554 113),(R (R Z7631 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z188,Z3606,Z188,Z188⟩,⟨(R Z1040 u92 92),Z5268,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2021,(R (R Z6769 u16 16) u92 92),Z2021,Z2021⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z378 u16 16),Z3821,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1240,Z5449,Z1240,Z1240⟩,⟨(R u43 Z2212 43),(R Z7054 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2873⟩,⟨⟨(R u107 Z558 107),(R (R Z4799 u23 23) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1514 93),(R (R Z5611 u26 26) u90 90),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2325 109),(R (R Z7358 u16 16) u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3078 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3399,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z936,Z5014,Z936,Z936⟩,⟨Z1862,Z6332,Z1862,Z1862⟩,⟨(R u113 Z2614 113),(R (R Z7686 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3652,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1102,(R (R (R (R Z5327 u23 23) u26 26) u87 87) u90 90),Z1102,Z1102⟩,⟨Z2056,Z6824,Z2056,Z2056⟩,(R u102 Z2774 102)⟩,⟨⟨Z394,Z3862,Z394,Z394⟩,⟨(R (R (R Z1279 u17 17) u26 26) u29 29),(R (R (R (R Z5519 u23 23) u26 26) u87 87) u90 90),(R (R (R Z1279 u17 17) u26 26) u29 29),(R (R (R Z1279 u17 17) u26 26) u29 29)⟩,⟨(R u107 Z2234 107),(R Z7184 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z612 u92 92),(R (R Z4828 u26 26) u90 90),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R Z1598 u23 23) u29 29),(R (R Z5642 u26 26) u90 90),(R (R Z1598 u23 23) u29 29),(R (R Z1598 u23 23) u29 29)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3462,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z992,(R (R Z5194 u23 23) u87 87),Z992,Z992⟩,⟨Z1889,(R (R Z6492 u64 64) u128 128),Z1889,Z1889⟩,⟨Z2660,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨Z300,Z3713,Z300,Z300⟩,⟨Z1133,(R (R Z5350 u26 26) u90 90),Z1133,Z1133⟩,⟨Z2085,(R Z6920 u16 16),Z2085,Z2085⟩,Z2816⟩,⟨⟨(R u65 Z440 65),Z3884,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1409 u92 92),(R (R Z5549 u23 23) u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2251 43),(R Z7295 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z2983⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z4867,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5700,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2483,(R (R (R Z7452 u64 64) u92 92) u128 128),Z2483,Z2483⟩,Z3204⟩⟩,⟨⟨⟨Z161,Z3517,Z161,Z161⟩,⟨Z1008,(R (R Z5233 u23 23) u87 87),Z1008,Z1008⟩,⟨(R u102 Z1985 102),(R (R Z6708 u64 64) u128 128),(R u102 Z1985 102),(R u102 Z1985 102)⟩,Z2678⟩,⟨⟨(R Z351 u87 87),Z3764,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1214,Z5413,Z1214,Z1214⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6977,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2846⟩,⟨⟨Z512,Z4775,Z512,Z512⟩,⟨(R u93 Z1494 93),(R (R Z5580 u23 23) u87 87),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2307 45),(R (R Z7323 u16 16) u30 30),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u107 Z3028 107)⟩,⟨⟨Z772,Z4932,Z772,Z772⟩,⟨(R Z1755 u33 33),Z5787,(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z829 u78 78),(R (R Z4982 u26 26) u90 90),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1837,(R (R Z6098 u64 64) u128 128),Z1837,Z1837⟩,⟨(R u113 Z2558 113),(R Z7647 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z192,Z3615,Z192,Z192⟩,⟨(R (R (R Z1064 u17 17) u23 23) u29 29),Z5276,(R (R (R Z1064 u17 17) u23 23) u29 29),(R (R (R Z1064 u17 17) u23 23) u29 29)⟩,⟨Z2034,(R Z6777 u16 16),Z2034,Z2034⟩,Z2736⟩,⟨⟨Z382,Z3827,Z382,Z382⟩,⟨Z1244,Z5478,Z1244,Z1244⟩,⟨(R u43 Z2221 43),(R (R (R Z7136 u64 64) u92 92) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2882⟩,⟨⟨Z585,(R (R (R (R Z4813 u23 23) u26 26) u87 87) u90 90),Z585,Z585⟩,⟨(R u93 Z1518 93),(R (R Z5620 u26 26) u90 90),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2330 45),(R (R Z7366 u16 16) u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3433,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z960 u17 17),Z5022,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1869,Z6356,Z1869,Z1869⟩,⟨Z2628,(R (R Z7737 u30 30) u92 92),Z2628,Z2628⟩⟩,⟨⟨Z247,Z3660,Z247,Z247⟩,⟨Z1111,(R (R Z5333 u23 23) u87 87),Z1111,Z1111⟩,⟨Z2066,(R (R (R Z6847 u64 64) u92 92) u128 128),Z2066,Z2066⟩,Z2778⟩,⟨⟨Z398,Z3868,Z398,Z398⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R Z5525 u23 23) u87 87),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u107 Z2239 107),(R Z7218 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2947⟩,⟨⟨(R Z616 u92 92),(R (R Z4834 u26 26) u90 90),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1604,(R (R Z5646 u26 26) u90 90),Z1604,Z1604⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7406,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3467,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z996,Z5204,Z996,Z996⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R (R Z6565 u64 64) u92 92) u128 128),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2665,(R (R Z7831 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R Z321 u23 23),Z3719,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1137,Z5373,Z1137,Z1137⟩,⟨(R u102 Z2089 102),(R Z6927 u16 16),(R u102 Z2089 102),(R u102 Z2089 102)⟩,Z2827⟩,⟨⟨(R u14 Z466 14),(R (R Z4737 u23 23) u87 87),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1418,(R (R Z5557 u23 23) u87 87),Z1418,Z1418⟩,⟨(R u107 Z2271 107),(R Z7303 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z2994 u90 90)⟩,⟨⟨Z724,Z4873,Z724,Z724⟩,⟨Z1654,Z5756,Z1654,Z1654⟩,⟨(R u49 Z2490 49),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨Z166,Z3525,Z166,Z166⟩,⟨Z1019,(R (R Z5238 u26 26) u90 90),Z1019,Z1019⟩,⟨(R u102 Z1989 102),Z6717,(R u102 Z1989 102),(R u102 Z1989 102)⟩,(R u49 Z2682 49)⟩,⟨⟨Z356,Z3774,Z356,Z356⟩,⟨Z1218,(R (R (R (R Z5418 u23 23) u26 26) u87 87) u90 90),Z1218,Z1218⟩,⟨Z2177,(R Z7003 u30 30),Z2177,Z2177⟩,Z2853⟩,⟨⟨(R u43 Z522 43),Z4783,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u93 Z1498 93),(R (R Z5584 u23 23) u87 87),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2311 45),(R Z7330 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u107 Z3037 107)⟩,⟨⟨Z776,(R (R Z4939 u26 26) u90 90),Z776,Z776⟩,⟨Z1771,Z5849,Z1771,Z1771⟩,⟨(R u49 Z2525 49),(R (R Z7577 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3384,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z907 u17 17) u26 26),(R (R Z4987 u26 26) u90 90),(R (R Z907 u17 17) u26 26),(R (R Z907 u17 17) u26 26)⟩,⟨Z1849,(R (R Z6230 u64 64) u128 128),Z1849,Z1849⟩,⟨(R u49 Z2590 49),(R Z7655 u30 30),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3619,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1076 93),Z5283,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2043,Z6788,Z2043,Z2043⟩,(R Z2760 u38 38)⟩,⟨⟨Z386,Z3832,Z386,Z386⟩,⟨(R Z1248 u87 87),(R (R (R (R Z5509 u23 23) u26 26) u87 87) u90 90),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u43 Z2225 43),(R Z7173 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2889⟩,⟨⟨Z589,(R (R Z4819 u23 23) u87 87),Z589,Z589⟩,⟨Z1560,(R (R Z5624 u26 26) u90 90),Z1560,Z1560⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7379 u16 16),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3439,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z983 u81 81) u87 87),Z5028,(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1880,(R Z6416 u30 30),Z1880,Z1880⟩,⟨Z2647,(R (R (R Z7762 u64 64) u92 92) u128 128),Z2647,Z2647⟩⟩,⟨⟨(R u14 Z261 14),Z3683,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1123,(R (R Z5339 u23 23) u87 87),Z1123,Z1123⟩,⟨(R Z2072 u38 38),(R (R Z6873 u64 64) u128 128),(R Z2072 u38 38),(R Z2072 u38 38)⟩,Z2787⟩,⟨⟨Z403,Z3876,Z403,Z403⟩,⟨Z1374,(R (R Z5529 u23 23) u87 87),Z1374,Z1374⟩,⟨(R u43 Z2243 43),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2958⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4846,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R u93 Z1611 93),(R (R Z5650 u26 26) u90 90),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨Z2435,(R (R Z7422 u64 64) u128 128),Z2435,Z2435⟩,(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3493,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1000,(R (R Z5209 u26 26) u90 90),Z1000,Z1000⟩,⟨(R u102 Z1972 102),(R Z6592 u30 30),(R u102 Z1972 102),(R u102 Z1972 102)⟩,Z2670⟩,⟨⟨Z328,Z3735,Z328,Z328⟩,⟨Z1142,Z5381,Z1142,Z1142⟩,⟨Z2093,(R (R Z6945 u64 64) u128 128),Z2093,Z2093⟩,(R Z2836 u87 87)⟩,⟨⟨(R Z483 u26 26),Z4744,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1422,(R (R Z5569 u23 23) u87 87),Z1422,Z1422⟩,⟨(R u107 Z2275 107),(R Z7308 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z2998 u90 90)⟩,⟨⟨(R Z748 u16 16),Z4902,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1673 u92 92) u128 128),Z5760,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u49 Z2499 49),(R (R Z7482 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z175,Z3547,Z175,Z175⟩,⟨Z1027,(R (R Z5243 u26 26) u90 90),Z1027,Z1027⟩,⟨(R u102 Z1993 102),(R Z6732 u16 16),(R u102 Z1993 102),(R u102 Z1993 102)⟩,(R u49 Z2693 49)⟩,⟨⟨Z363,Z3799,Z363,Z363⟩,⟨(R Z1222 u23 23),(R (R Z5427 u23 23) u87 87),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2200,(R (R Z7015 u64 64) u128 128),Z2200,Z2200⟩,(R Z2862 u64 64)⟩,⟨⟨(R u107 Z542 107),Z4789,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1503 93),(R (R Z5589 u26 26) u90 90),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2315 109),(R Z7338 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u107 Z3045 107)⟩,⟨⟨Z811,(R (R (R (R Z4966 u23 23) u26 26) u87 87) u90 90),Z811,Z811⟩,⟨(R u102 Z1776 102),Z5870,(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u49 Z2529 49),(R Z7598 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3339,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z822,(R (R Z4974 u23 23) u87 87),Z822,Z822⟩,⟨(R u107 Z1815 107),Z5976,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2551 113),(R (R Z7617 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z185,Z3559,Z185,Z185⟩,⟨(R Z1037 u92 92),Z5253,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2017,(R Z6765 u16 16),Z2017,Z2017⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z374 u16 16),Z3816,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1227,(R (R Z5438 u26 26) u90 90),Z1227,Z1227⟩,⟨Z2205,(R (R Z7035 u64 64) u128 128),Z2205,Z2205⟩,Z2869⟩,⟨⟨(R u107 Z554 107),Z4796,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1509 93),(R (R Z5597 u26 26) u90 90),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2321 109),(R Z7349 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3075 u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3394,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z932 u81 81),Z4998,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1858,Z6304,Z1858,Z1858⟩,⟨(R u113 Z2605 113),(R (R Z7677 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3637,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1098,Z5308,Z1098,Z1098⟩,⟨Z2049,(R (R Z6805 u64 64) u128 128),Z2049,Z2049⟩,(R u102 Z2770 102)⟩,⟨⟨Z391,Z3859,Z391,Z391⟩,⟨Z1253,(R (R (R (R Z5516 u23 23) u26 26) u87 87) u90 90),Z1253,Z1253⟩,⟨(R u107 Z2230 107),(R (R Z7179 u16 16) u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u49 Z2902 49)⟩,⟨⟨Z602,(R (R Z4824 u23 23) u87 87),Z602,Z602⟩,⟨Z1582,(R (R Z5638 u26 26) u90 90),Z1582,Z1582⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z7390 u16 16),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3456,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z989,Z5052,Z989,Z989⟩,⟨Z1886,(R Z6460 u30 30),Z1886,Z1886⟩,⟨Z2653,(R Z7783 u30 30),Z2653,Z2653⟩⟩,⟨⟨(R u102 Z289 102),Z3707,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1128,(R (R Z5347 u26 26) u90 90),Z1128,Z1128⟩,⟨Z2081,(R Z6917 u16 16),Z2081,Z2081⟩,(R Z2809 u23 23)⟩,⟨⟨Z429,Z3881,Z429,Z429⟩,⟨Z1397,(R (R Z5546 u23 23) u87 87),Z1397,Z1397⟩,⟨(R u43 Z2248 43),(R (R Z7292 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2973⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4864,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1630,Z5678,Z1630,Z1630⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7444 u30 30) u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3193⟩⟩,⟨⟨⟨Z158,Z3501,Z158,Z158⟩,⟨Z1005,(R (R Z5230 u23 23) u87 87),Z1005,Z1005⟩,⟨(R u102 Z1982 102),(R (R Z6650 u64 64) u128 128),(R u102 Z1982 102),(R u102 Z1982 102)⟩,Z2675⟩,⟨⟨(R Z347 u87 87),Z3761,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1147,Z5409,Z1147,Z1147⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6970 u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2841⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z4770 u23 23) u87 87),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1433,(R (R Z5577 u23 23) u87 87),Z1433,Z1433⟩,⟨(R u45 Z2300 45),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u43 Z3015 43)⟩,⟨⟨Z758,Z4927,Z758,Z758⟩,⟨Z1731,Z5783,Z1731,Z1731⟩,⟨(R u113 Z2511 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z826 u78 78),(R (R Z4978 u23 23) u87 87),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u107 Z1828 107),Z6012,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2555 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z189,Z3612,Z189,Z189⟩,⟨(R Z1041 u92 92),Z5273,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2022,(R Z6773 u16 16),Z2022,Z2022⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z379 u16 16),Z3823,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1241,Z5474,Z1241,Z1241⟩,⟨(R u43 Z2213 43),(R Z7055 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2876⟩,⟨⟨Z565,Z4804,Z565,Z565⟩,⟨(R u93 Z1515 93),(R (R Z5612 u26 26) u90 90),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2326 109),(R (R Z7360 u16 16) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3080⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3403,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z957 u17 17) u23 23),Z5017,(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨Z1863,(R (R Z6346 u64 64) u128 128),Z1863,Z1863⟩,⟨(R u113 Z2616 113),(R (R Z7687 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3654,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1105,(R (R Z5328 u23 23) u87 87),Z1105,Z1105⟩,⟨Z2057,(R (R Z6828 u64 64) u128 128),Z2057,Z2057⟩,Z2775⟩,⟨⟨Z395,Z3863,Z395,Z395⟩,⟨(R u93 Z1292 93),(R (R (R (R Z5520 u23 23) u26 26) u87 87) u90 90),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u107 Z2236 107),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u113 Z2937 113)⟩,⟨⟨Z613,(R (R Z4829 u26 26) u90 90),Z613,Z613⟩,⟨(R u93 Z1599 93),(R (R Z5643 u26 26) u90 90),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3463,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z993,(R (R Z5195 u26 26) u90 90),Z993,Z993⟩,⟨Z1890,(R (R Z6536 u30 30) u92 92),Z1890,Z1890⟩,⟨Z2661,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨Z302,Z3715,Z302,Z302⟩,⟨Z1134,(R (R Z5351 u26 26) u90 90),Z1134,Z1134⟩,⟨(R u102 Z2086 102),(R (R Z6922 u16 16) u92 92),(R u102 Z2086 102),(R u102 Z2086 102)⟩,Z2818⟩,⟨⟨Z455,Z3885,Z455,Z455⟩,⟨(R Z1410 u92 92),(R (R Z5550 u23 23) u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2252 43),(R (R Z7297 u16 16) u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z2984⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z4869,(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5701,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2484 u128 128),(R Z7454 u30 30),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨Z162,Z3519,Z162,Z162⟩,⟨Z1009,(R (R Z5234 u23 23) u87 87),Z1009,Z1009⟩,⟨(R u102 Z1986 102),(R (R Z6710 u64 64) u128 128),(R u102 Z1986 102),(R u102 Z1986 102)⟩,Z2679⟩,⟨⟨(R Z352 u87 87),Z3765,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1215,Z5415,Z1215,Z1215⟩,⟨Z2155,(R (R Z6981 u64 64) u128 128),Z2155,Z2155⟩,Z2847⟩,⟨⟨(R u43 Z516 43),Z4780,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u93 Z1495 93),(R (R Z5581 u23 23) u87 87),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2308 45),(R Z7325 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u107 Z3031 107)⟩,⟨⟨Z773,Z4935,Z773,Z773⟩,⟨(R (R Z1756 u33 33) u38 38),Z5788,(R (R Z1756 u33 33) u38 38),(R (R Z1756 u33 33) u38 38)⟩,⟨Z2522,(R (R Z7560 u64 64) u128 128),Z2522,Z2522⟩,(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3375,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z904 u17 17) u26 26),(R (R Z4984 u26 26) u90 90),(R (R Z904 u17 17) u26 26),(R (R Z904 u17 17) u26 26)⟩,⟨Z1840,(R (R Z6100 u64 64) u128 128),Z1840,Z1840⟩,⟨(R u49 Z2576 49),(R Z7648 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z193,Z3616,Z193,Z193⟩,⟨(R (R Z1065 u17 17) u23 23),Z5278,(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨Z2035,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2035,Z2035⟩,Z2745⟩,⟨⟨Z383,Z3829,Z383,Z383⟩,⟨Z1245,Z5489,Z1245,Z1245⟩,⟨(R u43 Z2222 43),(R Z7139 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2885⟩,⟨⟨(R Z586 u16 16),(R (R Z4814 u23 23) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1547 93),(R (R Z5621 u26 26) u90 90),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 Z2332 45),(R (R Z7368 u16 16) u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3102 u92 92)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3434,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z970,Z5024,Z970,Z970⟩,⟨Z1875,(R Z6364 u92 92),Z1875,Z1875⟩,⟨Z2640,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z2640,Z2640⟩⟩,⟨⟨(R u14 Z249 14),Z3665,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1114,(R (R Z5335 u23 23) u87 87),Z1114,Z1114⟩,⟨Z2067,(R Z6850 u30 30),Z2067,Z2067⟩,(R u102 Z2779 102)⟩,⟨⟨Z399,Z3873,Z399,Z399⟩,⟨Z1360,(R (R Z5526 u23 23) u87 87),Z1360,Z1360⟩,⟨(R u107 Z2240 107),(R (R Z7226 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2949⟩,⟨⟨(R Z617 u92 92),(R (R Z4835 u26 26) u90 90),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1605,(R (R Z5647 u26 26) u90 90),Z1605,Z1605⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7410 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3488,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z997,Z5206,Z997,Z997⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2666,(R (R Z7836 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R Z323 u23 23),Z3721,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1138,Z5377,Z1138,Z1138⟩,⟨(R u102 Z2090 102),(R Z6928 u16 16),(R u102 Z2090 102),(R u102 Z2090 102)⟩,Z2830⟩,⟨⟨(R u14 Z470 14),(R (R Z4738 u26 26) u90 90),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1419,(R (R Z5558 u23 23) u87 87),Z1419,Z1419⟩,⟨(R u107 Z2272 107),(R Z7305 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z2995 u90 90)⟩,⟨⟨Z741,Z4875,Z741,Z741⟩,⟨Z1659,Z5757,Z1659,Z1659⟩,⟨(R u49 Z2491 49),(R (R Z7467 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3209⟩⟩,⟨⟨⟨Z167,Z3533,Z167,Z167⟩,⟨Z1021,(R (R Z5240 u26 26) u90 90),Z1021,Z1021⟩,⟨(R u102 Z1990 102),Z6719,(R u102 Z1990 102),(R u102 Z1990 102)⟩,(R u49 Z2686 49)⟩,⟨⟨Z357,Z3793,Z357,Z357⟩,⟨Z1219,(R (R Z5419 u23 23) u87 87),Z1219,Z1219⟩,⟨Z2178,(R Z7004 u30 30),Z2178,Z2178⟩,Z2856⟩,⟨⟨(R u43 Z525 43),(R (R Z4785 u23 23) u87 87),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u93 Z1499 93),(R (R Z5585 u23 23) u87 87),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2312 45),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u107 Z3041 107)⟩,⟨⟨Z808,Z4948,Z808,Z808⟩,⟨Z1772,Z5866,Z1772,Z1772⟩,⟨(R u49 Z2526 49),(R (R Z7588 u30 30) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3388,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z921,(R (R Z4988 u26 26) u90 90),Z921,Z921⟩,⟨Z1850,(R Z6284 u16 16),Z1850,Z1850⟩,⟨(R u49 Z2591 49),(R Z7656 u30 30),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3620,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1077 93),Z5295,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2044,(R (R Z6792 u64 64) u128 128),Z2044,Z2044⟩,Z2762⟩,⟨⟨Z387,Z3842,Z387,Z387⟩,⟨(R Z1249 u87 87),(R (R (R (R Z5511 u23 23) u26 26) u87 87) u90 90),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u107 Z2226 107),(R Z7174 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z2890 u128 128)⟩,⟨⟨(R Z590 u16 16),(R (R Z4820 u23 23) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1571 u78 78) u90 90),(R (R Z5634 u26 26) u90 90),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3451,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z984 u81 81) u87 87),Z5038,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1881,(R (R Z6448 u64 64) u128 128),Z1881,Z1881⟩,⟨Z2648,(R (R (R Z7767 u64 64) u92 92) u128 128),Z2648,Z2648⟩⟩,⟨⟨(R Z270 u38 38),Z3684,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1124,(R (R Z5340 u26 26) u90 90),Z1124,Z1124⟩,⟨(R u102 Z2076 102),(R (R Z6877 u64 64) u128 128),(R u102 Z2076 102),(R u102 Z2076 102)⟩,Z2792⟩,⟨⟨Z405,Z3877,Z405,Z405⟩,⟨Z1377,(R (R Z5530 u23 23) u87 87),Z1377,Z1377⟩,⟨(R u43 Z2244 43),(R Z7261 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2960⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4847,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u93 Z1614 93),(R (R Z5651 u26 26) u90 90),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R Z2456 u64 64),(R Z7424 u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3495,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1001,(R (R (R (R Z5222 u23 23) u26 26) u87 87) u90 90),Z1001,Z1001⟩,⟨(R u102 Z1973 102),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u102 Z1973 102),(R u102 Z1973 102)⟩,Z2671⟩,⟨⟨Z331,Z3756,Z331,Z331⟩,⟨Z1143,Z5388,Z1143,Z1143⟩,⟨Z2094,Z6947,Z2094,Z2094⟩,(R Z2837 u87 87)⟩,⟨⟨Z489,Z4747,Z489,Z489⟩,⟨Z1423,(R (R Z5570 u23 23) u87 87),Z1423,Z1423⟩,⟨(R u107 Z2276 107),(R (R Z7310 u16 16) u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z2999⟩,⟨⟨(R Z749 u16 16),Z4903,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5770,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7485 u64 64) u128 128),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z176,Z3550,Z176,Z176⟩,⟨Z1028,(R (R Z5244 u26 26) u90 90),Z1028,Z1028⟩,⟨(R u102 Z1994 102),(R Z6739 u30 30),(R u102 Z1994 102),(R u102 Z1994 102)⟩,(R u49 Z2694 49)⟩,⟨⟨Z365,Z3800,Z365,Z365⟩,⟨(R Z1223 u23 23),(R (R Z5428 u23 23) u87 87),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2201,(R (R Z7021 u64 64) u128 128),Z2201,Z2201⟩,(R Z2864 u64 64)⟩,⟨⟨(R u107 Z545 107),Z4790,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1504 93),(R (R Z5593 u26 26) u90 90),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2316 109),(R Z7339 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3052⟩,⟨⟨Z812,(R (R Z4967 u23 23) u87 87),Z812,Z812⟩,⟨(R Z1781 u97 97),Z5871,(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R u49 Z2530 49),(R Z7599 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3351,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z823,(R (R Z4975 u23 23) u87 87),Z823,Z823⟩,⟨(R u107 Z1818 107),Z5984,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2552 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z186,Z3572,Z186,Z186⟩,⟨Z1038,Z5256,Z1038,Z1038⟩,⟨Z2018,(R Z6766 u16 16),Z2018,Z2018⟩,(R u113 Z2718 113)⟩,⟨⟨(R Z375 u16 16),Z3817,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1238,(R (R Z5440 u26 26) u90 90),Z1238,Z1238⟩,⟨Z2206,(R (R Z7036 u64 64) u128 128),Z2206,Z2206⟩,Z2870⟩,⟨⟨(R u107 Z556 107),Z4797,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1510 93),(R (R Z5608 u26 26) u90 90),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2322 109),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3076⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3395,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z933 u81 81) u90 90),Z5000,(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1859,(R Z6312 u92 92),Z1859,Z1859⟩,⟨(R u113 Z2612 113),(R (R Z7681 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3639,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1099,(R (R Z5313 u23 23) u87 87),Z1099,Z1099⟩,⟨Z2054,(R Z6819 u92 92),Z2054,Z2054⟩,Z2771⟩,⟨⟨Z392,Z3860,Z392,Z392⟩,⟨(R (R (R Z1276 u17 17) u26 26) u29 29),(R (R (R (R Z5517 u23 23) u26 26) u87 87) u90 90),(R (R (R Z1276 u17 17) u26 26) u29 29),(R (R (R Z1276 u17 17) u26 26) u29 29)⟩,⟨(R u107 Z2232 107),(R Z7180 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u113 Z2921 113)⟩,⟨⟨Z606,(R (R Z4825 u23 23) u87 87),Z606,Z606⟩,⟨Z1591,(R (R Z5639 u26 26) u90 90),Z1591,Z1591⟩,⟨(R u109 Z2361 109),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3458,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z990,Z5053,Z990,Z990⟩,⟨Z1887,Z6476,Z1887,Z1887⟩,⟨Z2654,(R (R (R Z7786 u30 30) u64 64) u128 128),Z2654,Z2654⟩⟩,⟨⟨(R u102 Z292 102),Z3708,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1131,(R (R Z5348 u26 26) u90 90),Z1131,Z1131⟩,⟨Z2083,(R Z6918 u16 16),Z2083,Z2083⟩,(R Z2810 u23 23)⟩,⟨⟨(R u65 Z434 65),Z3882,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1407 u92 92),(R (R Z5547 u23 23) u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2249 43),(R Z7293 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z2975⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4865,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5691,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨Z2479,(R Z7448 u92 92),Z2479,Z2479⟩,Z3201⟩⟩,⟨⟨⟨Z159,Z3505,Z159,Z159⟩,⟨Z1006,(R (R Z5231 u23 23) u87 87),Z1006,Z1006⟩,⟨(R u102 Z1983 102),(R (R Z6672 u64 64) u128 128),(R u102 Z1983 102),(R u102 Z1983 102)⟩,Z2676⟩,⟨⟨(R Z349 u87 87),Z3762,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1201,Z5410,Z1201,Z1201⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6972 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2843⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4771 u26 26) u90 90),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R Z1439 u26 26),(R (R Z5578 u23 23) u87 87),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u45 Z2301 45),(R Z7320 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u43 Z3016 43)⟩,⟨⟨Z764,Z4928,Z764,Z764⟩,⟨(R (R Z1752 u33 33) u38 38),Z5784,(R (R Z1752 u33 33) u38 38),(R (R Z1752 u33 33) u38 38)⟩,⟨(R u113 Z2512 113),(R Z7526 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z827 u78 78),(R (R Z4979 u26 26) u90 90),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u107 Z1830 107),(R (R Z6028 u64 64) u128 128),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2556 113),(R (R Z7643 u30 30) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z190,Z3613,Z190,Z190⟩,⟨Z1042,Z5274,Z1042,Z1042⟩,⟨Z2028,(R Z6774 u16 16),Z2028,Z2028⟩,Z2731⟩,⟨⟨Z380,Z3825,Z380,Z380⟩,⟨Z1242,Z5476,Z1242,Z1242⟩,⟨(R u43 Z2214 43),(R Z7056 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2878⟩,⟨⟨Z573,Z4806,Z573,Z573⟩,⟨(R u93 Z1516 93),(R (R Z5613 u26 26) u90 90),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2327 109),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3099 u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3415,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z958 u17 17) u23 23),Z5018,(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨Z1866,(R (R Z6348 u64 64) u128 128),Z1866,Z1866⟩,⟨(R u113 Z2617 113),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3656,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1107,(R (R Z5330 u23 23) u87 87),Z1107,Z1107⟩,⟨Z2058,(R (R Z6839 u30 30) u92 92),Z2058,Z2058⟩,(R u102 Z2776 102)⟩,⟨⟨Z396,Z3864,Z396,Z396⟩,⟨(R u93 Z1293 93),(R (R Z5522 u23 23) u87 87),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u107 Z2237 107),(R Z7193 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2942⟩,⟨⟨(R Z614 u92 92),(R (R Z4831 u26 26) u90 90),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u93 Z1601 93),(R (R Z5644 u26 26) u90 90),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7399,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3464,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z994,Z5199,Z994,Z994⟩,⟨(R (R Z1913 u33 33) u38 38),(R Z6545 u92 92),(R (R Z1913 u33 33) u38 38),(R (R Z1913 u33 33) u38 38)⟩,⟨Z2663,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨Z305,Z3716,Z305,Z305⟩,⟨Z1135,Z5354,Z1135,Z1135⟩,⟨(R u102 Z2087 102),(R (R Z6923 u16 16) u30 30),(R u102 Z2087 102),(R u102 Z2087 102)⟩,Z2819⟩,⟨⟨Z459,Z3886,Z459,Z459⟩,⟨(R Z1411 u92 92),(R (R Z5554 u23 23) u87 87),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2269 107),(R (R Z7298 u16 16) u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2986⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z4871,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5705,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R Z2485 u128 128),(R Z7455 u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨Z164,Z3521,Z164,Z164⟩,⟨Z1016,(R (R Z5235 u26 26) u90 90),Z1016,Z1016⟩,⟨(R u102 Z1987 102),(R (R Z6712 u64 64) u128 128),(R u102 Z1987 102),(R u102 Z1987 102)⟩,Z2680⟩,⟨⟨Z353,Z3769,Z353,Z353⟩,⟨Z1216,Z5416,Z1216,Z1216⟩,⟨Z2175,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2175,Z2175⟩,Z2850⟩,⟨⟨(R u43 Z519 43),Z4781,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1496 93),(R (R Z5582 u23 23) u87 87),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2309 45),(R Z7327 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3033 107)⟩,⟨⟨Z774,Z4936,Z774,Z774⟩,⟨(R u102 Z1768 102),Z5811,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u49 Z2523 49),(R Z7568 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3378,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z905 u17 17) u26 26),(R (R Z4985 u26 26) u90 90),(R (R Z905 u17 17) u26 26),(R (R Z905 u17 17) u26 26)⟩,⟨Z1841,(R (R Z6168 u64 64) u128 128),Z1841,Z1841⟩,⟨(R u49 Z2579 49),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z194,Z3617,Z194,Z194⟩,⟨(R (R Z1067 u17 17) u29 29),Z5280,(R (R Z1067 u17 17) u29 29),(R (R Z1067 u17 17) u29 29)⟩,⟨Z2038,Z6779,Z2038,Z2038⟩,Z2749⟩,⟨⟨Z384,Z3830,Z384,Z384⟩,⟨Z1246,Z5503,Z1246,Z1246⟩,⟨(R u43 Z2223 43),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z2887 u128 128)⟩,⟨⟨(R Z587 u16 16),(R (R Z4816 u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1549 93),(R (R Z5622 u26 26) u90 90),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3436,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z971,Z5025,Z971,Z971⟩,⟨Z1877,(R Z6368 u30 30),Z1877,Z1877⟩,⟨Z2645,(R (R (R Z7747 u64 64) u92 92) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R u14 Z255 14),Z3670,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1119 u30 30),(R (R Z5336 u23 23) u87 87),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2068,(R Z6851 u30 30),Z2068,Z2068⟩,(R u102 Z2780 102)⟩,⟨⟨Z400,Z3874,Z400,Z400⟩,⟨Z1362,(R (R Z5527 u23 23) u87 87),Z1362,Z1362⟩,⟨(R u107 Z2241 107),(R Z7229 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2952⟩,⟨⟨Z618,(R (R Z4836 u26 26) u90 90),Z618,Z618⟩,⟨Z1608,(R (R Z5648 u26 26) u90 90),Z1608,Z1608⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7413 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3489,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z998,Z5207,Z998,Z998⟩,⟨(R u109 Z1931 109),(R Z6570 u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2667,(R (R Z7852 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R Z325 u23 23),Z3722,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1139,Z5378,Z1139,Z1139⟩,⟨(R u102 Z2091 102),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u102 Z2091 102),(R u102 Z2091 102)⟩,Z2834⟩,⟨⟨(R u14 Z472 14),Z4741,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1420,(R (R Z5567 u23 23) u87 87),Z1420,Z1420⟩,⟨(R u107 Z2273 107),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z2996 u90 90)⟩,⟨⟨(R Z746 u16 16),Z4894,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1665,Z5758,Z1665,Z1665⟩,⟨(R u49 Z2495 49),(R (R Z7473 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3210 u128 128)⟩⟩,⟨⟨⟨Z172,Z3545,Z172,Z172⟩,⟨Z1022,(R (R Z5241 u26 26) u90 90),Z1022,Z1022⟩,⟨(R u102 Z1991 102),(R Z6722 u30 30),(R u102 Z1991 102),(R u102 Z1991 102)⟩,(R u49 Z2687 49)⟩,⟨⟨Z359,Z3794,Z359,Z359⟩,⟨Z1220,(R (R Z5421 u23 23) u87 87),Z1220,Z1220⟩,⟨Z2196,(R Z7005 u30 30),Z2196,Z2196⟩,Z2859⟩,⟨⟨(R u43 Z530 43),(R (R Z4786 u26 26) u90 90),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u93 Z1500 93),(R (R Z5586 u23 23) u87 87),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2313 109),(R (R Z7333 u16 16) u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u107 Z3042 107)⟩,⟨⟨Z809,Z4949,Z809,Z809⟩,⟨(R u102 Z1774 102),Z5867,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u49 Z2527 49),(R Z7593 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3390,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z922,(R (R Z4989 u26 26) u90 90),Z922,Z922⟩,⟨Z1851,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1851,Z1851⟩,⟨(R u113 Z2602 113),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3632,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1091 u81 81) u87 87),Z5304,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z2046,Z6794,Z2046,Z2046⟩,(R u102 Z2763 102)⟩,⟨⟨Z388,Z3847,Z388,Z388⟩,⟨(R Z1250 u87 87),(R (R (R (R Z5512 u23 23) u26 26) u87 87) u90 90),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u107 Z2227 107),(R Z7175 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z2891 u128 128)⟩,⟨⟨(R Z591 u16 16),(R (R Z4821 u23 23) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1572,(R (R Z5635 u26 26) u90 90),Z1572,Z1572⟩,⟨(R u109 Z2356 109),(R Z7383 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u45 Z3111 45)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3452,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z985 u81 81) u87 87),Z5041,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1882,Z6450,Z1882,Z1882⟩,⟨Z2650,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2650,Z2650⟩⟩,⟨⟨(R u102 Z277 102),Z3686,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1125,(R (R Z5342 u26 26) u90 90),Z1125,Z1125⟩,⟨(R u102 Z2077 102),(R Z6892 u30 30),(R u102 Z2077 102),(R u102 Z2077 102)⟩,Z2795⟩,⟨⟨Z406,Z3878,Z406,Z406⟩,⟨Z1383,(R (R Z5531 u23 23) u87 87),Z1383,Z1383⟩,⟨(R u43 Z2245 43),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2963⟩,⟨⟨(R u109 Z657 109),Z4859,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1617,(R (R Z5652 u26 26) u90 90),Z1617,Z1617⟩,⟨(R Z2457 u16 16),(R Z7425 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨Z141,Z3496,Z141,Z141⟩,⟨Z1002,(R (R Z5223 u23 23) u87 87),Z1002,Z1002⟩,⟨(R u102 Z1975 102),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z2672⟩,⟨⟨Z333,Z3758,Z333,Z333⟩,⟨Z1144,Z5399,Z1144,Z1144⟩,⟨Z2095,(R Z6950 u30 30),Z2095,Z2095⟩,(R Z2838 u87 87)⟩,⟨⟨Z500,Z4748,Z500,Z500⟩,⟨Z1430,(R (R Z5571 u23 23) u87 87),Z1430,Z1430⟩,⟨(R u107 Z2277 107),(R Z7315 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u43 Z3005 43)⟩,⟨⟨Z750,(R (R Z4923 u23 23) u87 87),Z750,Z750⟩,⟨(R Z1675 u128 128),Z5771,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2506 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z178,Z3551,Z178,Z178⟩,⟨Z1031,(R (R Z5245 u26 26) u90 90),Z1031,Z1031⟩,⟨(R u102 Z1995 102),(R Z6748 u16 16),(R u102 Z1995 102),(R u102 Z1995 102)⟩,(R u113 Z2708 113)⟩,⟨⟨Z366,Z3810,Z366,Z366⟩,⟨(R Z1224 u23 23),(R (R Z5429 u23 23) u87 87),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2202,(R (R Z7026 u64 64) u128 128),Z2202,Z2202⟩,(R Z2865 u64 64)⟩,⟨⟨(R u107 Z547 107),Z4792,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1505 93),(R (R Z5594 u26 26) u90 90),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u109 Z2317 109),(R Z7341 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3067⟩,⟨⟨Z813,(R (R Z4969 u23 23) u87 87),Z813,Z813⟩,⟨Z1784,Z5872,Z1784,Z1784⟩,⟨(R u49 Z2532 49),(R Z7601 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3352,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z824 u78 78),(R (R Z4976 u23 23) u87 87),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u107 Z1819 107),(R Z5992 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2553 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z187,Z3585,Z187,Z187⟩,⟨(R Z1039 u92 92),Z5257,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2020,(R Z6767 u16 16),Z2020,Z2020⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z377 u16 16),Z3818,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1239,(R (R Z5442 u26 26) u90 90),Z1239,Z1239⟩,⟨(R u43 Z2210 43),(R Z7053 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2872⟩,⟨⟨(R u107 Z557 107),Z4798,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1513 93),(R (R Z5610 u26 26) u90 90),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2323 109),(R (R Z7357 u16 16) u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3077 u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3397,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z934 u81 81) u90 90),Z5012,(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1861,(R Z6316 u30 30),Z1861,Z1861⟩,⟨(R u113 Z2613 113),(R (R Z7684 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3641,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1101,Z5324,Z1101,Z1101⟩,⟨Z2055,(R Z6820 u30 30),Z2055,Z2055⟩,(R u102 Z2772 102)⟩,⟨⟨Z393,Z3861,Z393,Z393⟩,⟨(R (R Z1278 u17 17) u26 26),(R (R (R (R Z5518 u23 23) u26 26) u87 87) u90 90),(R (R Z1278 u17 17) u26 26),(R (R Z1278 u17 17) u26 26)⟩,⟨(R u107 Z2233 107),(R Z7183 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u113 Z2924 113)⟩,⟨⟨Z609,(R (R Z4826 u26 26) u90 90),Z609,Z609⟩,⟨(R (R Z1593 u23 23) u29 29),(R (R Z5640 u26 26) u90 90),(R (R Z1593 u23 23) u29 29),(R (R Z1593 u23 23) u29 29)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3460,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z991,Z5056,Z991,Z991⟩,⟨Z1888,(R (R Z6490 u64 64) u128 128),Z1888,Z1888⟩,⟨Z2659,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R Z294 u78 78),Z3710,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1132,(R (R Z5349 u26 26) u90 90),Z1132,Z1132⟩,⟨Z2084,(R Z6919 u16 16),Z2084,Z2084⟩,Z2815⟩,⟨⟨(R u65 Z437 65),Z3883,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1408 u92 92),(R (R Z5548 u23 23) u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2250 43),(R Z7294 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2978⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z4866,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5699,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2482 u128 128),(R Z7449 u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3202⟩⟩,⟨⟨⟨Z160,Z3506,Z160,Z160⟩,⟨Z1007,(R (R Z5232 u23 23) u87 87),Z1007,Z1007⟩,⟨(R u102 Z1984 102),(R (R Z6688 u64 64) u128 128),(R u102 Z1984 102),(R u102 Z1984 102)⟩,Z2677⟩,⟨⟨(R Z350 u87 87),Z3763,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1212,Z5411,Z1212,Z1212⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6973 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2844⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4772,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u93 Z1493 93),(R (R Z5579 u23 23) u87 87),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),(R (R Z7322 u16 16) u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u43 Z3018 43)⟩,⟨⟨Z767,Z4930,Z767,Z767⟩,⟨(R (R Z1754 u33 33) u38 38),Z5786,(R (R Z1754 u33 33) u38 38),(R (R Z1754 u33 33) u38 38)⟩,⟨(R u113 Z2515 113),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3372,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z828,(R (R Z4981 u26 26) u90 90),Z828,Z828⟩,⟨(R Z1833 u97 97),(R Z6068 u30 30),(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨(R u113 Z2557 113),(R Z7644 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z191,Z3614,Z191,Z191⟩,⟨(R (R (R Z1063 u17 17) u23 23) u29 29),Z5275,(R (R (R Z1063 u17 17) u23 23) u29 29),(R (R (R Z1063 u17 17) u23 23) u29 29)⟩,⟨Z2032,(R Z6775 u16 16),Z2032,Z2032⟩,Z2734⟩,⟨⟨Z381,Z3826,Z381,Z381⟩,⟨Z1243,Z5477,Z1243,Z1243⟩,⟨(R u43 Z2217 43),(R Z7109 u30 30),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2879⟩,⟨⟨Z579,Z4808,Z579,Z579⟩,⟨(R u93 Z1517 93),(R (R Z5618 u26 26) u90 90),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2328 109),(R (R Z7363 u16 16) u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3432,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z959 u17 17) u23 23),Z5019,(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨Z1867,Z6354,Z1867,Z1867⟩,⟨Z2626,(R (R Z7736 u30 30) u92 92),Z2626,Z2626⟩⟩,⟨⟨Z244,Z3658,Z244,Z244⟩,⟨Z1108,(R (R Z5331 u23 23) u87 87),Z1108,Z1108⟩,⟨Z2059,(R Z6843 u92 92),Z2059,Z2059⟩,(R u102 Z2777 102)⟩,⟨⟨Z397,Z3866,Z397,Z397⟩,⟨(R u93 Z1299 93),(R (R Z5523 u23 23) u87 87),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2238 107),(R (R Z7201 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2946⟩,⟨⟨(R Z615 u92 92),(R (R Z4833 u26 26) u90 90),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1602 93),(R (R Z5645 u26 26) u90 90),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7401 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3465,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z995,Z5203,Z995,Z995⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z6552 u92 92),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2664,(R (R Z7814 u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨Z309,Z3718,Z309,Z309⟩,⟨Z1136,Z5361,Z1136,Z1136⟩,⟨(R u102 Z2088 102),(R Z6925 u16 16),(R u102 Z2088 102),(R u102 Z2088 102)⟩,Z2821⟩,⟨⟨(R u14 Z460 14),Z4735,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1412,(R (R Z5555 u23 23) u87 87),Z1412,Z1412⟩,⟨(R u107 Z2270 107),(R Z7302 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2989⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z4872,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1653,Z5707,Z1653,Z1653⟩,⟨(R Z2486 u128 128),(R Z7457 u30 30),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨Z165,Z3524,Z165,Z165⟩,⟨Z1018,(R (R Z5237 u26 26) u90 90),Z1018,Z1018⟩,⟨(R u102 Z1988 102),(R Z6715 u16 16),(R u102 Z1988 102),(R u102 Z1988 102)⟩,Z2681⟩,⟨⟨Z354,Z3773,Z354,Z354⟩,⟨Z1217,Z5417,Z1217,Z1217⟩,⟨Z2176,(R Z7002 u30 30),Z2176,Z2176⟩,Z2852⟩,⟨⟨(R u43 Z521 43),Z4782,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u93 Z1497 93),(R (R Z5583 u23 23) u87 87),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2310 45),(R Z7328 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u107 Z3035 107)⟩,⟨⟨Z775,(R (R Z4938 u23 23) u87 87),Z775,Z775⟩,⟨(R u102 Z1770 102),Z5813,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u49 Z2524 49),(R Z7569 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨Z35,Z3382,Z35,Z35⟩,⟨(R Z906 u17 17),(R (R Z4986 u26 26) u90 90),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1847,Z6186,Z1847,Z1847⟩,⟨(R u49 Z2588 49),(R Z7654 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3618,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1068 u17 17) u23 23) u29 29),Z5282,(R (R (R Z1068 u17 17) u23 23) u29 29),(R (R (R Z1068 u17 17) u23 23) u29 29)⟩,⟨Z2041,Z6781,Z2041,Z2041⟩,(R Z2757 u38 38)⟩,⟨⟨Z385,Z3831,Z385,Z385⟩,⟨Z1247,Z5507,Z1247,Z1247⟩,⟨(R u43 Z2224 43),(R (R Z7162 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z2888 u128 128)⟩,⟨⟨(R Z588 u16 16),(R (R Z4817 u23 23) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1554 93),(R (R Z5623 u26 26) u90 90),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 Z2335 45),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3437,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z982,Z5026,Z982,Z982⟩,⟨Z1879,Z6384,Z1879,Z1879⟩,⟨Z2646,(R (R (R Z7758 u64 64) u92 92) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u14 Z258 14),Z3680,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1122,(R (R Z5338 u23 23) u87 87),Z1122,Z1122⟩,⟨Z2069,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2069,Z2069⟩,Z2782⟩,⟨⟨Z402,Z3875,Z402,Z402⟩,⟨Z1365,(R (R Z5528 u23 23) u87 87),Z1365,Z1365⟩,⟨Z2242,(R (R Z7237 u64 64) u128 128),Z2242,Z2242⟩,Z2957⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z4837 u26 26) u90 90),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u93 Z1610 93),(R (R Z5649 u26 26) u90 90),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7414 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3491,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z999,(R (R Z5208 u23 23) u87 87),Z999,Z999⟩,⟨(R u102 Z1970 102),(R Z6584 u30 30),(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z2669⟩,⟨⟨(R Z326 u23 23),Z3733,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1140,Z5379,Z1140,Z1140⟩,⟨Z2092,(R Z6937 u30 30),Z2092,Z2092⟩,(R Z2835 u87 87)⟩,⟨⟨(R u14 Z477 14),Z4742,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1421,(R (R Z5568 u23 23) u87 87),Z1421,Z1421⟩,⟨(R u107 Z2274 107),(R Z7307 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z2997 u90 90)⟩,⟨⟨(R Z747 u16 16),Z4900,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1672 u92 92),Z5759,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u49 Z2496 49),(R (R Z7478 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3211⟩⟩,⟨⟨⟨Z173,Z3546,Z173,Z173⟩,⟨Z1025,(R (R Z5242 u26 26) u90 90),Z1025,Z1025⟩,⟨(R u102 Z1992 102),Z6726,(R u102 Z1992 102),(R u102 Z1992 102)⟩,(R u49 Z2688 49)⟩,⟨⟨Z360,Z3795,Z360,Z360⟩,⟨Z1221,(R (R Z5422 u23 23) u87 87),Z1221,Z1221⟩,⟨Z2197,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2197,Z2197⟩,(R Z2861 u64 64)⟩,⟨⟨(R u43 Z531 43),Z4787,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1501 93),(R (R Z5588 u26 26) u90 90),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2314 109),(R Z7337 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u107 Z3044 107)⟩,⟨⟨Z810,(R (R Z4953 u26 26) u90 90),Z810,Z810⟩,⟨(R u102 Z1775 102),Z5868,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u49 Z2528 49),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3392,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z930 u81 81) u90 90),(R (R Z4990 u26 26) u90 90),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1853,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1853,Z1853⟩,⟨(R u113 Z2603 113),(R (R Z7666 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3633,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1095,Z5305,Z1095,Z1095⟩,⟨Z2047,(R Z6796 u92 92),Z2047,Z2047⟩,(R u102 Z2768 102)⟩,⟨⟨Z389,Z3854,Z389,Z389⟩,⟨(R Z1251 u87 87),(R (R (R (R Z5514 u23 23) u26 26) u87 87) u90 90),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u107 Z2228 107),(R Z7176 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z2892 u128 128)⟩,⟨⟨Z592,(R (R Z4822 u23 23) u87 87),Z592,Z592⟩,⟨Z1578,(R (R Z5636 u26 26) u90 90),Z1578,Z1578⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,(R u45 Z3117 45)⟩⟩,⟨⟨⟨Z87,Z3454,Z87,Z87⟩,⟨(R Z986 u81 81),Z5049,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1884,(R Z6454 u92 92),Z1884,Z1884⟩,⟨Z2651,(R Z7778 u30 30),Z2651,Z2651⟩⟩,⟨⟨(R u102 Z283 102),Z3688,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1126,(R (R Z5343 u26 26) u90 90),Z1126,Z1126⟩,⟨(R u102 Z2078 102),(R Z6901 u16 16),(R u102 Z2078 102),(R u102 Z2078 102)⟩,Z2801⟩,⟨⟨(R u1 Z408 1),Z3879,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1384,(R (R Z5542 u23 23) u87 87),Z1384,Z1384⟩,⟨(R u43 Z2246 43),(R (R Z7282 u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z2968 u26 26)⟩,⟨⟨(R u109 Z659 109),Z4861,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1623 u87 87),Z5669,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7429,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨Z146,Z3498,Z146,Z146⟩,⟨Z1003,(R (R Z5225 u23 23) u87 87),Z1003,Z1003⟩,⟨(R u102 Z1979 102),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u102 Z1979 102),(R u102 Z1979 102)⟩,Z2673⟩,⟨⟨Z335,Z3759,Z335,Z335⟩,⟨Z1145,Z5401,Z1145,Z1145⟩,⟨Z2100,Z6954,Z2100,Z2100⟩,(R Z2839 u87 87)⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4749,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1431,(R (R Z5572 u23 23) u87 87),Z1431,Z1431⟩,⟨(R u107 Z2278 107),(R Z7316 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u43 Z3009 43)⟩,⟨⟨Z752,(R (R Z4924 u26 26) u90 90),Z752,Z752⟩,⟨(R (R Z1676 u92 92) u128 128),Z5772,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2507 113),(R Z7502 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z181,Z3553,Z181,Z181⟩,⟨Z1034,(R (R Z5246 u26 26) u90 90),Z1034,Z1034⟩,⟨Z1996,Z6758,Z1996,Z1996⟩,(R u113 Z2712 113)⟩,⟨⟨Z369,Z3811,Z369,Z369⟩,⟨(R Z1225 u23 23),(R (R Z5430 u23 23) u87 87),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2203,(R (R Z7030 u64 64) u128 128),Z2203,Z2203⟩,(R Z2866 u64 64)⟩,⟨⟨(R u107 Z548 107),Z4794,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1506 93),(R (R Z5595 u26 26) u90 90),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2319 109),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3073 u64 64)⟩,⟨⟨Z820,(R (R Z4970 u23 23) u87 87),Z820,Z820⟩,⟨(R u43 Z1789 43),Z5954,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2549 113),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3328⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30198 ok30198)
