import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s22227 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 57349) (lf 57349)) (node (lf 106113677861009) (lf 9371720695450234617886) (lf 106113677861009) (lf 106113677861009)) (node (lf 46734412161093) (lf 1044928582776586282) (lf 46734412161093) (lf 46734412161093)) (lf 1990887)) (node (node (lf 79790579942186610048679940) (lf 3309929) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289445) (lf 139650191573046) (lf 128104984289445) (lf 128104984289445)) (lf 100344827885064449117683724) (lf 15906726091)) (node (node (lf 5301739535) (lf 918844288233209928) (lf 5301739535) (lf 5301739535)) (node (lf 4362477613) (lf 116009886548010) (lf 4362477613) (lf 4362477613)) (lf 114912724066449) (lf 16175194345)) (node (node (lf 14295408773) (lf 7379454317788934766616) (lf 14295408773) (lf 14295408773)) (node (lf 35737953558569) (lf 8707655913298387664908) (lf 35737953558569) (lf 35737953558569)) (lf 761931) (lf 17114783983))) (node (node (node (lf 1335443) (lf 3195205) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 138549069316126) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 882806692772347960) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7852564517)) (node (node (lf 110512261177481) (lf 3342709) (lf 110512261177481) (lf 110512261177481)) (node (lf 1053944578930204834) (lf 9372080998813587701818) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1695823) (lf 110016382146554406048989228)) (node (node (lf 44531361898505) (lf 7084234350616960499728) (lf 44531361898505) (lf 44531361898505)) (node (lf 97318390276241) (lf 828750301493657608) (lf 97318390276241) (lf 97318390276241)) (lf 1728659) (lf 68727329415253)) (node (node (lf 12282159239) (lf 109961363914776) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 8781587005880947834894) (lf 1531963) (lf 1531963)) (lf 2056347) (lf 3162371))) (node (node (node (lf 11074084997) (lf 3359055) (lf 11074084997) (lf 11074084997)) (node (lf 8486322021408760414342) (lf 100067101294636) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135754527527676485877828) (lf 1071986464424575084) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16040927463)) (node (node (lf 11476787339) (lf 3506559) (lf 11476787339) (lf 11476787339)) (node (lf 11879686315) (lf 138551887888456) (lf 11879686315) (lf 11879686315)) (lf 1712209) (lf 8523751535)) (node (node (lf 97316510998665) (lf 9297933711458680799248) (lf 97316510998665) (lf 97316510998665)) (node (lf 12282388627) (lf 8707655911099364409352) (lf 12282388627) (lf 12282388627)) (lf 778263) (lf 17114783975)) (node (node (lf 7969822190145161560200) (lf 138548666662936) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8523358267) (lf 8560081965106489327636) (lf 8523358267) (lf 8523358267)) (lf 16980353237) (lf 3457297))) (node (node (node (lf 10134560903) (lf 3359067) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999397) (lf 7084387493895012302902) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663051) (lf 8707655927592038826022) (lf 1663051) (lf 1663051)) (lf 13282160193960214593576)) (node (node (lf 95117487743115) (lf 1144006675268616232) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288653839) (lf 9298239993616737894484) (lf 3288653839) (lf 3288653839)) (lf 62127843418129) (lf 1144046262788341966)) (node (node (lf 10403094675) (lf 116557896908816) (lf 10403094675) (lf 10403094675)) (node (lf 2007205) (lf 801728703997820940) (lf 2007205) (lf 2007205)) (lf 2023575) (lf 9372081034555501134010)) (node (node (lf 10478164980977407000588) (lf 1080976068271767580) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1040415) (lf 1071946882005975076) (lf 1040415) (lf 1040415)) (lf 1585320401457315920) (lf 3359007)))) (node (node (node (node (lf 1106053) (lf 3211577) (lf 1106053) (lf 1106053)) (node (lf 864779649745617040) (lf 9371765731446508404766) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 117111747322053) (lf 801737501433020464) (lf 117111747322053) (lf 117111747322053)) (lf 1925315)) (node (node (lf 79791760605869320014209030) (lf 3162479) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128105521225897) (lf 112162668904506) (lf 128105521225897) (lf 128105521225897)) (lf 130305886871693) (lf 16040943787)) (node (node (lf 87420906365063) (lf 927853686511222860) (lf 87420906365063) (lf 87420906365063)) (node (lf 3288670225) (lf 720652915320127496) (lf 3288670225) (lf 3288670225)) (lf 132506252353737) (lf 16175177961)) (node (node (lf 2080579607) (lf 8264961083723387158552) (lf 2080579607) (lf 2080579607)) (node (lf 11511056563710617518104) (lf 9003074034455920082956) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 1007691) (lf 17114833089))) (node (node (node (lf 872488965) (lf 3342661) (lf 872488965) (lf 872488965)) (node (lf 11611218085) (lf 100066832859176) (lf 11611218085) (lf 11611218085)) (node (lf 6912860231) (lf 1098979474886524984) (lf 6912860231) (lf 6912860231)) (lf 15638241445)) (node (node (lf 7379454313395251101828) (lf 3219847) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1417261) (lf 112163071557696) (lf 1417261) (lf 1417261)) (lf 100949364644900102929432590) (lf 139104396091597)) (node (node (lf 10035389090457605750796) (lf 819734300642738192) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 132503030800529) (lf 1062937482117349384) (lf 132503030800529) (lf 132503030800529)) (lf 102762089264516544363790356) (lf 13724936101522781798484)) (node (node (lf 10330573011789929414664) (lf 9298077831044803428376) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12550758555) (lf 765699907515662356) (lf 12550758555) (lf 12550758555)) (lf 8389402717) (lf 3285391))) (node (node (node (lf 13221601413) (lf 3490127) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174565) (lf 9371783753541599313964) (lf 31338833174565) (lf 31338833174565)) (node (lf 110514274869385) (lf 8560036937906308562980) (lf 110514274869385) (lf 110514274869385)) (lf 16040911047)) (node (node (lf 7453250302387237781643) (lf 878288798956634136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739125901) (lf 9298167931624653324364) (lf 130303739125901) (lf 130303739125901)) (lf 44535523155985) (lf 110621361578709332567834702)) (node (node (lf 114910844559501) (lf 9371765723749927010320) (lf 114910844559501) (lf 114910844559501)) (node (lf 8929061901273685835922) (lf 7674728314962298044424) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 103367511432038938879508502) (lf 2056315)) (node (node (lf 1946378251) (lf 1134993975837704220) (lf 1946378251) (lf 1946378251)) (node (lf 532511) (lf 7674728321559367811092) (lf 532511) (lf 532511)) (lf 778319) (lf 3293461))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128457) (lf 9371810780636921724982) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772262603) (lf 6789194546121779052586) (lf 15772262603) (lf 15772262603)) (lf 128108474212521)) (node (node (lf 112709673787525) (lf 11543273516) (lf 112709673787525) (lf 112709673787525)) (node (lf 352295) (lf 9298240000213807661152) (lf 352295) (lf 352295)) (lf 62128917192721) (lf 62129856946225)) (node (node (lf 46731190509587) (lf 139647641436176) (lf 46731190509587) (lf 46731190509587)) (node (lf 1499191) (lf 1044923083876270092) (lf 1499191) (lf 1499191)) (lf 5973385289) (lf 1711436586065756252)) (node (node (lf 88521357615247) (lf 13825064988) (lf 88521357615247) (lf 88521357615247)) (node (lf 1581241) (lf 801732003874881574) (lf 1581241) (lf 1581241)) (lf 15101272225) (lf 3522847)))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 1597573) (lf 1597573)) (node (lf 303139) (lf 105563719991326) (lf 303139) (lf 303139)) (node (lf 117111478853765) (lf 1044931881311469616) (lf 117111478853765) (lf 117111478853765)) (lf 7315726437)) (node (node (lf 110511187370119) (lf 3441009) (lf 110511187370119) (lf 110511187370119)) (node (lf 8560081976655523119240) (lf 8855446063959214129210) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 130305886822541) (lf 1941613)) (node (node (lf 113810124955783) (lf 15033720928) (lf 113810124955783) (lf 113810124955783)) (node (lf 62125695672361) (lf 8781289765007005958152) (lf 62125695672361) (lf 62125695672361)) (lf 8855446076609906966728) (lf 16175145169)) (node (node (lf 10268893331) (lf 8264979098121896673304) (lf 10268893331) (lf 10268893331)) (node (lf 12416639145) (lf 747685508603494414) (lf 12416639145) (lf 12416639145)) (lf 1827037) (lf 16980517089))) (node (node (node (lf 1409392645) (lf 3490121) (lf 1409392645) (lf 1409392645)) (node (lf 3691323431) (lf 105564391079976) (lf 3691323431) (lf 3691323431)) (node (lf 13893165191) (lf 1071964474192019524) (lf 13893165191) (lf 13893165191)) (lf 16443547845)) (node (node (lf 1138699) (lf 3441021) (lf 1138699) (lf 1138699)) (node (lf 24741897609229) (lf 116561118134336) (lf 24741897609229) (lf 24741897609229)) (lf 113813078204559) (lf 9298240007368016167084)) (node (node (lf 88520417992845) (lf 1143993478645252112) (lf 88520417992845) (lf 88520417992845)) (node (lf 1080969475564863632) (lf 7674584199774221926408) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 8117540287063797563540) (lf 16980549845)) (node (node (lf 84122774184073) (lf 8855392002071987912728) (lf 84122774184073) (lf 84122774184073)) (node (lf 2072763) (lf 882793497827508244) (lf 2072763) (lf 2072763)) (lf 6241820701) (lf 3514795))) (node (node (node (lf 7231862348606289805445) (lf 3391829) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786663433) (lf 9371864818334892130348) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035209) (lf 8560081973902582349860) (lf 128107132035209) (lf 128107132035209)) (lf 1908841)) (node (node (lf 15944059559941) (lf 1335324) (lf 15944059559941) (lf 15944059559941)) (node (lf 15906250925) (lf 139651667968076) (lf 15906250925) (lf 15906250925)) (lf 62128917192783) (lf 132507192058063)) (node (node (lf 6493974569610265067656) (lf 8855301925681393827856) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 2007219) (lf 8781587002582412951560) (lf 2007219) (lf 2007219)) (lf 2023641) (lf 17114833147)) (node (node (lf 12550660251) (lf 1080958476085461020) (lf 12550660251) (lf 12550660251)) (node (lf 3959873567) (lf 765702107344224292) (lf 3959873567) (lf 3959873567)) (lf 1827023) (lf 3473689))) (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 9298077847537477845046) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634004080183119200394) (lf 8560118009296671146032) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8855486620552901755048)) (node (node (lf 918813498284261508) (lf 1144014371850010678) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 909355) (lf 139654083887216) (lf 909355) (lf 909355)) (lf 132505178595533) (lf 62129454063665)) (node (node (lf 10182981044251920580612) (lf 6715326495137909162008) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7986421815) (lf 6272631652368769122316) (lf 7986421815) (lf 7986421815)) (lf 5973286937) (lf 2072821)) (node (node (lf 999887088878010510) (lf 1135039055815114780) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 12953526449) (lf 1044926383753330726) (lf 12953526449) (lf 12953526449)) (lf 942183) (lf 3260709)))) (node (node (node (node (lf 1597575) (lf 3506497) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 113260301500446) (lf 1351843) (lf 1351843)) (node (lf 125907840311429) (lf 828760198708920370) (lf 125907840311429) (lf 125907840311429)) (lf 7852630117)) (node (node (lf 92919001325701) (lf 3178869) (lf 92919001325701) (lf 92919001325701)) (node (lf 3959791659) (lf 9298239979323086733370) (lf 3959791659) (lf 3959791659)) (lf 8707800064226900869260) (lf 68727060930605)) (node (node (lf 927828394321764490) (lf 16912769148) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 35737416572945) (lf 747685508200841224) (lf 35737416572945) (lf 35737416572945)) (lf 680003) (lf 8892402629997261095088)) (node (node (lf 10671546515) (lf 7379562404179991855128) (lf 10671546515) (lf 10671546515)) (node (lf 12953526425) (lf 1062937482520002574) (lf 12953526425) (lf 12953526425)) (lf 2056403) (lf 139654890127552))) (node (node (node (lf 4630683653) (lf 3391821) (lf 4630683653) (lf 4630683653)) (node (lf 127005875314855) (lf 131952670539816) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874309) (lf 1098992669026058320) (lf 57729796874309) (lf 57729796874309)) (lf 1892455)) (node (node (lf 10403029131) (lf 3359103) (lf 10403029131) (lf 10403029131)) (node (lf 59926672416805) (lf 138551351017536) (lf 59926672416805) (lf 59926672416805)) (lf 8191291231262545068174) (lf 9298240007367613317292)) (node (node (lf 97317584773263) (lf 6862963493724590800912) (lf 97317584773263) (lf 97317584773263)) (node (lf 11289668611578869858322) (lf 7674611221371986198536) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 729171) (lf 8523800691)) (node (node (lf 7969714099905612644488) (lf 123155503644696) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 138551351525548) (lf 1098966279941685268) (lf 138551351525548) (lf 138551351525548)) (lf 15101305045) (lf 3326217))) (node (node (node (lf 2617319431) (lf 3359063) (lf 2617319431) (lf 2617319431)) (node (lf 31339370061861) (lf 123156845821996) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560226109437932765320) (lf 6494019617145101828134) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 13282160193960349040680)) (node (node (lf 24740957888517) (lf 10603749406) (lf 24740957888517) (lf 24740957888517)) (node (lf 3288686631) (lf 138552290541646) (lf 3288686631) (lf 3288686631)) (lf 62127843418185) (lf 9372026984762366017742)) (node (node (lf 7674638256168252850312) (lf 112159850332176) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 2007225) (lf 738678309214519308) (lf 2007225) (lf 2007225)) (lf 1728663) (lf 17114816747)) (node (node (lf 1279038238836817932) (lf 1135009369000722460) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8523309087) (lf 882795697656070180) (lf 8523309087) (lf 8523309087)) (lf 12986944728738600517712) (lf 3440925))) (node (node (node (lf 22541666230281) (lf 3309923) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104984289447) (lf 9298113876334496874550) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535388872717) (lf 8707800052675719594040) (lf 44535388872717) (lf 44535388872717)) (lf 1925227)) (node (node (lf 918828891648401540) (lf 13087752250) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449403407) (lf 950373879711924232) (lf 7449403407) (lf 7449403407)) (lf 114912858284177) (lf 13577312604388730732592)) (node (node (lf 14295408787) (lf 8264852997332330070040) (lf 14295408787) (lf 14295408787)) (node (lf 9076626847213796245654) (lf 6494019602851450667020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101272265) (lf 2089087)) (node (node (lf 123705863954585) (lf 92369580261406) (lf 123705863954585) (lf 123705863954585)) (node (lf 1614019) (lf 801734202898137130) (lf 1614019) (lf 1614019)) (lf 1990885) (lf 3211559))))) (node (node (node (node (node (lf 155653) (lf 3195187) (lf 155653) (lf 155653)) (node (lf 123705863905425) (lf 6863008537417445982238) (lf 123705863905425) (lf 123705863905425)) (node (lf 97926681079912863791333380) (lf 1062942981286101034) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1892547)) (node (node (lf 79791760533807327459983364) (lf 3342697) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160357) (lf 105565599039546) (lf 128105521160357) (lf 128105521160357)) (lf 100344827939109294114947084) (lf 15906726059)) (node (node (lf 5301854223) (lf 927851487487967304) (lf 5301854223) (lf 5301854223)) (node (lf 3288702993) (lf 122606956314666) (lf 3288702993) (lf 3288702993)) (lf 132506252353741) (lf 132507192074417)) (node (node (lf 954846693886673028) (lf 92369177608216) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953558553) (lf 8781442889593360089100) (lf 35737953558553) (lf 35737953558553)) (lf 1007709) (lf 1148555360443678942))) (node (node (node (lf 1597587) (lf 3227973) (lf 1597587) (lf 1597587)) (node (lf 24741763391493) (lf 139648580960286) (lf 24741763391493) (lf 24741763391493)) (node (lf 1630279) (lf 936849888300892216) (lf 1630279) (lf 1630279)) (lf 15906709733)) (node (node (lf 110512261243017) (lf 3252619) (lf 110512261243017) (lf 110512261243017)) (node (lf 1053936882281627786) (lf 7822320312737077985344) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 100949364644900102929465414) (lf 132507057873101)) (node (node (lf 26939175837705) (lf 8855121781696298680336) (lf 26939175837705) (lf 26939175837705)) (node (lf 132503030833321) (lf 882793497022201864) (lf 132503030833321) (lf 132503030833321)) (lf 1744981) (lf 68727329300565)) (node (node (lf 1253401) (lf 7600977376260437671960) (lf 1253401) (lf 1253401)) (node (lf 3959840811) (lf 8781695092272004923406) (lf 3959840811) (lf 3959840811)) (lf 9224371956932425629850) (lf 3187075))) (node (node (node (lf 13221568645) (lf 3408207) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981061849222) (lf 8264979109117012951084) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135164195684672269221896) (lf 1099008062188847212) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16577798375)) (node (node (lf 13624270987) (lf 3539327) (lf 13624270987) (lf 13624270987)) (node (lf 11611234469) (lf 139651399532616) (lf 11611234469) (lf 11611234469)) (lf 44535523156041) (lf 7584211023)) (node (node (lf 114908697043081) (lf 9371720687753653223440) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308953267) (lf 7674647250169005228040) (lf 16308953267) (lf 16308953267)) (lf 974919) (lf 17114783927)) (node (node (lf 1269787) (lf 139648178307096) (lf 1269787) (lf 1269787)) (node (lf 532535) (lf 8707655917696434176020) (lf 532535) (lf 532535)) (lf 16980353229) (lf 3522833))) (node (node (node (lf 11208302727) (lf 3391835) (lf 11208302727) (lf 11208302727)) (node (lf 57727112224777) (lf 102266795671606) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302231115) (lf 8560118003799113007142) (lf 5302231115) (lf 5302231115)) (lf 132506789404841)) (node (node (lf 112709673787531) (lf 954870334929666092) (lf 112709673787531) (lf 112709673787531)) (node (lf 401423) (lf 138552693194836) (lf 401423) (lf 401423)) (lf 62128917192777) (lf 1144045712696983758)) (node (node (lf 7748434236364146507923) (lf 123154966773776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2007189) (lf 828750301762093068) (lf 2007189) (lf 2007189)) (lf 9076798002143725928598) (lf 2072701)) (node (node (lf 1279072873654419468) (lf 13690830876) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1581121) (lf 1098968479770247204) (lf 1581121) (lf 1581121)) (lf 15101305041) (lf 3408159)))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 1138821) (lf 1138821)) (node (lf 1008911880453079192) (lf 7084387480700872769566) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125907840344261) (lf 828759099197292592) (lf 125907840344261) (lf 125907840344261)) (lf 1925283)) (node (node (lf 79791760605869320014209028) (lf 3285391) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128104984289417) (lf 9298077849736501100602) (lf 128104984289417) (lf 128104984289417)) (lf 130306155323589) (lf 16846250155)) (node (node (lf 113809185431687) (lf 13691805772) (lf 113809185431687) (lf 113809185431687)) (node (lf 4362477585) (lf 7674476113383164837896) (lf 4362477585) (lf 4362477585)) (lf 123709085524113) (lf 132507057856721)) (node (node (lf 1677910023) (lf 100065759117336) (lf 1677910023) (lf 1677910023)) (node (lf 1405158271937331240) (lf 720657313769357326) (lf 1405158271937331240) (lf 1405158271937331240)) (lf 614427) (lf 17114734817))) (node (node (node (lf 1409359877) (lf 3375433) (lf 1409359877) (lf 1409359877)) (node (lf 11342749829) (lf 102265856147496) (lf 11342749829) (lf 11342749829)) (node (lf 13893181639) (lf 936856485370658884) (lf 13893181639) (lf 13893181639)) (lf 16443613413)) (node (node (lf 7379454317793297612932) (lf 3375485) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941055131685) (lf 9298077853035035983936) (lf 26941055131685) (lf 26941055131685)) (lf 131405666967751) (lf 132507057627309)) (node (node (lf 10035389090457605750792) (lf 1080943082922541072) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 132504104607889) (lf 1071944681372106760) (lf 132504104607889) (lf 132504104607889)) (lf 102762974726248130400632852) (lf 1675407238955302996)) (node (node (lf 10330573028832560988180) (lf 9371864807339775852568) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1126002723126591642) (lf 792721505279934484) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 6510321693) (lf 3318163))) (node (node (node (lf 11074183301) (lf 3539279) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 105564659515436) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455598217) (lf 6494019616045590200356) (lf 114912455598217) (lf 114912455598217)) (lf 16040911015)) (node (node (lf 1155085) (lf 927831143637172248) (lf 1155085) (lf 1155085)) (node (lf 11879686309) (lf 131955086458956) (lf 11879686309) (lf 11879686309)) (lf 53331750412361) (lf 140203907735787)) (node (node (lf 97317584773257) (lf 102264245534736) (lf 97317584773257) (lf 97317584773257)) (node (lf 1515699) (lf 9002893888271801679880) (lf 1515699) (lf 1515699)) (lf 1777875) (lf 8523849851)) (node (node (lf 3959660571) (lf 1144001175226662940) (lf 3959660571) (lf 3959660571)) (node (lf 1040449) (lf 8707800032884510294036) (lf 1040449) (lf 1040449)) (lf 1040479) (lf 3326229))) (node (node (node (lf 13355835527) (lf 3375457) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999369) (lf 109963377180726) (lf 57728185999369) (lf 57728185999369)) (node (lf 13758980235) (lf 8707655929791062081578) (lf 13758980235) (lf 13758980235)) (lf 132506789159081)) (node (node (lf 112711552868493) (lf 13087637548) (lf 112711552868493) (lf 112711552868493)) (node (lf 2886000655) (lf 138553498501216) (lf 2886000655) (lf 2886000655)) (lf 101553901350691461298487368) (lf 62129722695761)) (node (node (lf 15944596496389) (lf 9372080975723843518480) (lf 15944596496389) (lf 15944596496389)) (node (lf 3825655859) (lf 1062937482385784844) (lf 3825655859) (lf 3825655859)) (lf 5973385241) (lf 1711436586065690716)) (node (node (lf 8191075032088930599054) (lf 14227767324) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953460897) (lf 828753601639153702) (lf 12953460897) (lf 12953460897)) (lf 15101206689) (lf 3178789)))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 9371810767442782191646) (lf 319523) (lf 319523)) (node (lf 125907571875973) (lf 1062946279820984368) (lf 125907571875973) (lf 125907571875973)) (lf 7852597349)) (node (node (lf 84122371432581) (lf 3457393) (lf 84122371432581) (lf 84122371432581)) (node (lf 8560118009301034123400) (lf 123157785346106) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 130306960629901) (lf 68727060930667)) (node (node (lf 711647915559436422) (lf 15033983072) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737416605713) (lf 720657313366704136) (lf 35737416605713) (lf 35737416605713)) (lf 8855378520966094717072) (lf 16175145137)) (node (node (lf 10671562903) (lf 102264782405656) (lf 10671562903) (lf 10671562903)) (node (lf 12416639129) (lf 765699907113009166) (lf 12416639129) (lf 12416639129)) (lf 1810635) (lf 16980385985))) (node (node (node (lf 2483134469) (lf 3539273) (lf 2483134469) (lf 2483134469)) (node (lf 56628540137479) (lf 109962437656616) (lf 56628540137479) (lf 56628540137479)) (node (lf 8486430125394151096454) (lf 1098986071956291652) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16443547813)) (node (node (lf 2885787659) (lf 3473789) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964965) (lf 123158187999296) (lf 59926403964965) (lf 59926403964965)) (lf 131405532717199) (lf 8855504637150434525356)) (node (node (lf 97316511015053) (lf 86871082516496) (lf 97316511015053) (lf 97316511015053)) (node (lf 1080969475564830864) (lf 8560027915313891016712) (lf 1080969475564830864) (lf 1080969475564830864)) (lf 9003002018649834406036) (lf 16443547861)) (node (node (lf 101715094446217) (lf 116558433779736) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581229) (lf 936836693356052500) (lf 1581229) (lf 1581229)) (lf 8389369933) (lf 3547567))) (node (node (node (lf 1105927) (lf 3424597) (lf 1105927) (lf 1105927)) (node (lf 57727649128487) (lf 113261241024556) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107668906121) (lf 8707655926492527198244) (lf 128107668906121) (lf 128107668906121)) (lf 62129454227529)) (node (node (lf 24740957921293) (lf 1597468) (lf 24740957921293) (lf 24740957921293)) (node (lf 11611185293) (lf 9372081008709192351820) (lf 11611185293) (lf 11611185293)) (lf 53331750412305) (lf 140203907735759)) (node (node (lf 7674566190327676371080) (lf 105562780467216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16443138213) (lf 9002947931467330224136) (lf 16443138213) (lf 16443138213)) (lf 1777815) (lf 16980599027)) (node (node (lf 12550627475) (lf 11543085084) (lf 12550627475) (lf 12550627475)) (node (lf 8523309111) (lf 792723705108496420) (lf 8523309111) (lf 8523309111)) (lf 2089183) (lf 3522841))) (node (node (node (lf 40133315338247) (lf 3514795) (lf 40133315338247) (lf 40133315338247)) (node (lf 128104447402149) (lf 113261912113206) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679437) (lf 8707691961886615994416) (lf 1679437) (lf 1679437)) (lf 1049465172316979368)) (node (node (lf 7527046280383705464964) (lf 12482723875) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449436175) (lf 139654889193596) (lf 7449436175) (lf 7449436175)) (lf 114912858316945) (lf 13577312605488510992464)) (node (node (lf 10182981046450943836164) (lf 7379409281792660979736) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 828762948696850582) (lf 6493992581253686394892) (lf 828762948696850582) (lf 828762948696850582)) (lf 15101272277) (lf 2072813)) (node (node (lf 999886538786652302) (lf 16912449564) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953460897) (lf 1062940782262845478) (lf 12953460897) (lf 12953460897)) (lf 106994141370981130044981282) (lf 3309861)))) (node (node (node (node (lf 1204363) (lf 3522881) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 116558836432926) (lf 1368227) (lf 1368227)) (node (lf 7822338331541218279556) (lf 882803394237464626) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7315693637)) (node (node (lf 110512261111941) (lf 3195253) (lf 110512261111941) (lf 110512261111941)) (node (lf 3020251147) (lf 9372026955618059157562) (lf 3020251147) (lf 3020251147)) (lf 8707854109071898132620) (lf 62129722466349)) (node (node (lf 927828394321764486) (lf 16913031292) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 62126769446953) (lf 765699906710355976) (lf 62126769446953) (lf 62126769446953)) (lf 1745107) (lf 7852679219)) (node (node (lf 12282159251) (lf 8855301930079440338968) (lf 12282159251) (lf 12282159251)) (node (lf 12416524441) (lf 1071944681774759950) (lf 12416524441) (lf 12416524441)) (lf 1728667) (lf 139654889996480))) (node (node (node (lf 4630814725) (lf 3457357) (lf 4630814725) (lf 4630814725)) (node (lf 819747502366670982) (lf 138549740404776) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535120437257) (lf 1062977066146562152) (lf 44535120437257) (lf 44535120437257)) (lf 7449944167)) (node (node (lf 11476770955) (lf 3383707) (lf 11476770955) (lf 11476770955)) (node (lf 59926672416781) (lf 139650862661696) (lf 59926672416781) (lf 59926672416781)) (lf 8781650092566125297806) (lf 1957999)) (node (node (lf 114909770817679) (lf 8264916043329066860560) (lf 114909770817679) (lf 114909770817679)) (node (lf 11289920813158002606098) (lf 6789194527430081380360) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 729159) (lf 8523800631)) (node (node (lf 7969822190145161576596) (lf 9298167903037351002136) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4362559543) (lf 6494001592850987663380) (lf 4362559543) (lf 4362559543)) (lf 15101305037) (lf 3244301))) (node (node (node (lf 4764803079) (lf 3408215) (lf 4764803079) (lf 4764803079)) (node (lf 26940786647049) (lf 131952938975276) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262138234951729288) (lf 6789194543922755797030) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 108807456308923179341512744)) (node (node (lf 42334217805837) (lf 13087522846) (lf 42334217805837) (lf 42334217805837)) (node (lf 401451) (lf 139651802185806) (lf 401451) (lf 401451)) (lf 44535388905489) (lf 1144046262788374758)) (node (node (lf 7674638256168252833928) (lf 9298077826646756917264) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416491669) (lf 747685508469276684) (lf 12416491669) (lf 12416491669)) (lf 2023647) (lf 17114816699)) (node (node (lf 10478164980977407000588) (lf 12885426204) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 450591) (lf 936838893184614436) (lf 450591) (lf 450591)) (lf 12986944728738600517712) (lf 3473693))) (node (node (node (lf 40133852274697) (lf 3178857) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104447402121) (lf 123157516910646) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551661581) (lf 8707908145663846449220) (lf 59928551661581) (lf 59928551661581)) (lf 7315742763)) (node (node (lf 1171471) (lf 12885426211) (lf 1171471) (lf 1171471)) (node (lf 909327) (lf 1004417075240370184) (lf 909327) (lf 909327)) (lf 123709085573265) (lf 132507192107241)) (node (node (lf 10268876933) (lf 86871619387416) (lf 10268876933) (lf 10268876933)) (node (lf 1107986675685179542) (lf 8707628891700623392780) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 15101272217) (lf 14093884496544902529118)) (node (node (lf 106113677910161) (lf 9371702681051725103134) (lf 106113677910161) (lf 106113677910161)) (node (lf 1630403) (lf 828755800662409258) (lf 1630403) (lf 1630403)) (lf 1876163) (lf 3162411))))) (node (node (node (node (node (lf 155655) (lf 3326259) (lf 155655) (lf 155655)) (node (lf 123708011454617) (lf 7084369466302363254814) (lf 123708011454617) (lf 123708011454617)) (node (lf 97926681115941660810297348) (lf 1071950180540858410) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1892515)) (node (node (lf 79791760605864921497911300) (lf 3178861) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447385737) (lf 9371810782835944980538) (lf 128104447385737) (lf 128104447385737)) (lf 100344827939107644646129676) (lf 16846282987)) (node (node (lf 87420906365067) (lf 13423108168) (lf 87420906365067) (lf 87420906365067)) (node (lf 7583703085) (lf 107762877620292) (lf 7583703085) (lf 7583703085)) (lf 123709085556881) (lf 16175194321)) (node (node (lf 1237015) (lf 94568200896536) (lf 1237015) (lf 1237015)) (node (lf 31339772715033) (lf 8707691942095406694412) (lf 31339772715033) (lf 31339772715033)) (lf 761883) (lf 17114833137))) (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 9372080983420424912926) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302198343) (lf 1044936279357980728) (lf 5302198343) (lf 5302198343)) (lf 16443580645)) (node (node (lf 6198790635083801870468) (lf 3449251) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8633913990596238000266) (lf 109964048269376) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 100948774286038799349235726) (lf 130307900154029)) (node (node (lf 44531361882121) (lf 83572547584016) (lf 44531361882121) (lf 44531361882121)) (node (lf 132503030833297) (lf 936836692550746120) (lf 132503030833297) (lf 132503030833297)) (lf 48933972254741) (lf 1675407238955417700)) (node (node (lf 31337759285257) (lf 8855355973274968883224) (lf 31337759285257) (lf 31337759285257)) (node (lf 11585104749883086422042) (lf 738678309751390228) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 6510321749) (lf 3219847))) (node (node (node (lf 10000375941) (lf 3440975) (lf 10000375941) (lf 10000375941)) (node (lf 1384489) (lf 8855274919476792344620) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485877768) (lf 6494001601647080685604) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15638257863)) (node (node (lf 11476885643) (lf 10939924496) (lf 11476885643) (lf 11476885643)) (node (lf 95119232770189) (lf 116561923440716) (lf 95119232770189) (lf 95119232770189)) (lf 53331750412365) (lf 7449960527)) (node (node (lf 97317584773261) (lf 6863008529720864587792) (lf 97317584773261) (lf 97317584773261)) (node (lf 12550824083) (lf 7674674271766769500168) (lf 12550824083) (lf 12550824083)) (lf 581655) (lf 16577781943)) (node (node (lf 2080612379) (lf 9372080980121890029592) (lf 2080612379) (lf 2080612379)) (node (lf 4362526751) (lf 7674674278363839266836) (lf 4362526751) (lf 4362526751)) (lf 1135030266232471756) (lf 3178773))) (node (node (node (lf 13355786375) (lf 3490139) (lf 13355786375) (lf 13355786375)) (node (lf 31339370061833) (lf 7379562420672666271798) (lf 31339370061833) (lf 31339370061833)) (node (lf 99740291179273090748661770) (lf 8781587019075087368230) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 128108608430249)) (node (node (lf 112711552835723) (lf 11543085091) (lf 112711552835723) (lf 112711552835723)) (node (lf 909361) (lf 139652204838996) (lf 909361) (lf 909361)) (lf 53331750363153) (lf 1974385)) (node (node (lf 1220629) (lf 131951059927056) (lf 1220629) (lf 1220629)) (node (lf 16443023509) (lf 882793497290637324) (lf 16443023509) (lf 16443023509)) (lf 1777753) (lf 68727732084845)) (node (node (lf 1302559) (lf 1135019264605519900) (lf 1302559) (lf 1302559)) (node (lf 175926222979120) (lf 765703206855852070) (lf 175926222979120) (lf 175926222979120)) (lf 15101304993) (lf 3440927)))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 1008911880453079184) (lf 102265185058846) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 112713432342661) (lf 882802294725836848) (lf 112713432342661) (lf 112713432342661)) (lf 1990819)) (node (node (lf 92918464454791) (lf 3375473) (lf 92918464454791) (lf 92918464454791)) (node (lf 6789194545579406164104) (lf 113262180548666) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 114912724033677) (lf 15772246187)) (node (node (lf 113810124972175) (lf 13826023502) (lf 113810124972175) (lf 113810124972175)) (node (lf 7583834161) (lf 720654014831771656) (lf 7583834161) (lf 7583834161)) (lf 132505178546321) (lf 16175177937)) (node (node (lf 3691192343) (lf 9371765728147973521432) (lf 3691192343) (lf 3691192343)) (node (lf 1405154423445192728) (lf 6493920524759159963662) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 1007643) (lf 17114734785))) (node (node (node (lf 2483101701) (lf 3408201) (lf 2483101701) (lf 2483101701)) (node (lf 15369314469) (lf 9371783751342576058408) (lf 15369314469) (lf 15369314469)) (node (lf 13490512007) (lf 1044942876427747396) (lf 13490512007) (lf 13490512007)) (lf 15906676933)) (node (node (lf 7379454317793767399558) (lf 3391869) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 26941055131661) (lf 8855365002464456196160) (lf 26941055131661) (lf 26941055131661)) (lf 114912858267791) (lf 139104127590605)) (node (node (lf 10035389090457605734408) (lf 9663905808) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 864788446778294416) (lf 1098966279136378888) (lf 864788446778294416) (lf 864788446778294416)) (lf 134704470204565) (lf 16980549875)) (node (node (lf 10330573028832560988168) (lf 113259898847256) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1581243) (lf 801728704534691860) (lf 1581243) (lf 1581243)) (lf 6241820749) (lf 3326211))) (node (node (node (lf 13221666949) (lf 3244369) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241189) (lf 109962706092076) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502109321) (lf 8707628904894762926116) (lf 119310502109321) (lf 119310502109321)) (lf 16577781927)) (node (node (lf 15944059559947) (lf 10939990040) (lf 15944059559947) (lf 15944059559947)) (node (lf 97318390243469) (lf 9298239989218691383372) (lf 97318390243469) (lf 97318390243469)) (lf 62127843434569) (lf 132507192090831)) (node (node (lf 114910844559497) (lf 9297996761853464100880) (lf 114910844559497) (lf 114910844559497)) (node (lf 1466533) (lf 8560226073697495678984) (lf 1466533) (lf 1466533)) (lf 1827033) (lf 8389615723)) (node (node (lf 10671579283) (lf 11274616860) (lf 10671579283) (lf 10671579283)) (node (lf 8523358239) (lf 8781587009179482718228) (lf 8523358239) (lf 8523358239)) (lf 778271) (lf 3408153))) (node (node (node (lf 13356032135) (lf 3408225) (lf 13356032135) (lf 13356032135)) (node (lf 97318121824421) (lf 9298059833138968330294) (lf 97318121824421) (lf 97318121824421)) (node (lf 15772278987) (lf 8707691958588081111082) (lf 15772278987) (lf 15772278987)) (lf 1080992019110461640)) (node (node (lf 112711552835717) (lf 12215148598) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449436199) (lf 139653010145376) (lf 7449436199) (lf 7449436199)) (lf 114912858317001) (lf 62129722695729)) (node (node (lf 46731190542357) (lf 1080947480969052184) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772796967) (lf 1071944681640542220) (lf 31339772796967) (lf 31339772796967)) (lf 6510288969) (lf 1711436585663037532)) (node (node (lf 999887088878043286) (lf 15033171996) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1581233) (lf 882796797167697958) (lf 1581233) (lf 1581233)) (lf 8302034753247350751392) (lf 3195173)))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 109961766567966) (lf 352291) (lf 352291)) (node (lf 125908377247941) (lf 1071953479075741744) (lf 125908377247941) (lf 125908377247941)) (lf 7047258181)) (node (node (lf 92918464454789) (lf 3482023) (lf 92918464454789) (lf 92918464454789)) (node (lf 8560118009301034107016) (lf 9298167921729048674362) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8707854109071898132676) (lf 68726792478765)) (node (node (lf 7600770206283894702214) (lf 16107462768) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 62126769446957) (lf 7674512142180183867400) (lf 62126769446957) (lf 62126769446957)) (lf 8855446076609906933904) (lf 132506789224625)) (node (node (lf 10268893319) (lf 9297996766251510611992) (lf 10268893319) (lf 10268893319)) (node (lf 106115288719513) (lf 792721504877281294) (lf 106115288719513) (lf 106115288719513)) (lf 2056413) (lf 16175079617))) (node (node (node (lf 4630618117) (lf 3342667) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 116559507521576) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 1044949473497514064) (lf 1646665) (lf 1646665)) (lf 15369543845)) (node (node (lf 2885804043) (lf 3506557) (lf 2885804043) (lf 2885804043)) (node (lf 59926403964941) (lf 131954281152576) (lf 59926403964941) (lf 59926403964941)) (lf 131405532684431) (lf 9298240007368015970476)) (node (node (lf 88520417992841) (lf 9371657637358869921808) (lf 88520417992841) (lf 88520417992841)) (node (lf 8855301943827363070096) (lf 6789149491433807593480) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 9002984002601856041108) (lf 1135041812513980628)) (node (node (lf 101715631349897) (lf 9298113859841822457880) (lf 101715631349897) (lf 101715631349897)) (node (lf 2072769) (lf 1044923084413141012) (lf 2072769) (lf 2072769)) (lf 6241755165) (lf 3178761))) (node (node (node (lf 1006706695) (lf 3473749) (lf 1006706695) (lf 1006706695)) (node (lf 31338833174537) (lf 116559775957036) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262142083443769540) (lf 8560118002699601379364) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 62129453998121)) (node (node (lf 42333143965709) (lf 10603487262) (lf 42333143965709) (lf 42333143965709)) (node (lf 15906218125) (lf 131955220676686) (lf 15906218125) (lf 15906218125)) (lf 62127843434513) (lf 140203773485263)) (node (node (lf 7674638247921714299016) (lf 9371810759746200797200) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1515685) (lf 720654015100207116) (lf 1515685) (lf 1515685)) (lf 1728711) (lf 16980598971)) (node (node (lf 12550627467) (lf 12214255644) (lf 12550627467) (lf 12550627467)) (node (lf 483359) (lf 801730904363253796) (lf 483359) (lf 483359)) (lf 1826975) (lf 3375389))) (node (node (node (lf 22541666164743) (lf 3539297) (lf 22541666164743) (lf 22541666164743)) (node (lf 101716705222823) (lf 9298086854736732602422) (lf 101716705222823) (lf 101716705222823)) (node (lf 44535388921925) (lf 8707800048277673082928) (lf 44535388921925) (lf 44535388921925)) (lf 1080992019110232232)) (node (node (lf 918828891648401546) (lf 12483584058) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 319503) (lf 116008409620500) (lf 319503) (lf 319503)) (lf 123709085573321) (lf 13577312605488510795824)) (node (node (lf 10268876947) (lf 7526983234382605828120) (lf 10268876947) (lf 10268876947)) (node (lf 1107986675685277862) (lf 8707601870102859120652) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 14564368585) (lf 2072797)) (node (node (lf 88521357598865) (lf 17046683676) (lf 88521357598865) (lf 88521357598865)) (node (lf 565315) (lf 1098969579281874982) (lf 565315) (lf 565315)) (lf 1892581) (lf 3326245)))) (node (node (node (node (lf 1335435) (lf 3547567) (lf 1335435) (lf 1335435)) (node (lf 1400995) (lf 123155906297886) (lf 1400995) (lf 1400995)) (node (lf 8412634141899923931268) (lf 936846589766008882) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7315693605)) (node (node (lf 92919001391241) (lf 3277173) (lf 92919001391241) (lf 92919001391241)) (node (lf 90068884532266470469812234) (lf 138550948364346) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 8707854107422429315212) (lf 68726792233005)) (node (node (lf 927828394254614662) (lf 17046986878) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 62125695639569) (lf 792721504474628104) (lf 62125695639569) (lf 62125695639569)) (lf 1728707) (lf 9224480056519836713138)) (node (node (lf 10671546503) (lf 105563317338136) (lf 10671546503) (lf 10671546503)) (node (lf 106115288604825) (lf 1098966279539032078) (lf 106115288604825) (lf 106115288604825)) (lf 2056395) (lf 139654084690112))) (node (node (node (lf 9463472261) (lf 3490125) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981128999074) (lf 139649252048936) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729259970569) (lf 1071984265401319528) (lf 57729259970569) (lf 57729259970569)) (lf 7047274535)) (node (node (lf 13624254603) (lf 3408255) (lf 13624254603) (lf 13624254603)) (node (lf 59926403915789) (lf 131954818023496) (lf 59926403915789) (lf 59926403915789)) (lf 8781650092566125265038) (lf 62129856897103)) (node (node (lf 114910844559503) (lf 8855211853688846254096) (lf 114910844559503) (lf 114910844559503)) (node (lf 11289920815357025861650) (lf 7674638242969750470664) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 729111) (lf 17114783987)) (node (node (lf 7969822186296669536392) (lf 131951596797976) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 532539) (lf 6494019607249497178132) (lf 532539) (lf 532539)) (lf 16980386013) (lf 3375377))) (node (node (node (lf 2617368583) (lf 3473751) (lf 2617368583) (lf 2617368583)) (node (lf 57727649128485) (lf 138550008840236) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443769480) (lf 7674638259462424887334) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 13282128667113555558440)) (node (node (lf 80999653353768227677749252) (lf 1008898686447255592) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449485355) (lf 123159530176596) (lf 7449485355) (lf 7449485355)) (lf 62128917192781) (lf 1080995317913796814)) (node (node (lf 1204243) (lf 9371864802941729341456) (lf 1204243) (lf 1204243)) (node (lf 16443187349) (lf 765699906978791436) (lf 16443187349) (lf 16443187349)) (lf 2023623) (lf 16846315707)) (node (node (lf 1279072873654468628) (lf 13422362652) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1040439) (lf 1044925284241702948) (lf 1040439) (lf 1040439)) (lf 1585320401457348696) (lf 3490077))) (node (node (node (lf 40134926016521) (lf 3211625) (lf 40134926016521) (lf 40134926016521)) (node (lf 101716705222821) (lf 131953610063926) (lf 101716705222821) (lf 101716705222821)) (node (lf 100344827939109294114947140) (lf 8781713142954398154832) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040960235)) (node (node (lf 2080514063) (lf 12886237248) (lf 2080514063) (lf 2080514063)) (node (lf 1450033) (lf 90170691575844) (lf 1450033) (lf 1450033)) (lf 132505178595473) (lf 16175194349)) (node (node (lf 117108257235077) (lf 9297870665461944008728) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107986125593821334) (lf 6789194529629104635916) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 14564270233) (lf 17114816759)) (node (node (lf 123705863954577) (lf 6862963501421172195358) (lf 123705863954577) (lf 123705863954577)) (node (lf 1663171) (lf 882798996190953514) (lf 1663171) (lf 1663171)) (lf 1876131) (lf 3457325))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178809) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454609) (lf 100066161770526) (lf 123708011454609) (lf 123708011454609)) (node (lf 97926681115943859833552900) (lf 1098971778305130538) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1990891)) (node (node (lf 79791760605869319544422404) (lf 3309933) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101716705222793) (lf 109963645616186) (lf 101716705222793) (lf 101716705222793)) (lf 100344827939109294114897932) (lf 16040943819)) (node (node (lf 113809185431691) (lf 13423370312) (lf 113809185431691) (lf 113809185431691)) (node (lf 4362477609) (lf 129756533358700) (lf 4362477609) (lf 4362477609)) (lf 132505178579089) (lf 16175194289)) (node (node (lf 1677910035) (lf 7527091320773662916632) (lf 1677910035) (lf 1677910035)) (node (lf 35737953443865) (lf 8707745985290935238668) (lf 35737953443865) (lf 35737953443865)) (lf 680011) (lf 17114833121))) (node (node (node (lf 1089541) (lf 3293509) (lf 1089541) (lf 1089541)) (node (lf 10773348921001831055364) (lf 94569274638376) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4899528711) (lf 1062950677867495480) (lf 4899528711) (lf 4899528711)) (lf 15638241477)) (node (node (lf 7379382255801213173892) (lf 3187075) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053944578863022218) (lf 8855355995265201438784) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 100949364644900102929465358) (lf 132507057823949)) (node (node (lf 10035244958226898321416) (lf 774698303697944592) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 106114751733905) (lf 1044923083607834632) (lf 106114751733905) (lf 106114751733905)) (lf 64327135043605) (lf 1675403390463279188)) (node (node (lf 10330428896601853558792) (lf 112160387203096) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12550824107) (lf 747685509006147604) (lf 12550824107) (lf 12550824107)) (lf 6510321741) (lf 3227907))) (node (node (node (lf 11074117765) (lf 3457359) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663461) (lf 102266124582956) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485861384) (lf 6789149506826970382372) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15638257831)) (node (node (lf 13624500363) (lf 13087408144) (lf 13624500363) (lf 13624500363)) (node (lf 11611234445) (lf 123158993305676) (lf 11611234445) (lf 11611234445)) (lf 62127843434573) (lf 8523735119)) (node (node (lf 114909770817677) (lf 100065222246416) (lf 114909770817677) (lf 114909770817677)) (node (lf 16308986035) (lf 8560117987306438590472) (lf 16308986035) (lf 16308986035)) (lf 974871) (lf 1144050111280365750)) (node (node (lf 1946378259) (lf 10603446300) (lf 1946378259) (lf 1946378259)) (node (lf 8523358263) (lf 8707691946493453205524) (lf 8523358263) (lf 8523358263)) (lf 794719) (lf 3277077))) (node (node (node (lf 10134610055) (lf 3539291) (lf 10134610055) (lf 10134610055)) (node (lf 57728186064937) (lf 105565330604086) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893214411) (lf 8781713119864653971494) (lf 13893214411) (lf 13893214411)) (lf 132506789388457)) (node (node (lf 95117487743109) (lf 11544059948) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449485327) (lf 131956428636256) (lf 7449485327) (lf 7449485327)) (lf 62127843385361) (lf 62129856946281)) (node (node (lf 15944596496403) (lf 138548129792016) (lf 15944596496403) (lf 15944596496403)) (node (lf 1098979476094877844) (lf 936836692819181580) (lf 1098979476094877844) (lf 1098979476094877844)) (lf 6510288981) (lf 1711436586065756268)) (node (node (lf 10551960965571011592206) (lf 1080977167783411740) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953526449) (lf 792724804620124198) (lf 12953526449) (lf 12953526449)) (lf 15101272273) (lf 3473695)))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 1008911880453030032) (lf 9297996769550045495326) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 125908377215173) (lf 936845490254381104) (lf 125908377215173) (lf 125908377215173)) (lf 8929278100447367282850)) (node (node (lf 92919001325703) (lf 3408241) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118009301034123428) (lf 116560715481146) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 130306155323533) (lf 9224444023324234301610)) (node (node (lf 113810124955787) (lf 14228676692) (lf 113810124955787) (lf 113810124955787)) (node (lf 7583703057) (lf 7674485120582419595272) (lf 7583703057) (lf 7583703057)) (lf 132506252353681) (lf 16175177905)) (node (node (lf 3691241495) (lf 7822257240352062128152) (lf 3691241495) (lf 3691241495)) (node (lf 1405158271937216536) (lf 738678309348737038) (lf 1405158271937216536) (lf 1405158271937216536)) (lf 104576584825608356753915930) (lf 17114603713))) (node (node (node (lf 4630585349) (lf 3424585) (lf 4630585349) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 7379562412976084877352) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503843527) (lf 1062957274937262148) (lf 15503843527) (lf 15503843527)) (lf 15906676901)) (node (node (lf 7379454317793767399556) (lf 3416479) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926672416811) (lf 113262583201856) (lf 59926672416811) (lf 59926672416811)) (lf 131405666967695) (lf 130307497500845)) (node (node (lf 79724190736521) (lf 1134986279256293392) (lf 79724190736521) (lf 79724190736521)) (node (lf 1080969475564863656) (lf 6789140484234552836104) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 9003002018649834406084) (lf 16443662549)) (node (node (lf 10330573028832560971784) (lf 9371873814539030609944) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1532077) (lf 828750302298963988) (lf 1532077) (lf 1532077)) (lf 8389369941) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3375445) (lf 13221798021) (lf 13221798021)) (node (lf 31339370061863) (lf 112161729380396) (lf 31339370061863) (lf 31339370061863)) (node (lf 128106595131529) (lf 6789194542823244169252) (lf 128106595131529) (lf 128106595131529)) (lf 15503777959)) (node (node (lf 24740957888523) (lf 13087473688) (lf 24740957888523) (lf 24740957888523)) (node (lf 11879686285) (lf 138552156323916) (lf 11879686285) (lf 11879686285)) (lf 44535523123217) (lf 140203907735783)) (node (node (lf 114910844690577) (lf 9371783738148436525072) (lf 114910844690577) (lf 114910844690577)) (node (lf 1466517) (lf 8707800026287440527368) (lf 1466517) (lf 1466517)) (lf 1777863) (lf 8389615675)) (node (node (lf 10671579275) (lf 918828887084204060) (lf 10671579275) (lf 10671579275)) (node (lf 483383) (lf 747687708834709540) (lf 483383) (lf 483383)) (lf 1843423) (lf 3424537))) (node (node (node (lf 7305658333200028598407) (lf 3440993) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168335525) (lf 112162400469046) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893197963) (lf 8781713122063677227050) (lf 13893197963) (lf 13893197963)) (lf 1080992019110461608)) (node (node (lf 774698310208405636) (lf 13087719478) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 352271) (lf 138554572243056) (lf 352271) (lf 352271)) (lf 123709085573325) (lf 62129722499121)) (node (node (lf 46731190509573) (lf 10200776728) (lf 46731190509573) (lf 46731190509573)) (node (lf 3825655847) (lf 1098966279404814348) (lf 3825655847) (lf 3825655847)) (lf 6510288921) (lf 16980599021)) (node (node (lf 999887088878043278) (lf 16107044892) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1581217) (lf 936839992696242214) (lf 1581217) (lf 1581217)) (lf 843877) (lf 3227941)))) (node (node (node (node (lf 1335431) (lf 3473729) (lf 1335431) (lf 1335431)) (node (lf 417827) (lf 112160789856286) (lf 417827) (lf 417827)) (node (lf 117111747289221) (lf 1098975076840013872) (lf 117111747289221) (lf 117111747289221)) (lf 7047258149)) (node (node (lf 110510650499205) (lf 3506545) (lf 110510650499205) (lf 110510650499205)) (node (lf 1400875) (lf 131953878499386) (lf 1400875) (lf 1400875)) (lf 8117504253868195217548) (lf 68727060930637)) (node (node (lf 927820697673220230) (lf 16107724912) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 62125695672337) (lf 738678308946083848) (lf 62125695672337) (lf 62125695672337)) (lf 696403) (lf 16174948529)) (node (node (lf 12282175639) (lf 9371783742546483036184) (lf 12282175639) (lf 12282175639)) (node (lf 101717107875993) (lf 936836692953399310) (lf 101717107875993) (lf 101717107875993)) (lf 1810587) (lf 139654890127584))) (node (node (node (lf 2483200005) (lf 3375437) (lf 2483200005) (lf 2483200005)) (node (lf 100616656707719) (lf 123156577386536) (lf 100616656707719) (lf 100616656707719)) (node (lf 40136939708425) (lf 1062963872007028816) (lf 40136939708425) (lf 40136939708425)) (lf 9003074085041038983332)) (node (node (lf 9597722763) (lf 3539325) (lf 9597722763) (lf 9597722763)) (node (lf 26941055082509) (lf 9298239982621621616704) (lf 26941055082509) (lf 26941055082509)) (lf 8781650092566125297862) (lf 9298226494919463764140)) (node (node (lf 97316511015049) (lf 92368640737296) (lf 97316511015049) (lf 97316511015049)) (node (lf 1466419) (lf 7674593206973476683784) (lf 1466419) (lf 1466419)) (lf 9003002017000365523092) (lf 2023543)) (node (node (lf 6789122479188201341064) (lf 8855446045267516456984) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2072749) (lf 1062937482922655764) (lf 2072749) (lf 2072749)) (lf 8389369885) (lf 3293449))) (node (node (node (lf 1543577607) (lf 3490133) (lf 1543577607) (lf 1543577607)) (node (lf 57728185999399) (lf 8855446056262632734764) (lf 57728185999399) (lf 57728185999399)) (node (lf 7969930299079227113608) (lf 8707691955289546227748) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 13282160193960349040712)) (node (node (lf 42334217707533) (lf 10940039198) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707655931444491223180) (lf 9298239990318203011150) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 53331750395977) (lf 140203773452495)) (node (node (lf 7674638256168252850316) (lf 109960827043856) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1515669) (lf 720657313635139596) (lf 1515669) (lf 1515669)) (lf 2023635) (lf 17114816755)) (node (node (lf 837756402512576650) (lf 12482723868) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1040443) (lf 828752502127525924) (lf 1040443) (lf 1040443)) (lf 1843297) (lf 3391773))) (node (node (node (lf 13745036271621) (lf 3162467) (lf 13745036271621) (lf 13745036271621)) (node (lf 97318121824393) (lf 116560447045686) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928820162629) (lf 8781713125362212110384) (lf 59928820162629) (lf 59928820162629)) (lf 1080992018976014504)) (node (node (lf 918828891447050372) (lf 12482797626) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 909351) (lf 666607518017028104) (lf 909351) (lf 909351)) (lf 132505178595529) (lf 13577312605488242360368)) (node (node (lf 117108257235091) (lf 7600770210677578252312) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107986675685277846) (lf 6494001588452941152268) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 14564368537) (lf 16980484317)) (node (node (lf 106113677910169) (lf 6862945487022662680606) (lf 106113677910169) (lf 106113677910169)) (node (lf 614467) (lf 792727003643379754) (lf 614467) (lf 614467)) (lf 1925349) (lf 3162407)))) (node (node (node (node (lf 1597579) (lf 3178821) (lf 1597579) (lf 1597579)) (node (lf 1466531) (lf 131951999451166) (lf 1466531) (lf 1466531)) (node (lf 8412670170696942895236) (lf 1044932980823097394) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7852564549)) (node (node (lf 110511187435657) (lf 3309941) (lf 110511187435657) (lf 110511187435657)) (node (lf 837764100167843978) (lf 139650460008506) (lf 837764100167843978) (lf 837764100167843978)) (lf 8707854109071898083468) (lf 110016824881924623630630988)) (node (node (lf 1187857) (lf 17047249022) (lf 1187857) (lf 1187857)) (node (lf 62126769446929) (lf 801728703729385480) (lf 62126769446929) (lf 62126769446929)) (lf 1990867) (lf 2007157)) (node (node (lf 12282224791) (lf 7600959361861928157208) (lf 12282224791) (lf 12282224791)) (node (lf 864792845495894168) (lf 8781532962685419290638) (lf 864792845495894168) (lf 864792845495894168)) (lf 1663131) (lf 138554573062336))) (node (node (node (lf 10000343173) (lf 3539277) (lf 10000343173) (lf 10000343173)) (node (lf 1035920284480454790) (lf 6863008545114027376684) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729796874249) (lf 1099005863165591656) (lf 57729796874249) (lf 57729796874249)) (lf 7449927751)) (node (node (lf 10403045515) (lf 3473791) (lf 10403045515) (lf 10403045515)) (node (lf 11068532859376786292748) (lf 9298239987019668127816) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 8781650092016033906830) (lf 69826572574799)) (node (node (lf 88520417976457) (lf 94567664025616) (lf 88520417976457) (lf 88520417976457)) (node (lf 12550856883) (lf 8560081958509419560968) (lf 12550856883) (lf 12550856883)) (lf 680007) (lf 16577880247)) (node (node (lf 7969822190145161576584) (lf 9298239960631389061144) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4362559519) (lf 7674638249566820237332) (lf 4362559519) (lf 4362559519)) (lf 14832804045) (lf 3408145))) (node (node (node (lf 9597689991) (lf 3490135) (lf 9597689991) (lf 9597689991)) (node (lf 31338833158153) (lf 139649520484396) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262142083443753096) (lf 8560081975002093977638) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 13282160193960348811304)) (node (node (lf 81000834017446539126980612) (lf 13087604776) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 401447) (lf 131955623329876) (lf 401447) (lf 401447)) (lf 53331750395921) (lf 1144046262788374734)) (node (node (lf 3422724115) (lf 113259361976336) (lf 3422724115) (lf 3422724115)) (node (lf 1351829) (lf 792721504743063564) (lf 1351829) (lf 1351829)) (lf 1630359) (lf 16846250171)) (node (node (lf 1279072873654468620) (lf 954875276826345500) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8523276319) (lf 1062939682751217700) (lf 8523276319) (lf 8523276319)) (lf 1585320401457348688) (lf 3522845))) (node (node (node (lf 40134926082057) (lf 3260777) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121808009) (lf 138550679928886) (lf 97318121808009) (lf 97318121808009)) (lf 100344237589254090412032012) (lf 16846266603)) (node (node (lf 43432789811215) (lf 13087801408) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288703017) (lf 90170691674148) (lf 3288703017) (lf 3288703017)) (lf 123709085556937) (lf 132507192107185)) (node (node (lf 14295441557) (lf 9371657641756916432920) (lf 14295441557) (lf 14295441557)) (node (lf 1515577) (lf 7674638245168773726220) (lf 1515577) (lf 1515577)) (lf 1008925627771322520) (lf 17114816751)) (node (node (lf 123708011454623) (lf 94568603549726) (lf 123708011454623) (lf 123708011454623)) (node (lf 1613893) (lf 936842191719497770) (lf 1613893) (lf 1613893)) (lf 1925351) (lf 3522861))))))
set_option maxRecDepth 524288 in
private def p22227 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14be204852e969b146c297487190e621c25a4c1cb03b92ce60ee80af8d061f32056c0ad001202ba3f0c16d0a2e1f8259bc74f0ed12c5636586cf0c1d2c3e2ea8afb833e07b245cc1cf020a07aa44ec8bb1171221619f837690a7067c64248518ade1772413c7c90ed1202645788ac8ff721b464147ef90a222bc41647ed914a214a3f0c52b0faf214c45287d903b91f2664888ac8f471c7c3b4476f99260772341c8af0fad1a060cb864f8e860dda30bc74b0ed1124e0ee87e111761f52248c19319090fce2e78cb287d7073c0f643a78b7e1024298438b8c9e19342b142f58c1617fc031823e85c7011407b42c98c4619ba152c21d01760b1c15242c1826603ba07cc68301760b24152403380662cf407c82db167103e607c8033167a087c17282e3196d03e607c87a2844b191c66a40f980661a0207ac0c50b45037607a800b01f100ce1f9803281631c4c197403381622ce40198b2505de0bc45878b51027202ce383833081630e9c17a838b048a0b041f6834b168a2d341a88b53069e2c543fd87f1111622743f788a30f761fb4454887d101200cc06e80b305862cc458a803700660cc40588cbf161503761618b310c2e0ee43b1872b02da0892059c2c31662185c37287070cb218ec5a840b1806602c459c80b30f920372058c033043e0a7c19880b109250b0617a824505862cc41c58b4d0c2e1fec3f98869104e00cc10f82c1169e0fac59c82b116161c3c3b986b506a20d3c239849116910fae34182a0871700cc10f827919bd0bd617a834b168a0b0c598826107162d3217ac03305862cc457c8afb05ea2ce444282b305622d3c5858b2507d6051419a83b90d521dbc07a48858066289a3fdc2c3166208441a8834f16a62c543108037044d0bd6019821f053e0a8417a80130bfe08fc59b43f387e62c921c5c2c3166200cc1a58b45043e09141248b370c8e0a74587838b05de2ce21c5c29f002608fa160c2c316620acc15e8b3919b62c2a112c38f07860e32019cce9166e33ac034822500650a763238279198908961a58b45043e0b0c598824504c2221411f403385822ce41678b0b01660b0c598803305a22d3c33d861d0552084411287eb0fda229c45487fb10120a741e783bd06960e2c5a24ceb85822ce41778b0e99d30b041748b3899cf15d43b8853299cb16e42994ce381820a8a5a5c3f508f6101a5a4cb4b1691338643488268927047c06e44898912124c2d14cdf85ea2cda66ec7130cdd336e05d829e99b310b401248a187ea149c20247af8aea158a165c7af11410b0e1618b3905961a0266bc67d0d6107560ea81d30049335603482428f431e84003476f8eee1dbc63f4cd3913622a443e4ccf87ea187c29384069003057c38d82a907ea187c2938cc7080e11cc06d86b70ec6333a3e9c8a710011ece0d687b30fa533462ce849a999f1ca40b987ab8f56227a210c3f908413336036856299972094664c88b1139331e38d87a9904a1ea444e8726998b01a411f4cb796a22c3c06086de910b191c5a647f7914e1fda3d2c6410cdd1a8644286a08c930fec03584b50c9210ca161c2cb167a086417282e316a22c3c34480c105860a8a3d1c3a716711a0616d8b3c8cff19fc34085a288bf06841bd43a38ee61ada165c45f05960e8c3d142cb84da0b2c10c8215042e2ce45a187a5045e17d42fb823d067e0a823d2c009001608fc2ff82a2874709b4165821907420e8c59c82a1053e17dc005822e87470e8c3d247a386aa2d143d1836b0f491e8e1af82cb08be09b465d8b4906c20d3458a8b530a4e187c5a1871b067220043d188990e4d0ce60af833885eb0ba459c82f705ea32da22fc45f06c22d4a661c801114e201a401c3f9009e18d420e47f987f2013c31a841e8f93047c198445f88be2cda3d5c7ab0f91117e22f87a5869a2d0a22fc21306be2c541658355168a057c38d836d067620043d1889908be32ec5a4861f0a4e1c9a22fc2cb06aa2d141b682130e360d7c58a815f0676200c3d287f910021e8c43d8807048a0a045a686130c7a117c1c5865900ba2c941f186e5161e04e41984cc19152200a24fc21704ae0db424f4cbf828a2c9224fc45f000a0cea24cc49f0b26126265ec46b0935208e4518822997708640278635045d32e634680c7054932de5878b51018232d634482a2996716e42b985ec8d730b5435ac6b50bee1ae2658c7bd195f22ec3f0411b8b3e125a08cc1190026046a5a5c3f50076101c2018b4b0872149c58a4b4b96a610e45a54cad944e19545264cab85260a34314866c8cef19dc50a4ca98b9e15e428585ec8cef27e432a8a1e8ceb19dc2fa8674994f173c28d85730ac532962e784ef08ce12e2646c5d11919328e34486dc99431a2c151475f8ebe1d743074c9f991607cc64ec1cf0049117e31e823488b3117c2a784588d0b1a1c34285a2993715f40de46618afa06fa32fc8af10a117be33085ef0cbd03260e780c8993316c42948c9783b6214c45287d8992b16ac0ed85db19271f5c648c8af10d92126231847e8f631ec44244c8f8ba210ac23384ed0971323621584bc8dc3119c24a46df8d120a9a0e0c6e10bfe1b7a0dbc1c10aa606da1d4c3a9018a0a92645c199039a07ca644c6d5022d321e312866c990b07440f64c838b8e159c2d285dc9903169c26f847e8bc3171c274856f0bc131fe05c80bd0b45) (ReplayFast.packedGroup 6 0x34062518d01095136a645182948fcb1f3c3f24da7914a110a327c19f0c9d36961ff81650a61368e2a281ac9b43032c24e4d9f8e861e0a6cec4831b3720ec3ed4d9980be029a6cbc8470fcd36563a584a89b27010c01e84989b23162c23f4d8f808a03ba6c6c4690c1d362e39f83430e391b362c484a888db183c23686cd096d359e0e881f29117066c6b34845818232d23f2c7e5108a222a6c4c5450885350638f8d409b0f1a1425984709b0b11ac24b4d83884a12926c0c043083535fe45180a69afb0c3c0954d7b88d2168a6bcc0b701ed22560d088949aef06240e281e69aeb16ac2ee81c51ae721ac65781e69ae3197c43685dc90ab1004294847d107621526b7c86d0bb511062d68401088214a244bc4a30de61ec63d888969adb06640124d6b9a4a1da26b4c6970de922c645887689acf0d040b14d618c6210725e4c401179133be23384b699db118c2524ceb8332058a373c6e70945337e2ba8b4e99ab16dc59b4c9f87420ee264cc135012a21da22fc23708bd325623184a2969716ac6b248bb867e0dca457c5890ed51e9e026841c81bf1e9c06f48a988ce12e2453c7a1100d1eee35f84a28f4f1e9c3dd48a3807e010c298489b82ca14d244ac19b0049222e2e48d609113067c6764883833e33ba43cc5c719bd1f862d887e090ef175464f48738a2e3262434c5c71929219e27b8cd4897b174425e481d8b8e33aa3bdc61b16950ce610b83388677085c19d433d842e0cf2201c3f5080510161fa8404880f0fd420344a58b921292295c5170a55177e2e385de83cf17340f344a98b961dea253c5c90951128e2e484a2844f172425342118422089a3ffc81d0ffd217e439885e906b21cc41a47dd90e61f72418c87310611e9e45187a690bb22a444d48219152208241dc89510751ff644a87fc8f8322543e0485b915e216a41cc8af1071203e45d885c901b22ec4064465901e1192432c80f110520a640788288f6f21a43db480b9116202a3e3c88b0f8d17ce45385f28f43229c3d04863914e22222f9c8770be5218643c85f28b1f219c2c7485f90ca163a42ec8610b1d216e431858e8a9321742a4483590be15223d6c85b0a91119641a8464800f1eb400347a78f4e001a11ac63d0427084c11a45d98b8e17626b2c56f0bb7171c2ed452f8aea16fc2974ce98b9e33a269ec57d1a790fae2ea83ea999f00e4667422584360892671c21d19c5331610d8cc49943192c6514b31843a328236fc21d0dbd107e1fc841e8e3b147c38e43a9843a0ea20b1c52102c508be10c822e8483086c12042438436090a14fc21d053d17b62e785ec847f086c11f423d843608f211dc21b047514de28d85368a63146c29845358a3614d2238c3fd08e1106e1fc841a883b0fe420e44b98ba212e2219c3fb08650a9e10e82a68543087415042a3843a0a8a25dc5d1097512de2e884b6897f174425f47838ba61e0a161c2c316612d0e0198b428693087c1a441f18baa07c20f5c5d503d507b62ea81ec83df17540f74d1f8af2347a659c73d196503e610e80f8853b086c14e4cb9843a32e2645c5d5191507ce2ea81f29ac71a5c6134d6183ce162c2524d5f88ce126a6aec03d0149356e2e88d598856158a45cc5d51171355e0cf83769aab1184065849a9a3f173c2dd84ff0bd92d262e383851a3d22462db8b48905f22444174d53916a20f6439883c8fdf215c45a44418fde1102428c5c710a1354608281090049353e285832f1a5935360c98c848bbb171c2ee4d4b9672069a6a4c1f90375351e0fc88528923173c0fc84909a170e4c0bf8d0a9a8b16c40b68b489a870ef45234d4182ca2d3a452c8a5105d34fe43a8b490fbf20743ef4d3d832607d404f81b896a7175421584f916a514ce2bb85329a7703a401245298a2e14a269cc0d503bd34de34188129a6b10942224d3390821ef2448c8a5112114ce3988532996b087465a4d3188d6168a697c16503b933562158cd49a5b15f404f815b02b202dc07b8049008a115c2af81b89a571a0c3df485790e6215a694c12d0f8720743e14d2780d6045a420c8bb108106be01e80ee834f06bc29e81a69a4b16342c181dc9a471f3c40a452f8a3614ba690c0d5099204a21d3c51b074d224e44a88929a3f063466f4d1d867e345268dc41900a12df605d8b7c99cf146c2e08ce699f715ac67d45338a3617042994307860e0f9268cc4f71919345e0b681dc9a2b0e4c3404d138a3614ca0bcc18102f20092688c5d5033e07440f94d0f8abe15741bb437588ce168a1b9c3730ac20dd2686c7dd10e622d2685c1971a1315dc0dd48538baa214a57dc4af023116462cb859115f5341e04f86609a0b15f40dd4859917621642a44d038e7a1d04307481b903a206a680c8bf108f22544234cff80f62c8267ec07b035933ee0b681aa99f303545b54cf7873206da299c17f0a6533d635a8c128bb315b427185d899e7147c2d146718c8e19c225ec4fd097933c603d81a8990b17546424cef8baa33b402f81f099db175458783eb039a0092675c56d09ca176a2adc55b0ac23212428c5ab10a1339628d8ce48fd320743f44ce98b7614142f64cdf8b5615bc4288cdb835621bc3e7c8a50f9d22b645788ad0ed5335636984b6997f1d643ab860e996f006c07b4cb38a3e1d5c38e4c918ba61d6c3c14b53821a12e25a8c51b0b7e14ca5a7c51b0a65)) (q (ReplayFast.packedGroup 6 0x309a2c1c5831b993b2e34b876698f317ac63c46638cc6199c65f434587f614742b140e181c2039c0124163868a058a764c5f70bfe19ca0b1c19102c5371e2a88dc69d6f087c10d837898db10b4037445d813e3adc636408b88ba115c31384208113017c01e80a880030224000808a9ce3065c7384ec7832e02741cb81be9d8b0e6c6dc4ec38af213d42f64ec183e207bc2a985970bd93afe27d85ed0a9e154c25c859f03d5382e2d68e0a9c2716cc7094d398b6a34e2505c3c71415372e2d58dca8a5b18c42964d5d84ee3572164c641059139360c98e4c858b02ec16240c181820a7a433c5d310cd1dee01a877a9d3715cc74d4347868e32ca75ec337074a0a5c1a682d68f5f146c3d74ebb899610942514d878b46030c6c348858e862212219c065089210ca3aac1d10baa1d542e185a29d7307440f54d7d80f635f275bc6030bf619cc74e866e9d6b141c24b4eb38ae616e45a646db87fa18241fd860309f61b6a758c3f907fa16ec28284949d5f0fe41fd86030bf615e4285845508ae02843374ead8a023a8a755c3f90aee05fc2984ea9880231ea36dc6db096d3a9e36d84be9d4b09fc1174e9d8a1a3a8a636c3f907f615f422d4909921231b415c8c6892130aac1598c729207174c28e83fb12031d0c74e44d79202131426b89029203242426589009d470fe41fd809f0afa115a750c4fd07fa0fec6f145a58b4a390c6f24e9f85023a4274ec1970ac520be0cf837a8df30c1463546e7899a34d441786f888df041c23784b8888310942da8571080205b42948441109e21043734d6989c235a274dc5b90a6114b6296841e8fc315ac3f0476d862e3a623b3c7670b061db274cc6990de928fe1ef83d9147d253e4368de49293253c1e8894894030f545004e9795761b1c5574e95853e0a840058e949abb05046ae4e958bee08ba749c0bb053d3a463148e8f808e08ba19ec71b06793a361d8879a9d1718a41428041045d3a2613d8e88950b03940124a13950a284a530c3d914c13a26323806304813a1e1a683769d0b01a411d49e78d8e1b044f34e8380c608fa740c063047539fe323823e9cfb01540424e7b86820dda551c56d154539e61c883769cef188438d872494170f7c1e98a0a950b0f445424e7584ee018c325823e9ce701641094e71872606fa352c6a50c1d39be06086de9bcb159c6f24e6d8c9633124fec3d707c227f2735c06d00d212e2734c44b1005399e04288290f7139962bd820319d1398e21284cb0949398636184d1044d1bee03081b10df51b46368842f096d397e2df846709e21a9c20a84949cbb113c3138043083d396e2b684cb0bb531760b080bf00490b9e17382f918b939660348e309caf067c0fd81f0858b0b1402380f69cab003c00e80ee995b32b452d46fb807e02aa164c6fb0591394e0eb85a29ca3005c00c8d029c9f1f0c43a4e4d83ee07b2725c9d701a6252a724c7cd0d060762721cc9303bd35be3418d6e8d130a6472143a999721a241d485a298c331841598c449c8f1a24150408f8132023c0124e4585662eda721c2ff189536f663f8e2301dd16162da80db03c1078e3258dbc83b307642c281e29c7f0a6471f4e41844e16042ed4e3f86062fda71ec5a70bb538ee2d384dd0bb538e602585369c6f012c02785309c6b180c30486dc9c6717dc36e4e3184861d0432587829c5f10240e64e2d87fe111a715c31716bd38a605788909c4f322c71381f310ee167c21884b89c4f157c0ce84b908de0092712c59f03e50e9e2ba83a69c47011402485309c4306646a88c9d833207c40f7819d1939025604a808d0049387e05b81169c3b15bc2ee4e1b83a207ba707c431021612e20e6c0a11c1d06660e6819903d935c62d28d7099d707346754e1990da2142703c463044d35b60c68e0690ab06746b647bb89b2118c21287ba8dcf136423186e710a9385e3638b9a9c2b1a443b54e138d2e1d3c3b5485f90be22d2708c69d0ed5383e335850d08b119162bf86438c8a190c2b14e0d936615bc56e41ab831a06aa705c4010a511fbe3f786169c1316bc2d98ac49c0f06245034e05839616dc0ef4e0389d2177a700c0a3072e065c3304b39967206a23fdc6830ff521e60b688789bff191c1214dfd8016029a6fdc56910a937e621288349bef1e3c52f4df59052001a3b7c16d0b6207143b788509be7324c4284d979b2e129a6f8c4f1097535760318d5c9bdf0ff42d14ded8206079a6f5c07d025537a60658de787fe125a6f2c5a50bb5378e36984b69bc315840f946698d1a031c15146658cca19a4307486190c233842014ddf8cd2102c22a4dad81fe36b41134ddd81fe079a4e7c697139d1b5e36b86d50c1d376e0e7810f03d536ae6d580fb03e1376621985629baf03fc6c14dd58d220ffc24e46e99a421ba42414dd3832a02a26e8c0b701dd373e21584b69ad71a0c4048d6a9b9b16242414dcb838a07726e4c463101d371e2b081ba9b8b167c24d4dc3884a32526e0c10b004935c66b8852a9b7f107c316849a9b7b01a412146e189e21b82350c5f30d4136ee43d86589b7302740db4db78a9e157c0de446588ca001a6dac635084130d661a8bef049a2f6a6d9c561037d36c60c981be9b5f1afc25382270a8a36b62c581e69b572274420874b0d7e12a42a184a68d6719f435948c180c60a3a41ac5cb031a1cec41a88c10951) (q (ReplayFast.packedGroup 6 0x4c00580a49f4b057c0b84fa38e360cea310c621006e0842739c36d1ce53e8612482109f3f067c6cf85a103e506ae1c181aa99fb15c467e4f6b909e1a326c2c697061a3b3a3ddc05f1c3d164e34b85b70e961eec456884288ff16d46728eb302ca0ffc23f81d882fb13ec2c94177813e15f42df8409074e14040be845702ee33640718d849ba706ec6e981b68f5706dc20e83f285a70b4c748472982be149c38d81710f561ca20ebc1711ed6101a02dc05b010d05860b081d69f3b07146b985de9f371a0c43685de9f3305fc0db4cf78402027c67b4f9783fa32a27c7c5a71c9f393c09447a38f4633927c6cf8d1f1d39ce3fb87d31ce617c419d4f959926224262ec1bf0376017c01f8c5c9f27371c1bb4e5981d2056a6b7c5b301aa35bc7024c658c2218f421f86eb0cb50b960bc8ce485bf0b7c1728c64888b14f42a284449c6338c472c819d03e5344e2bb8d129f231f54455889119aa3d360b28f4c84a7313c62a8253188d3e3e5e98bd704ce2f727c6cf8d04ba09646124f8d982209846054f8b97c62e942938bd89bb30e2c6ec468b8d160a822d3c5a709be177a7c4c5c90b4e3722690cd331a4135f62738d7c8d9b129c11385430d99164e086880103fa164c2cb84b91e8f157c0f547e3872a341a374c463099203fc2da80d5038a079c7a387e30fce20e43e086e89f0f064c0fc81f09f0b00a4308847b1f0710f42014f8187da302a7bfc2011d8d3df60318277047d39060d083769b5b21046578dac9bd70c646f5453b8fce3904423853b094d3dee4368ebf9012382e2d48f68900307f475f468d8ad2382a044c12f0111031e34680c6806b00d44004dbd8a3636f2220c4c708813de62728abc8d1f11a43474f4781fe3d1c11347098e221c2424c4f778e961daa7bac079070a06b276ac4f91da93dce1c882949ee30c2409546ad8d5a1b5a6adc57d1ab537be28e8dee9be31b4c6f84f6f8d56126a28ac49d0932119c28a4c9b8122326a7b6c7c90ed53dae3e388249ed31d3c7b3c6990ed53d9603881bc9ec719ac22a4df188ce37c272fc51b0ba2119c27886d11cbd0dd62e8837499e7105c29846e18ba2119c27886d10dc21a9c3518cf29b5f03fc6d74efb904221f26d6c0ff1b5a15142534dcf81fa35f2276c46709da373a72fce5f1df533ce307875f19e539063f38caf108e21ac7204de388ce13c46f14e5b88ce219a6d3c4cb1b4e396a797c39b1e5d10be21785629ec3157c045804d08ad36ce2a88db2832306440ba81b89ebf05b42954f4f81963d3a7aec4170a6d3d6e016861d042114b6026852c9eb30af46094f578c6a107a6b0c5311ac22d3a7aac81307c9058e0ba81628823030c0a8417d8afa05f42084d2f9a5e2d3a7a9c1c503bd3d4610f821b06f93d3e0a8815b01f613042524f4d8e3e33927a5ce0f03a93cee79d8d068c5b109426184428c5718b43158b4c9e9301140c14f4790961fa40f34f459db6188c79e4f438b6e1a747958f419a1a1daa454c4f311513cfe3a18b15192137ce6f98e049e7b17fc3584f3b8abe022a194c09d0652056a79cc417092d3cde3978d8a885b10b408e4f358e1e1ad2799c0dd01aa2d8a0b1c1d302c53cc61f1879a9b7f36fc24b4f2f813205ec0db4f2d8a0a0fca795c5b501b6077a794c7790f353c9e28384989e4b1c1c3c14f238e66105429b471d8e5e1c72790c33706cd3c7e2dd85030bd93c761c888849e37034c0ef4f1987c61e6271bc31507c9104620888a31c4638dc0284f178d2e16dc06a84e103be37363ed87df107622dc6e64dc3875e0a8c1d54d9b8986370a491c30b061a248a23fc4631b3611fa698c89503aa34c278ac4ef0bd93c4e28583f29e2310547594da79b4e21ba780c5a90bb91ec6780879e8def1bdc3d884a69e1f0f8c3cf447d8b661dac2c4847c9e1b34340ef4f0b87fe3be2784c6490ac53c1e18d83e49b3b03546ce8d3899db13146764f058da61eba530c3df14c13c0e11482949e031e6c38287af8e863242224c5d3032e1d0c1c987af0892326a1cbc19701460e5c64d4eff8b66384277ec31f07c93bee3af85a2890b354c2424ef19de212126ebc4db08c6375a4a0c6970d362502672c57319c913d62bc842b09ea115a66cc3fb19b13be60b28e9a9def118c263847c9deb2c2c2f58b089de713ec7074ef187fe1c7c7594edb8c4619b2646c5b31db502360468024821713e4646408d912a08dc046810b086201ba64ac4631082203c29f8c949ddf0e2c1204eed8bf6180c33746058bfa18143364eeb8bf6180c33646438c8619b2112c28d044a0a52753c60307f618241fe8ea69dd317f4302866e9dcf17f4302821b043219b41474ee5809e36d2771c40118591be614c869b0df13b862fb85f90ec116062b98ce51ac23a6a20ec44b11461072063c0c7054d121e21687ae890312042c08486990f0a541468647190d3b7e34b8c789da71d5c2d149498aa2154c1bb494592920f641ef89449d1f2ca461342cd8c660b347474b29976e06945944dc1851e3b4c14a4a9b8e9e1d2c54d454d8a9a168a083c1071b813b762e8842b0f5d230646082949db71d3c70848c19182029a76cc69d01ae120a76bc10d03dd3b56215846e9da7018c1214ecf8d863b3c3d886f49da313843618ecf0f6235a2767c6c31c0d3b3618983e498eb304c2f58c749b9b160c3b54c7998f2) (ReplayFast.packedGroup 6 0x114e0a0803d05f33ea407740898c3a0acc15c8bf7057a2d740168b1b04421c2c06b87f319c2050401e86910516114c30a80a90112018c5c98be51f9a0be43818c048c2b0acc0168b1b0c3a08843488435089e11443bb8bff08ee100a229c03d055202b47d38435089e03cc3bb826388e6100a06bc141007a08447d0824504c22f946008e8900c635740cb80a908a606ea040c6390c7a3df45f2402d8442035c385825f0d2202043bb802d05660af45ae82b917ee18741548f5b0fd61fc43f9880b199233846658bff0292098c2018615086a300438a8621175201141b1834f0d6e2fe4323867104f22f941c4c36d07120f8c198467187da0cd2310cccf180e18941a88bf902be39cc5f2861f84f219c2131c2a9049711cc06e40d785720acc5fb83e70552035c058c2890161035e348822101021ddc01682b3057a2d7415c8bf70c3a184c131843d0496187c310847301ad188621e8263005a18744ef84028c3f047c099814917262ffc02a8e671995092e15c82b317ee0f9c15e8b5d05521bac583408185521a4415c82b3057a2d74125808103462fdc580861f034a2fec1f383590d6e18843f587f50fa621941a58bf902be3e8c1b4839f051209d43098be518ca2c1e5ff81491f850cf60af833c96030ae415982bd16ba092c0408049005a187411082110fd61fc466483570e16191c1b18c068c8f1f4c0d1834f17f2191c291818302ba0dac7d146478e361c9a125cbf7048a098c1258c0117ca189c323408185660af45ae82b917ee1874024802d055208443f987b71602020408f804901ba37442468b9302422ffa580c05517260b0605b82c08ef7021c0008055023e37445c947778c5e2f62385cbd705662fea35bcc070566310a33ccb0105662c1a317cc2f05662ff230fce451751184e60082b31875035e01a80310552184c15982a901ba035c5b5461381ba2d721d1c5230e4d0b765d48bf90a4e331c3bd412380823a9206bc7731e6900d616e80d301ae278a018cfe9084205cc0188041006a0ab458d812305bb256406d892c806b3fa42108173006a3f9a0b9c17316ba0aac5ac4173856e0ab45e840319fce10847f48031006b2d7431782a9074619f416e8b6c80633f9c154834d0c5e0d7c1b0822f08420ab46038ba917f200d433e8c050062148c2938fe4806b2ea4154862f0d6e00d45fe880319ce36d2018c421055a0d345fc8fe706be2ea4603877302be1c6c10b80310c5e0aa435a86b70cf2184c4018bfd07ea187c6638ccf01b611e40b98bff0f8a1c2c2f9863b1801184e3728245086a19ac60086130c7638e432d44219fd23f9c1548bf716be0ac45e9862f08421ddc35a86b70dca19f460a8361182e337c4018cbb009e36d421a866b048a148c608834d0c2618ec604865b0e3638e643e885d0e4d337e15482b117a61ddc35a8361182e303430f82b117a60d7c5d58527069a30246638ccf08f21c3460749df9df617ba210cb5f05622f4c1b0862f06be2eac4ef834d181238e42108cdf100538e660b8bab181a14dc7f549df982e38e40278c0d0a4e258406980d713bd3fae293861f198e258406b8cce9fd30aa406e4fe785523f8c06e8fe09fcb36d45fe4fe39fc60aec15a8bf69fc7300c1568c129fc32d7c5b582af16b9111640a88a50f9e111467e4fdf9e5e0092461c1fd10a51fa62d581cb01a6390c2ef46cd8fd2230c3f3884701fe1afc3664fdd97ce2f4c1258b1c909f213c3464e39809e38e27edcb0f0b42367a7ecc20f041a064c6b34fd790aa158a7a7c3950e860dea424c42508c63d3c4244ed9884a133c2534e1188c63b623a9c7531b15366e2db8e10862716ac06983131c9d14a60b68528909f213c4208d9a9aa7354c3b54ef18fb61f7c41d88b70ed61d9c2c48ef09dff3cac2c68efe9ebf16c47af48b18fda16344584d2387ca348c0d34fd587fe110a7e9c0cd0f42207c2034fd18b6205b40ed4eb9832607d475c46179e1a185a7dcc2050af60e640bf8fb9036d3e0e04c81bc9c9f393c2ef4f6587ca04ac1bf8f649a4f0f8c3b1879e9a43149c3b44a2d81a604b2206c59f0b2e140420689fb81d2125a4fbc9f707aa0f5c4fd49f793ee0f845164ba38326349a5cfc21f04360dca30ac6151f052c462318d21094919865d18b9f087a2c4200ec39b0146198200bc017003a045a7e7c21f043a0eaa7e6c67505120a2c0db4fcb861625927e4c0c3022d280e1e483c3077a280a7e3c655182124062e989009f8b3f145e94c4b856a312a79ec5f51e793f165fb82b116bd1ae61de8a0c891f123c35c4fc38e2e0cc272bc10d1cad3f060fa8d4c99870e346618fa29f7f00ac309843d0a4e101477d865c83ff07fc0f745438a8612a278ac5bb1e293d9e2db8f669c7b1f2471e4d7b9af6183a7ddc35f05ad349e0fc857b1f763e1a256c1f90af6067c2e78743161e16447c383eb0b3617b42b184ad1a4d3ed678e8fb49f7b01b411f4fbb98ba07b2048c195012219826f0cde10f051a9e353860e9b4f15b42128da69ac3228c6b04fb98b72228c2c04fb7898a38f47c4886a9f6b367c3a18e6d06f921861fa88608e57187c3954ccb88ee10ec201472b8a4e2284665872a8f53149c3d488a09f672e3c1778bd099bb052406e46478c8e33727d8c6ab09313ebe16587269f5b2d5c3948b609f5703bc05c81ea9f53004c00580a89f4f)))) (q (q (ReplayFast.packedGroup 6 0xd341aa85f500ae0a6c328861b07fe0fd410a81410266052422c81b701e60bac110823f00a6012c5908c23175e30640178ccb02be37d2025c04b17722cb40d2826b1301012e0d88b13175a1c6c0254221974e06c45fa40f3973a06c45c5408585d20bc41778b5b16da39b45aa40818076000c1548027056a2d647d9805b8266015e1f6832c804f00ec15a80030552015c013802f00b609a40408b59162e05046e882eb171d020602d8269056a0abc13f82eb0445016e15a82af17a62c74138808105d62f9a02bc03b055e000c02b85f10c7a02145e98be704de09c41b08c0b00b62c72042c0570c7a17c40018269010a09f41368beb06c2012c5fa4085800600ec157867b056a015c042863d04d201542f882450c360aa45ac8bcf04ea1c2c0798403199608462398cdd17b503ce41487b9010e06945d2836300962f8a042c63b0c7a186c042826901e62d645c78bcf17c204cc0348e1f094212bc5ed86eb08ee332c6708823110e213434f84eb0ec6175c1f687070f3d03ce31e82a904da2d6c1108b90810b18f42f88bd301022f9c111826f06c2302c02dc04b182d015e122803b056a0abc001808500ae2f4c040822306c2305c7df835f1755015e0428235048a186c01d82b50552015c1368b5b1722197402380b7026621f4079882104c5015e0018085046a09a4122861b00760ad433d82af042a0aa45ac8b8f179e04cc03482750e16387c02b840319c2220432d86e507da0cc202bc4a116b22e3c05b8afd15fe186c1fa82a908e611dc34d82e317b6196c5d284af10f621f444081a517c2218c2f988210f6e000402d86c9080a021c09487390a4a015c42c87bc810b091430d803b056a000c15482eb042221f444088210f6e100c23982d304d20154042811f05ba09b406e8b5885bb03745ad42d3848a00ec157800317a62f9c2108271023e39f458e4211848a084213bc3ed1f8509a61348b1904da2c5a134c27704fe2f3a040c2a917a62d7c5ca8041010108d6174803a84470aa458b8b1d16122c34110c0470581084630d865c836300e430d81b10e561ea467086990be2220432b40d784ae28d2025c61b005e09ac02584030d3a1a6c3928cd30bdd012e4128ce11992220439286990bdd00ee0258bfd0c3600ec21a800301ae2f420d8c0391141035e0d8835f00722ea2025c03b086a000c5e882a90c6a32ec12280d717f6012c58d8e8b024609c46008bf717ca1844376863d0cb621ec1b0834d0fee1f4c6038bf90e36127a025c0d700962fea06bc00306aa2f42025c00317a2013c1548cbb048a00ec21a869100962f9413682731fc62fdc6008fe10dda17bc1af888117521edc01581a50ef5012e0018bd1055232ec122803b086a01640258ba90056069404387b501ae01760af8e728097000c1af8bd08077000c5e8803b16360174025824504da09f45f28bfb04222ff41af8221180e2ea40d2834d17f202260af80888443013c31a841f0a4614b41a98ba917f200ac0d2815f1f4a39cc3e2421180ba000c5e8804b0502300401d8611163610f401781b186be0d841088ba88097000c5e882a919762ff430d8221180218a4748822f16ba012c1b0847b1752301c0d88cce844300ec58d800317a20aa465d8bfd087a08841ad8bfb04d628ca110c03b1636000c5e882a919762ff421e802f0c3601745d4822116ba3e1465d8bfd03630d8460385270361088665d8bfd0c360b34108cc070a4e06c4450405d80762c6c0018bd10d220aa47f18bf71fc201741698cbb18022ff41af8355087a09a45d48bfb036e06944c0405d80062f441af800317a21a447f18fe1008e0d84603861900762c6c5d4802b00ba2ff47ab8523069a0d545fc8bfb02be1c6c0d281711f5e1f2a02ec00317a20d8460386190a4e01740d8ccc701af0d345fc405d8056000c5e88361180e18644508ccf087a1a74600828317f60d340d2872917f100ee0018bd10d220aa40208e8b1802184401d8fe317ee3f8402e827117ca0b845c98081825e374202ec2a906c2301c7f18fe11d16300465d8bfd069a0d7c5fc8ba90e3600e42938cc70f52333c21c847317fe050c7f3403b80062f441548e8b18021844020812304fe18cc31a8c0717fa00b45ae834d06be0b72016c14105f1000e15482b905660af45fb8b5d005a2c6c0a0800307ce00de143832c80070ae41598bf7057a2d740168b1b028200f458186910cf20884154870b00ba000c01d8037044618bc5d48363069e037407786b717f21234009801b0e362ffc04086130dd6035c21a852f089a17bc0c1887b034606c405187f70fa6330c24f83691dde2f9206bc0131f52029c13b81a317ca02261b68cc281030a2c2278fa880bb0ae41598bf7057a2d740168b1b028200f434882a900ba2ea41a780dd01de11ac05c808118020a2c7d4844f08a212542ca85c307560fb41dc40818d220acc02e8ba906c61adc1a78bf90e360af45ae802d163600f415482b917ee050407782210e16187413082110fd61fc43fa87f70fa63324432849f1cee2f9434c82770bde10d47d4405d84421c2c159802d16360af45ae82b917ee187434882a902ca035c3f587f30fea1fdc67088650112184c130805d086a08d4040865a846b10d4159802d16361874348869b0dd6100c5ff844b0c5d0176229827717ca050401e80ef016e2e4c02e836f0469) (q (ReplayFast.packedGroup 6 0x347c2de86b5016203745278697011102c668f8a4f0bc6292c3728d1f0b7a1ad434b8c37098e294c0be83c913fd02a63728798810f02145258a5b0f221e2c52f83c714820f344ff885307710216526879514b61e4c52e808713a61e54042878f14be1a5c3c98d1f0d6a02c4054817d14a502c634b87931a3e1ad43c784a1098e1afc054850b038231f2054c0dd011333e449f40879a3e293a042cdf707c227fa041c62d00e22122040c4250d7e03fc6cb8ddc80bb15c4678405b81fe133c21281890fca33f202cccad1b52230202bc5b11a2d01566668dd8809f07143f0404b992634e201dc0af035100e659d8b35048e2cba01bcd45005f02bc67d402d98c6097462d402b83ce21ac29e85da804f06347ba40058b7e397a001c23d1d0a08ec301800919390006001803b056a00045ac800517b201241578bd305520b047d94001804e001401d82b5055e0aa40008c0d16ca30841b08c33005630ac0a4835f17620d3460d83ed02be00b438b8335048a09fc66181a5164500b61b68bed04da0cb2015c35f05520abc60682b516ca3a7c61686eb008e0d846198c210c322ec4015822f069a17d460d871b02be00b4591805717da18f412b8038805b09ac01b402b85520ad45b28361055e303474f8c2d048a09fc1368b2317da0d340174001804e00ec15a82af00060aa40278cbb06be0d84122834d005a2d7c6058c171756302430c871b02be0004607804b18220a141398b1d17ce0694015805d00b21ed43e2808702e210d42918f568097057c38d8619048a1bac01b8b1d04e22f9c31e803986da196419d8cc110f900de38d843f034a17bc43d887d10fe1f4c42e880b067a1c941c783a10ec60f8c1dc4001809e0aa465d8245091a200c6da8e69084210d42918b1d023e1c9c0d280010f6e227a016c2a90c6a0d3465d824506c20d7c15a812304da00dc025802d16122d8c5b78b5716c200e45ad404b9846307461c82c3176600e45f74037855232ec13682810c6a048c1a6824506c20d7c01b8bb5187e307c5938c2517e200e60d28088806f0aa465d826d0c6a048c1a6824506c20d7c01b8269174e2fd45f48beb034a057c1b58cc2806f1bac30882450c7a00bc5908b13163e012c6dd402f8c7a10fc02c8c6510f622043fb87d30f6e084c14c802f06da2ebc19e8c28805f30645d681a50056021a016c1490059009e01d82b5055e000c154835517a6009c5ac402d891a0372013c02d07ce009c5c7802f179e0bb40598be0805f09d402d402781f6009a016c133171e009e0138b8f05d62f3c13a83e70e0e0cba013c2f317c1001601d82af00060aa4013800506aa2f4c5ee83e7016100160168071004e00ec00180370e162f7402a81b7174a069415a8b59055e2f4c017861b07ea0aa400283510c4a2f540af8039100e207c6658bdb0e2a052406e8473080610d430f8bcf04aa0aa41c44039810a2e3c14e8bcf04aa39ca002c2b516b20abc5e983ff05523e2c05483ff1f162e940d282b516b20abc5e9802f0552209441487c70f7205c40028081016a00e2040c2af17a602044da86990e2626c2040c3b10532263a02ac027000600dc5ee803b005a0d3c1b18be305520abc5e982b516b201141608b8f00aa02045ea871b01ae037407780bd01061c54338827905d62f3a041c055005e186c1ff869117b6125421d8121199616fc41481830f72068c04140d7808a00bc30d811f02922f6c21d8ccb104a20a466487b90106068c1d18182816b047c0a4808308762f6a054c02f0c36332c1088406810b085405a80550f410206017861b07ea085400d815d01de04cc0a48b8f17b602d402a8df5199500de0168027006e0d7c1b08c3f184a00bc5da81a501020d3460f40818a4e186c0404037805a00bc30d803b056a0abc1af808516c62d5c0d28361069a2dbc5b085271f5a057c01b408585520d7c017861b1d220d84140834d18162eac60b8c09034a149c040c15f0e5200de34e81d6805b009c01d82b5055e0aa40168037163a2c2474f8b26806f0aa47458c1116d20d840a08c3f06be0d345da8085183d00b60018b170006009c5ee82a900760abc5e982b516b20a2c0a08671004e000c5ee803b055e1c4c5e9402780760ad415780030552009c21a843d087202a4016835517a62d6458b83e7010200da054c35f17a62d6458b8081008a03bc6e88fa9171e0bac134402d804e10f421a803b056a0abc001802d174a2c4c5d78b57175609fc0208141015a02a41a68dc700c606545d68ba706f2095c1b68a2880971f4c134836d05320ce2016c003007600b40138439087a0ad45ac8bdb05520abc5e9808104ed00e629b85bf01b900b6013843d086a00ec15a82af05520d8401c8c17165a00b45b74039804e10f421a803b056a0abc15480391642302c5b1802d84fe010401640398a4e0d3401c8027087210f421a861b00760ad402580d716122d9c5b0827f029a331c056840703461a747d640d78a4e011c0408085163e09fc05480ad1ba6018c2bb80d717d1021629380390c360aa4663824b080d02060a081491649012e2938039004e10e421e861b00760ad4157869116be2c746078c090286331c7f38473080d009e01d82af0006009c5e9836106be305c0d88baa804f009c01d804b0101015e0a080631aba090405481971a09012e15a82a9010a011c166822f06be) (ReplayFast.packedGroup 6 0x3a747574115803e0064486814111f200ac0408fc1023a236c11185d7014a0f2447f8201172e0a0416185110f1a0f8448f40a581f6040c75c88da8103243448584630056050447c86030032233c0408913098a234c5a5886b195e210405280f111b6214c4778243022a03ec70d411587f2398c7308907122e14340e68bef0462237a052c8cf121624340158081122613144698b4b10d632bc05281fb11b603c60c481c51bd90296467890b121a050447c802b0102244c26288d3169621ac42088ff041602941e188ee814b344407d8e070d760b72040c8d3119e242c04088ff0f2a245c75789070882243c14d878f1236164c48f4081921616d446783f907f6020448b850f01e2243c2b5816d014a130c483857904d6115c46f8071070e069c3e686830cbe076423c8528814b233c078890f02da004401181830a1e16d41fc83fb014a2ecc48381fd0af209ac22b88db11be01c40e283871a9503c628783f303fa1e2c46d80d7879a247a052c8cf07f20044011890f030605b45e44081919e242c1fc86e51d5e241c2208285121d00ae0a088f9121a0fe400883fb003e231c01588cf031e234c04088ff03ce245c26a831f014a045448580f103fe035c06a857911b62d7c42988ef07062d8c1cf82870512116a08ac0a5121a050447c802b031e020447f88c7119e004400f80190b76347c48380a700f6097446d811504810976429824511de1d6c1e3891e814b0204486814111f200ac0c781e707fa147410480a50eaa16ec122875b0f3102960158081118e23fc486818f03ce245c18f84d511a6004400f890b01e203540ff85790bd60fe400883fb00322dfc22b8455051602920ffc8d3118e242c06a8011003e03c4486802b031e079c48b84d5119e006448380a70a260bb20f3c8c7119e234c008801f003209a413a890b01e2241c05380d5099201ec77a40818032007c08b890d028223e4463818f04ba00ac46788d303fe236c0c481c503ce1f9c423833501021e3c48f4335918e09a413a890b1bae241a040c77911a6071401588cf0312231c0c7890d0c12180c48b86d909aa1ba435f808117420cd4485425d81f603fc46d81ff83a207fa0c7c01f0032045c0a088f9031e236c12e814111f2063c46d802b0672083c70d43398c12180c71a878d0dc5097668888ef03a207cc2b08c91040b0f7448f418f918e00ac4678913121a134c07f818911a607146b98b4a8057050447c890d04ba081446d891311a616ac46384d301fe3e7446388d300561aec0c788ef05bb1ebc363891e805716ac0e284d301fe14ec6d6802a840b231c12e88db0032007c08a82dd040a0f2447f433589fe241a16ec90d01fe182430182dd123e1b8c70b42dd8af614741fd890105030f6c477425d828223e40c981d1003e006412e414185020ed40a0424181fe2c320a0c281121a234c120891702821e544894141923616dc0e5874f07f2050446782f3066a09f448585df10d621b47c4853905b90cd648d8141119e0bcc0e5874f121e145c2b38fb71216246c3a785b7121e379443688090ed61a440e583f90b4a0ecc06588eb1e4e1fa4463414183960504428890f10da1a0c17c42f389a6132c4638e9d120d090648d88d30b6e072c486833505e6090413e89131216384c05988b50a7221c471d42f3866a234c48d8281121a233c0a082f3122505060e5874f07f215bc428886d05ba242c2df814085e70fe417943358dca246c46985b703960a0448683f900220ff4304801f0bf6243c28b80b312160cd448985bb07661ac475880ef09390cd648d85b7121e159c26885db10da20247b483b311d50be62d58d16828321440a0886c85e73a6c759829d82ca1c7c14e42f18bd62f32177c0eb0d6105062db83f907fa1a0c40481df02821daa176c07b16150b861fc83fd0b7e3ad216ec8090d0616ac0e5874f1c0a3edc3b5847b07de2c12169c29904620bfc62c42cd8d862e6a161c57d1d8e117213ac3f900220fec00c857904d6142413a42c183ea064c683429d8b6e22443ef88b7166d0a6e1fc87311d6502ce3a785c908c602ca142ce9b06c63aca134c3f900220ff400f826885030ef447f427f8a0e03ac7d8427d8b7e3aaa13bc51d07f615dc4804275814a115a138c1fd1e5909be28781fd07e509a62dd8503092a09a424b426b87f20fec2bc85091ec509a635580ee84c704047b8425d822e07ca12ac1cb0b562d2c0698e4284970e1c78342458baa07446f742418b723aaa090c577024108d62ea819f0689088e2608ea309ad025e074809702b5088606d80d312b9085627487e8816b1724231880f0169084e0e58571080203540b6887284230e640ebc17f1a11020e2e484c3084a145c2d684010f5a21642a488391056211c04140038436000a0d8c28d1bfe0a520a4ca5d02921e1c52f41718826183a0afc24918e105763968752829329743c983cb149503ce68881d10f5e1d6c07941418d223682025c04b0b4d048e06a85a719260762090c17f0a6903ce422833f0755035e07f831f0dd2151458840b5906e120a058cf13016102ce42f8e128163347c2bd850b1a5a027c1f881bf1ec206da042c0851499022626380fb1d9d021e6c38c90810b021c68f8085011232a406e8a4f13a624fc3728a4b01aa0c7c1988b5e8113021c04285bd01122972022c045196e060a044c9d30dca))) (q (ReplayFast.packedGroup 6 0x8a25cc3fb0972008a017c1c5031200bc7e844b989fa12e2280cb9f11e113ae18b8f8089bb2e7c72b80231c41120626c840109010af6065815e855725245a8424f80020aac1278c1285570004601424f85562f7a0afc24f02be2f7c15b8b6a849f2f4c7ac8b5e80eb00f41278faa803f007c03a42b3853e03040f5c0c503d503be2e0853680eb01d407782bd189503be5b982b316f1006e6398909057a2df414f400d8036003407740bb81760b8a231c2bb18ad03d607a829e84c3118c13044d787d20a52262c3ef07da304a11ec8bb0f5e0cfc325823c89871d0c0cf837b097f3f6c73681f08963017c08c8117039e39347d3449f916a1f740ec423d847a08fc3a18e4084cb080404981b684bf065464d425b84b6097c1328c5084b731c412d8c54891b1864350448993f228ac1e88a2882c30c3453e40bf8b36058463f80bf02a1100e27086970805120e00483e9064e08ac0d8408f873a023c0db44778b563c6c18981c308ed112e29783a70e3e0594225447781f607ca158c86d0b4d07266908c80806735fc01941c7840e3cb206fc75b075501d600f8c5318d60ac45c0402983b207740d380290392071c03c807501bd117606a87dd107a364469c445b8b6e138406a8697080634e222aca7b13aa29dc2d58d3f1905114e53d8c8314ed11465498c83151d0c6e53e83bb152d0c6618d831912c9113e7f18fe0870310e41c38381131511361cd8f82889716dc6b544499d661e9c672443f8ae222943e78da3088510e64c18a31070628a2210c5c30935104e0008b6b18060ac45ef44078b7e357a202c5ab1f360762201c58b0b1a354c24143f583963c5a1f8c1fb1dad0f9e3998b4e874738342b3856b13710e3e0e585b71e1a335215cc2b90ce90e266e880091c3d0de626e8e3d1c250cf619e8e1880330fec011829b00321b4c25f436f9eda176a1b2c78d13dd0d76313862516990d6e10081970fc50d4e2d5881c868b1d443cf433d8b6e1d242ca8683101207746a087688677067c0f940b3839602ca19cc9fd1402292219ac39303790ca62ab85591cf10a3e147802d144d0c3e1d78a4a8573189c22b42af8dfe0ab633e86dc8227152c2a6401f803e0adc15d82ad1899007e00f8b7505562dea00fc2af05722dc200cc019003e044a179c5d10aaa12c42d1417382e63f12168c2d106610bbe0fd8e2085db137c6b7426b861e09aa0a6c567029908be2d9822e812f140404b42e1832e3d3a16ec56b0a510b662b58f5e859b3a9c01142c38db6008a151c10d10010a6e750802285170c2c1818a4a850f33142ff8ce2850313546d7427d8b92325213ac4c71d9d09ae0808ed084cf05fc22442618b5a37ea12ec3cd14c106d614781b50521095e26f8f8e84a716d4129858b0b123d0469c42538b6a03542418d9d10761634459876a84a3071478d424f807a3742126c03d0176050c077415f85720aec5ac40399fba00e40af8bce807309441278038848f16fc679415f84b22faa016c02d02be094c127825718a100b6123802d04b2098462f4247988e31141338c4882bf091c126815e8447030411142418ab2168a117c4c91c21088e0f78205839e0a7a0ffc855004a336403741db83fa1414760416f8b6203440b781da83cf1c1c0aa40f18c1217ec07841cd9d360d74759418f969a0d94298414d82da35c20a0cfd91c3504f63ad833f0c12007c6e140f19d620bbc078411d89aa1b3206bc0011825029635f873b0951020632a8d3480570e0c43c402382820fe41fe851d11f200ac04080a511b61d5448d88d30b6e008c0fe81f51226233c428886d0d06202408e850701ae16343b586911e4e125406585bf03b205b4487411d8056029446d802303fa0ff428e814111f202043aa81fb0f3d008e0a088f90102029446d802b07f2214c477802304fe38d41ee891f022b156c64840f187f20ff428285bb092d008e0a088f9014a236c01580810046007c30482a311d600643018853048623bc0e885d5000203c46018bf305d60b645cc8133182503c628e84890eb60812011c02b028223e405288db003e182415180190c06214c12188ef0102234c1fe890d07f2004401180f10a0e3c9c1708497121e16ec489811509960bcc48388cf030607340b688df04622e9a08ac70f17de2ffc16c8c0e81e300ac0a088f9014a236c00f8609054623ac00c860310a6090c1fe851d01021d5448d890d07f217ec48b86b11c6a1b0c34c83050932319c6378c770a0204f4175814d120e3bac33040d78b560be40ef890f01960b82052c0a5119e0204015890d11a6045448985ab01ae03c208ac1c507f20ff428285bb092e032c08a87d5195e03c208ac3f91fa2243c77c81d881af32bc4358e1c814b00ac0a088f9014a080447f811501ad02960a088f9014a04541d688fe822b0f1468e88ee814b243401580811cca244c756890709960fe400886030bf6006408a88df0ce6029413f8507045e08fc61a4115921a00ac0408e6512263ab448384cb013a0454283832911a609f406581c50b4a243a08ac91f120e24341fc86090c06245c77586d90d7e30c461e843d1655029648f890d0c12180c48b86d90d7e195461e40818102242c015814111f2243408a8913031e241c26180a51f82236a052c02b040624340a088f9014a182400f86030032079408e8b970a1e245c36e82cc831f) (q (ReplayFast.packedGroup 6 0x5521d5c1ff0d0621b429183a30b62177418d41ff8b6207fa18dc3c314f509ee2b08d66828f032408686410a460e8c1f185b10f3e1e043ba877107620edc0a3819f0722117c1bb837b03e60d3c13d81c30b3e2d4c3368eeb0c4e169c43b80510196077c341886d0bba11445738ac70df229620a3c31b0bea32cc127801f0696051c25e813f03610326320851301910bae5c68bbd05d62eea156c1d1075507fe0ec854902da264a064c641055a1dfc3c083e30f3e008c32085d307620edc3ba87710dba328c2fb86070d0e19b405085f906be0d34139822b1c4233ac06481310ab103266a880c903fd17e60118523074616c418d819f0722117c1bb83410692032c07185f9049e04c40f981c303be1a0c43685dd08a22b9c37c8ac68bf3148c1d18a59148e294c4c28a5b039613440b688688693007c6a1431b8b62148c2fa824f003e0c6c065813119160d247a4836706fe38dc40988190d0621c42a484508ab317e401288770ab231fa2fcc19d18d917d652383bb148107ae36f8e6f03d500661fe80188be3209c780421f843e003c010821903060d9a219c691086517be0c985d306f617bc6cf8f9f0b320e2c66245ef8326192c736823f03e601b42cd89008bc70ebc19845df85322fda249c4931bb9175e08688a88b7b34943b545ad8b622144436865f05ba0ffc404868302da067c69282f903b21dac0e180cb0d222c3c0f9813b093111a63ac84691b3e19f424d45a7821a13cc23389fb10ed020626680808b0f1a0c7aa402b831a00aa2adcc931a890d766ed811100490ca6206832906ba0f2c2ad45818a063dba2adc78b15c9133e03d84cf02551556361854d82023b622a5c1f51e5e38822a4c1cb03bd09f613e8e12882317ac5df440d88220ec420681c7065114f60fe8c850aa633a222dcefd1a6e116a29dc5b702d514d636184d502021bd411381290d223552237c6f5111a223c4208809115e089a15cc2b90cdd10ae276842b1bbe1b5a206c32708220ca43cc83c9143603ce1d780f281fb139c07e408d9e3a0e442a98b9f011a33a2194c3271561023619f85050b761ebc3ad8f1d07220ca42af819b03420dcc11c818f08ce11bc6528375011a025409c8131081a08ac24d8edb0529063e65086dd01be11a433e818e88232a3c19384108a63067c3a185d309fe17ac5878fdb03e2166c32485e70ac501fe040807f0f6620ca296c3ed170114a665a80de8a4b0d3c4a4451d9b9a0782132c17b04c902c61d980b0872b0e5434045138c161b7213ec8ab0d8609f212bc0d504ad137634b84e104a5135e40486831dfd12ee1a0809488e3072c79544498da612ea193c3ad064e2a3a1f8c22300010c9e1f88326825b0764695812c888b1d3c21fc5b71ece343478d43f18f1e0d761ae8adc86df16a43a7836e86bb023c4f54143881a0fc2047c143077a023a192c5ab1c050a463558507064a09fc07581f505223eec1ae408f811e2ac21aec6ab0a0e0c9413f81f51a7a10fc148c15b02ae39747378718811f0d740a185ab088a1e34224819303ee39343c4819907d607c42cd82910e860e541bd8fdb173e12fc70086491202159426b89610bba21b4341841d076611c4471889102ca023a26bc39503ee3cbc26e447195c2085452e444982860f5450d4445864e050a21fc7f905ad10ce75e8366883b072c78d435d828610440a183270b5626cc428886d10120d7420e8f690766295220ec78915c50d7656f814306ba10461de8ab086bb1e34193c3d715c90a461e78a76851f1d0c22f819303e621dc2cd809902f636dc48042878cce198c58a8d9e850b064c1f58fde84b71a8c353425987621e7a0e3c3c314ed061e33e82d682872a3c0c381430bae0ec40e3819f1a221e6c19f875b1f69071e55883c91435063e0ea80e90935050e0c3814281c7038c69d418b85260d541484187875a2a3a0b5cf1b0b1a3d9a0a1ca7707862ac2043c75b03a2157c2ae8555010e359a07ecefd102e1f0440a87cf063e01ec07e8cfd034e04b421f8653030e062c0b58fd281fb01ec22283e4817f139c07e8dcf196235da055c1cb0e9e3d0a00ac2071e2615cc2dc81c7031e0fb41038f130b721e540a181c70f2615cc00a88a31c46054405583e9076619d435a8287003e289c656825b167e2d1c12c8b32815716e42b980151146081c71181511e261e540a18675038e1e4c1f483b30d6a0a3c00f83ad018100561038f13038e16041b185b90f2a081c3c782c307e613ec0e387930ae63c4c28d85cf19ca2d34224804d0bee17f400a83ad1dc2388405f85a308e231fc2084015840e0fcc27d878f0b721e540e38f13089217d42fb85730bfa17e45a68ce5009a050c28982c30f26173c37d80ab0866329c00980150e8e11c4441851b075a3b8472941438b721e54103878f05860fcc0e385731e260c9c1f48ee7031e0a1420e8ce5089201342fa85f706ba135c0a1851d075a0ecc441878f0f261ad4150801f067114761938dc0883b063c399841d190d063e401818e8a27081c78981c71f7114466808587106902062b8807f010113f62bd81f9032606e2179c5bb06e901ae03585550b460bcc7e444bd9c1e119c28444bb821a13f425d84bd0b3e3d1a287c0230ba237ba0d9c57703663582286c1510182007a1cec201073a36e2284c009002603da25cc3fd09710fee1fd83fd096e) (ReplayFast.packedGroup 6 0x29f4186875b14821a6401b894701a607643ed87fd057e0a5c156834f05d22eea01bc1fd0a7a33d2010c3af1481006e00d8051006e00844bd806d021604c63a1875b1e4901b6010803700d90086010803780a2006c1f180c700de00dc09b899280df1d0c0cf8f250b422c3c03781f2806f0f8c00d8051006e031e38380c680a304c4028814482170efc4c9406d92f60f144c54051826200860b6801b0a460e8c1f185b1021600843c287af00da1ec437e83c9143a177443686830cbe20240ec8d2505ba032c3b583ff08f6126450b402182da148c1d180511ada008466d41318262052c079814d877a264a0a5c131028f0f0c4c541318036148c1d183e30b6205b4098878501e604cc2ee886d0d06197c4048d4505ba2a74692876b03ba076423d81c315122c3c2d6820e82670ef4549413182da006c29183a307c616c401b875b03a23f3c718831b0bba0534435886d10de1c7c42086830cbe20243e7834705ba0ffc09881a9035621e403888ef06fe0e04149866b0cce0a345358b1506be10ec38882df177d04c61f181850a8a06346428d67041e04c407d810d14e633b453787851e4e29fc34885bc806f05b42918133031a0e0c01b413388aa298a00dc01b0a460e8c0998145879225ea099c3e304b2042e08585b1143a28342ad85dc82170efc3b78a92806f21e401b409b87920f0c503406d95d627043b78a2080a3148c6418453078a2872010c38314f61dbc503401b8042042c1f1879f003601b41db832e803701b41f180210182067c3a18f510036174c291839101160ddc22f8e750c960d0c1a080510136083c58783eb0b36322408b8147095e11641fc817106b9026e06483e3004203040288e6f0722022c325806d064204e40868133055e104c6a140518042067c3a1839106ee0f8c060808b00da39d422f80c90b62148c0f881f3041e05140a7859f0642026c3cf8205069e00ac21080510d06197c1ff82dd1326261423889a680db0084036810b86aa067c3a18e868137067c7a881f310ee167c011823516a615fa036c3e30042067c3a1809b00da083c085406d81360f8c01080c1033e1d0c0368e6d014101b6010819f0e8607cc03680a186fa0d2c045406d819200843a183e30f3e03040e786df0b3e166c04d819f0a46174c325823f00da158c2bf8b530dba19f41db802b06921a0c06581fe81370f8c01080c1033e1d0c7a880c90036174c29180a1041e066458781f107d6166c0a381eb07c61e7c1c8829508be026c1db82051ba2009400f88ea814300840cf874300360284082810d00463d441c8837709760a52050c021033e1d0c7a8801b0a46322c0f981cf1ee6028404a857f0469051e2bf8f088043032401041378776262a09ac14b026e386a015c52310da0ef4228401b87c6006c01580c10042031e08a815500df04e4107402b80360f8c0648021033e00ac33a833300de04347128b5280570a2413c808a80430ef4015401b80420f8c00d820f0192031c3a1819f0217130c25f810a818f0f8c107852307460e7c1c0802b018e302a085c34b06f900861f1801b00420a0c139808b04b20f8c1078523074600ac0638c0b17ce0d7c1a68bab181205b41b6898a81171d0c41740218036022c01040c7924605b46a287d90f9e06ac0b0402b94c6264c0158a9280430f8c107811501821e7c10283b704460082045c3e30036083c2e98523018e1b54064808b096a39bc0858743033e0e447a88b0f06ee166c3cf8343040a158c1db824f0afe23ac332410b87c6006c10780c9011639bc102802081170f8c00d820f0116031c06486d507c6006c10781ef039e0a9c10e8021849e0082064c3e304b1031e32083e30036083c0638ca304b21b7433e824f00421d0c0cf839107d6117c64440c78c820f8c00d820f0dba328c33e824f02820084045c19f03e1008606485f480370f8c010801b0c521e9433787410689006e0108675011604345a9859f0676008433a808b021a042c1648b5307c6096406384f91dd23bb400d84bd05ad03063a1834481170bac010808b00de04d410e80c1028d04d664881150aa215743a0813502760ae2045c02101163e7c0aa82eb00370f8c1c0839f0bea0c0462783b90ee6006a0aac27b1921022e010806f8c8238cc3d2402180420eac045810d02163bac037821d0756022c010810d02aa051a1d5c5230746086c10c8911119a18140b680a119060a3443783910f9e06ac4764345868a1e0a045c08b043b0f8c102c7730f3d022e045820500420f8c10e82eb87c60edc3cf421d820a174c0608669166232440e885570b461dd43cf420582aa022a037c22904e608ac745806e82ab0f8c3cf83b707c61e7c01087511bc20744102408b804600842e9852302aa0a0c116822904e608ac745806f0212041442a80250a42022c3ac8757197e1994322408b8a461e0c71085510aba1d04681813b19561a3c045406f87c61e7c3a887830ac21574037887682ab00840a340c981920b5a0a3c3e30f3e1d441d883b71b3e17d400f80c981960eaa010c523019204340a3821b001e008410e88cd122a060c0b6830d05d5051e064810d0c82051c76d862309f22d4c64780a107fa1acc0aa84bd81ce389a0a3c6410192043425e8513028d00de01b8a928a271b541f1879f07620edc15044bd845a08a41158e8b0cda13e46478ed501ee))))) (q (q (q (ReplayFast.packedGroup 6 0x9ae2e48dc884b3118424a41698022095c008826b02d212444e14169802209644b4830b0b6205b41e18a81067e344407d8169147a0e441d78d0f1292297c06981d90fb21f6c3f687c105ba04a409383ff098210ec038845715850966008826b11860962141ca5d01a6259a13dc1c50396283213cc3c9143909ce1f18e8c84d70f2c135426d86020082135c01104ae0ec40088f3084b30f0c5404257877a2a7a11ac0cb1e4d087624c849b08163632102c56307163ef20b7c5b102dd0726069849f1ecd05be3f088b105b105a61c380791a45048e4188446806f1f5c346402b8fde14aa008c3c90056004401b8d1d0726013435c410f87922832039c3bf0d7101362bd8903032e1d0c75b8ba280570ef4039802b040a00dc0088d1d032e16c42918a9308a22a2443684df0d06013468e80fe80e7004401b8d1d040a00ac1de85b10a462a4c2288a89153a058c436812301aa162c2c6883910120722015c3bd040a00ac641886d0d0601cc01b8011032e1e1468e85b1152e13a402680ff876e291a026cf1b08ee0132015c011006e01cc1028d1d0b622a4c0158683083a0edc52c4073877a004401b8d1d040a065c1c987431d6e0da42d885231526114447c8a9d10d621b443a88410d06202440d87c31e1e0f24506808b1a2a0d0407f816f03be0774066816502d201cc54684671bc613c46f88e6b021d01ce18583e511ee23cc0d184d3020204ac7b2857d150e37ac03988a7071903fe01b80111a2a0d041c9808b1a3a1b9447c8473032e1d0c75b85b10386162c2c681f30ed61da407d80690e4203fc2338de309e2043e08786d10a9e009400d8cc481ff23dc4798a8d01fe134c2528227055210a4362848c840b004401b82051a3a0552102c3c9002200dc68e86b903ff065c1c987431d6e022c0fa81f1097e0434011854a83d71b4c68c41b58f162a5a0d5c6af0d4900de01b801107860f2450384910111066e2008a14806f00dc04d416389be03542d24111861a3f2a01bc03701120ec40284037806e022207fca8d148e134c23b4037875e00da046ca7b04ae29ba01bc0111f82349c0e8875b1c6203fc0b081931ace0f8c0b880d3011a0cb401b855d0f02044406e8de3071104465c182f716ed00de3ad8c910da61bf44228389006e007a046c52300221d8c7e08d2703a21d6c71881931ace03ec0b081711f9e058c04685510aba006c0cd8de3021e04442e282450049066e18d831309a60f0c539408d8eb63c940464171878629020b0c3c3128d03fe1d780e786160c0449f408d8326359c6a6875b19221c0442281b5006f0d34156401b82f61132008c011029a00440a280f3006d004600d878b002100fe4a58a87151a0c2c76c8d33099d004600880e700361e1c014c3c914410046073801b0b620044014808d0faa1f6465787cf0fda0b741ff86b902da15ac0c483bf1aee06a44a580ff00e201ec54684f5150d00a601b80e7002200a401f803706fe22140c283e3041205b400d830d07921ebc35d893302c21f643ed87cf112601746b48a151a3e285a0b0c1d901a6052a008c0e7002204f61e486b8811b05b42d88d4503ba01360e28a0c8023039c008803f8792287a008c037067e039c014837f047a16c400d816d007e1f643f682d90e3e0ebc45d87af0ec60c340088367045a09cc1368bc1175610443758cd7178500fe0ec81dd038607141d7813d13fe023406d8a168023039c01b8029061a0dfc442819b030a0cfc6878949047a1ebc35d816d0ad6006c2d885230306013401f800b002202340b081c303ba1f643ed83af0f9e1fb444981a905ba05c4260843b08ae0f2450a41719d321bd434b8a4e82c31ebc19f83af0a5100a60b685b102c206140c48f1d143e235446c89f9061a0f9440988150d06197c40487cf1a4a076416e876b1ece11ec014416182da16c467d87cd0f9e1a0c40488151a4a07640ee83e50ed6071415d814b875e27fa073c03700361e1c07980e7028f0ef454e40e7828e039c1f18037003603cc0cf816d0e86052c1bf838706ee0d0c0aa830b077a022c3a1819f1ea21e1c54b8a2b08be08e40b083b9035605c42c88bb31d86139c543417191f22a5c2f285e903d613842738171151107ae54b841105a20b3c6af8bcb0d2e2a220d5ca97151a135413586c31766104454482f10bca0b3c23486dc82c3067c2f583eb02c1052e0a380e7006e006c0798743033e3d440b6814b07220ddc5d783430bd217ac11a8bc502aa0ef454b845b09aa139c5448a8d02e310ac5434155877a252a0a3c0e7006e03cc0cf8743028e05520b0c19f0bd63f6c0f884af022d05560a58391026d052e0b6814b02aa0f9440988150d061f3c6a281a700f228aa0aac31f063228e20a5c94b126e351418c858681cf0f8c01b801b0f0e03cc3a1819f1ea205b42e985b103fa05f458785911fb632a40f880230386166c2cf86491c4207742b187d90d06179c3f6881305ba0ffc073849702962ecc5ab8479029f0ef4544414b8e86067c7a880231c4200fc0ad82fd07ca051e1bf8137869e0dda073c0e7077100de01b814682171a0c404853a806f026c00d878b006e02261e1806d877a298a01bc01b0f0e014400d8787006e0f8c1e183af14fa0bf41988a4103fa05f429e86991c3629cc0448a6e806f00dc028c3c314fd00de0e8875b1c6205b400d83c3075e) (q (ReplayFast.packedGroup 6 0x30e0c0824680d70e3c26482ea80a3035427085b51dfa204c40c868308ba36940ec403f8d0620240ee8f4d0ecd00ce2db80db1de23caa008c011065100a60088329003200a40648271033e16e403985cf00a200cc1de8a9d03a2344478c87430eb601ac6534033803200a40648271033e16e42e780c30e86329c01981d11a221d6c03540338192067c00c80c30e86329c211802904e212b4298805108e605541de8a97132600cc54681010d861354253803f0896210a019c8f711e6264c00c8ca70b7215cc0088edd08622a1c07e84e700f60dfc0198376818701cc78c8051803201cc3c580c30192006401485731e3e07e413882690a061e2c2dc805103a2344407d810f06160f2c48e89c3000a2b6c08c83e505720dfc51e833f1176355c11c80690e7e387c08b825b1979046640988170f82133c2258ac2821f0324014801904e21e2c1e5896881930f240648029003216e42b98a1f0796288c08786b90f5e3474499830d00320f8c10485ed1e2a2bec50c8101172a0ebc7e1410f91ae236c01480190d721d6c07385050b7215cc28d85cf021e068408c823d039a105c6984119867e1ebc1c888bb0472063a087c33f0e863c74102837c81cf14142dc851b08ce0bcc77981d301c63ce40ea40c387962bca043c6970b6e1bd4153888e80530f2c00c85b90b9e00a40cf80c315a21d0c6538087029d030e00c80730052067c1e585b90b9e030c5798743194e021c0a340c38b6a030c014819f079600642dc85cf01ce0b3c5788743194e021c12540e7818600a40cf80190b7201cc2e783e30f321d0c653808702aa067c0fe8f971fb619240f840c380520f2c03980190f162bcc568801904de0ef407380c31a8e12b454f40c381aa0c2c1de85b7033e00640618d3903b2070c2c681f3011603ec40987bf024e0f940d2878b1385030e778869d0f16030c52f402980e600a408783c9142d043e1e480c90796288c35c87af143e043c098811903b104c650f86970b6e0064778811981b6052a087c69711ae236c2db801902ca3a6c67283ff0c621c7c3978ecb0dae22d450c883d1ded03261e580c881cf1e2c4b440c980321e2c14440c3875e2a7a05dc58d011716dc04540958e3e0b92045c68310120a543d14073879600643c383b104ad0086363854c803302ec008808f00320084044401980420ef400c83cb153d006601083bd003201cc04a88f911ea064c2ea85770115028e1f3860e8117146c1c980a30116367c1c5859507ce32fa04ac17f003101ce0398021140501ce1f18073041a342c00c40738042022404a801901860084087802100e5030e0fa8d0a81770084099408d823e1284269810102322e5c38b8b9480df17443a2842e804300641f1806f0ef20234008802100de0f3450d406f80420a2400c80211a3a026a010c01907c600843bc808d00de0256008808e80df00640088add0a660f8c79480218042006400883e300de2b94046c5330f3501be1d780191f82064c6b380fb1a3a01bc0bf817101ce0f0c4a38313011a1394064406f8022071a010caed0032347418d401980420064028c3cb04ad0086139801980a204f4028814501860084028801907c6082c0bc80110652214443a881b07920ae44fc88d70f5e1bf438081310eb61d0c19f83910e3a3cfc1d78733045a27fc31b836702be093c20a80ba80a30f8c01080c300de067c3a181790ba600441948051012a083c7ed83eb03e21aec36980fb022e121c1de803f132502560a688510f0a21d440d82b905361d0c0cf8f5107c60ef4515839106ee117c1a183410456025478183b884571d0c0cf8f51050d01460798021813605e406183e3078602240638021041e251c08a830b0da61c1453984d3181d0086008832907861e14028898b10a221d440d886d10121a0c435884101121d6c0e885d307c608ac1f2838104da29bc77f802084db23b4477851b0b7e001471785a314e629ac23084cb1b060bec75d422b878609b404441bd93820e0c53f417984f205e40994095993222e404a417981e60c6a07fc3a706c614ba051c743032e3d4428d85771202240c0bf8393037a17bc0518649051d03261d38a6a8187004420680c307c614cc3cf40c38186032409e40c387c61e741f18011081a05e410780c3029a08ac1f18011081a05e410780c301122c3c3cf81c301fd092e1de8a9681ff214443686830b560ef44a58f1b01fd08ae1f18011081a05e410781330187175428d81d102821d6c08a8c850f3e06742e085a3018612cc08b417987c61e7478780c9060e0f8c04480c1077a067c3a18f510022103454b899310a20c3443688750d06206c12583e514560dfc045837708be08e41a083b711f21cc42e085d50a36291c723832d020a04340bc80250dba03bc11586850cfa01240f48412865b23e439881f310ee070c0c08f2b01de105c544431986d20222183c0c902650c0614c8a5885ef1a7406d8f431b36162c24242f18de6225c447858911590bae38f847e85d30b3c53e42df9e16076216cc6550ded0b463af8d7a859f03542018f168593165c0e18d2e85730e1c18342a78d0620e44048ecb0e3e1a5c153876a855f131c6c242a788fa34941ff889a853b0e9c14e852e852f19fc35840378b6200da12cc3ff04b10a560b281d8852716ec2c0416987ae264a008c3cb002205a4144c3c91445) (ReplayFast.packedGroup 6 0x26744ed8ab911fe23f454181cb049609bc4a980d51a7201ac1c787d9155e1c7c1e98ce51d66299c0b283ff033e01bc04a8aa5060e05e204ac40f02a90146554899d13b62aec3a58ab102da0144045ca83075e08b4525405182da145c2db81cb112200dc3ea87d9154a09ac3f68aaf023e043a014c30f150500864ce89db15762ae43a588ff11fa140c02e80ff07e62a94175826f12a601441d7802914962abc06980210116210a028c26f12a6140c07f8aa5010e15cc061851b13b62ae447f88fd07722a0c35580e503963e4442a884107a6299c0108aaf080e01bc02880cb056e093c218809480bb16ec28189db1576172c55c874b1562145c2b5825914220b7c1d7805d157607f40be88c319522abc5338e971bf22a9202eca4b13b61d2c2e58259142207442b585b702da00ac39087230a2e11cc47d88ff11fa254c06981d90faa1f643ef87cf0fda22dc087876b07fe1a4434a86e10932017453383891a210b7e4ed8ab102da16ec2818ab90b6e0ee454186ab03960c6c448425982da16dc0e281dd0fb21f7c3f688b71c2a0962149c2df1495039623580e505250c6e3ec87df0fda096216fc2f702020b7a189c3d715050c360fc857b09fa0d5c6d8430b8f160c02183c953154a136c554430180220bee1e589f485e72aec175c3e114210ba655a82e5802227ba097c12f0f750b760098dfc85a324ac0088950859b165466842c5802225b215cc5971b890ade2ea8fd6855b15e427a842d08ad020e2b4808280b7254c552805b155d066e50b819b14350a9e1808a92854b0a944e889e10d3a27c2152c2a502921a6c4f242a58d32273a147c19f06e62e7c444806903e1049e772835f06c20aa435a828f01960b14093821302da25f41ec8994824f0aa435a8213024e05b40e98f77116a1f74152428f85521ad414782a90d6a05b40e989a701b62e242938b86854b09ec0ef42a38e9609ec15181e10fbe22dc6cd8f6715950a8e06d8a1705370f64544428f851e2edc15d8baa830700541d682a906be060c0888f87044635e400f418383320aa40c1804500160a5e14f801e852b034c06d895a851f2d5c5b2852716dd0a262d8874b1eee22ac45a889d0fba07840b689ad131602944de42518e9616c428b89ad04f626844de86bf099a0942143ccb9092a126c024841f0bee0a92140c3d91325005e2bd80171e2a008a139c2731d65005e2bd8ba31f0e3c5400b427993260f644bd42779d3609ce24583f284db0eb4111426983fa067c159426580023102130c3d314cd096e101809f0a163cea109c001176d01660b28985148e39940e58037149d00360e580850ae2068c0a4816500f622443ec88a5001a01641938213149d01662dc8058801b1f6445280850ae2068c0a485bb00b20c9c12b800d1e91016604284350ae60fcc7598059098238b20bcc07b0ae222943e7817884b3145c08782590b1d053e2db869701aa053a02cc65100b1095e28b85b70faa1f643ef880f0fda22dc230810f1baa1daa02ec89d0b96063439d885903520174254863f00ee218211ec57b047909462e5885b108622f42a184a2849f16dc30b424b95060f6450842479d3615cc2dc87aa847b064c6a4422d81b6127c6cd422b8932125c2cf8296844f18ac14b420d856e118a105c4f308ce3d2c1ba42078d36075606983170a59074e0e989bf0d3a26920e9c6990d3626a20e6c8410041071e0e386990d362aaa0e3cab70d3a2a9a0e1c69b04c106f61f6848f16bd040634e8100836b31740f841a180222ae208ec11d0d7e37741408547108e22fc6ca407980f601e4517418f8d821b1c556418180f62a920bccd8900b905c63a5874f153d05862b8873b0d7e1094288415589ee014476e414f89c2100c28e414d80222aca0a5cab50d2e2aa2050c19f0e8602820a3c3230f3d042e331866702161e0a0a2c5c309e6357c3568cee827b008c08684b90599028e3ac859504ee15dc0bf80a282671d2c7b3413181b61a6c15f41298b7e3d72093c5b10b6a2b1208fc3ff09e904663ad82ac82230e64132410f8b620b72085c6cf0d961b4c011860e820316cc77840c98b6e0942058c207016102ee689835903ad01ae06a806a80671a740194073867e0e441b98239046e0754168406d8eba3cda028c55d0e7e11b2014c0050b42074407382088033065c19a401180220064014808880330ec40148051003229fc1dd8a9c8033043c2db805100da01cc00c80290176032416783bb03690326028806d029d02ee3c5810080a3032400c849100da01cc00c85b90ae600a405d8a7f159e06f40288aef078e1e2c57940bb821e16dc036807300321e2c05d89a7059e26f205dc02900e601b400c878b0202047c088838307ca204c341810b1596035405d8d38821701cc014806d00321e2c0808383023e04441f288130b6e0b3c08583af149d04062db82e914dd03f61a7835119c901b61e1806c810f1ccc788406d805201b40148a7f0b6e0324039801903a203f453e80870922262a07ec78b01f9021e18585b90a36173c1e58a810eb6168c1ba846114e6040436184d508de089c348884b0f8635f40948a6b0196102427f849880e701cc043410f878600a407ec3cb1501021e064808700520582043c0190b7209c413782a303fa0fcc26083c3003215cc0148a7d14fe29bc539830d0d86021a064c0290135))) (q (ReplayFast.packedGroup 6 0x13ac0a4402f804201440dc805b075a0ecc1f783ed0f1e01b416180151cca14140ad832701d201fc01788d103c327d44eb8e2102ab0f644e3402f8b5e03a4065802f02da02bc710891d07ae23d2057c27b144627fc0f08d0d026501fe46689c31c4209e2036c07f00a2016c1f78d1f0f1e0fa41d983ad03721d8c0108f8100da308c2f380af0b6e05541868e71036e09ec0b281dd0fbe22dc11b8317026625a211bc9ff147e297a0aac925062e2612057c9d3062e24b203fc1b900b60ecc1f4805107de347c3c783ad1f022c8403f80af02aa25a4105c3d91295055618b8154815f285403d893280ff0ecc1d6822305b62fea036c6ef0de2309c7a28c2480b706e402887630032008411b879900b601b4533807f0a7a0f6c508407f9cca267428285bb05021034138807383862842036ce65133a0a6c55285710a0a23f447f85bb0ec6173c0708a11031202bc206851b0ae6021c06181c30eb601b41058073155e28c4266807e853739944ce85050b763e5c07f8a11015e103202dc76300421e6400c805b041a26740a7c14f04630f6c533414f9a3a070a02dc01912a606e402881a3029e08245088d1f154a016c273807b09de2c920a7c2370ec600843cc81b900a200640a78aa509ce01ec1188a67031a33f43e687d10d0620243e0829b15060ebc525831714590a6e14d889119aa3d34206423180f6139c2e787430a6202840cf8231164a2be41c885e90409053e2dd84ff01fe103414083af01e6292c53380d3031a053a140c76307722a0c3a781310a820a02057c1890b9a09640b68cfb015e3492157ca0b14090a6e0b685b703960a046a5818d00f62992140c16d1c5233ea098c1cb0b6e05b4448813105aa095a11bc01913b508c6273807b168906e602885bb003200844f78ab5122a245c1d683ef07da0fa43c78a9b152e347c5788abd0b9606e44b280151cca141419389bd02b609640748e21143d06e601083d9143e0c3467f89bc829f05b47248cfa82630c6c68b40518ec60084028814f02620eb41d983ef07d21e3c35a8d6305362b420cac281138504c6028814f0ec600640108aa913b6052c2d984dd038a254c11b899d0af6080c013827d14961ad406d825b07360d641aa835719ca06e42068195026212046a78aa48263292c518831114ce20fc3ff8131046208ec1978c6084b7080c0db825b02ca325a13ecaa909ba254c0138a67075e09d61e88a8284b7080c2bd8aa9036e05940bf817b081a096c3468aa4846f071400c8021045a292c06d8033005e1032116c019075e070e1ea8a82829f014400c8021156a0eb43c78a9707b22bc2028c019004201440e1820d075a0ecc1f783e90f1e053c00a83271c12145c0c3897b1446283401383d3140d061e186817d12de269c4c980b31359053e3b186b5030e08b418681b71266285c0b2814e845b24944d384e11dbd0836508830d1339070e02887630042070c10683ad07660fbc1f683e90f1e005435a83271c1208b40b680eb14460a8c4ff40eb876608dc527869901d508de0be8015064e0ecc34b8e8f030602142208a52845b0ecc35a89c7054a03ac4e9420d803200845548a11029605f40fe8aaf041a0ebc70d8a4b01f60c1413a420d898e276c2da8a830e9e072c13e41c38ec60064010815307660fbc1f683e90d6a03740c381c312b2293c34c81d483871a5c67c8e8f18e62e1449f835f0419061e35a892d13c60a942708c7882a72aa44ed84dd12a501463b180190042287c18689bd00a207f455a8acb07660fb41f486b514b61a74075c1831d1d0146010801913de2ad4565896507660fbc1f48f328033004400c822c804f15ec0e1401980320144075802681c305f401181fd118602840cf8fdb0772086c32584bf046e32840cc86dd064208a4070818681d707f40be876300220f8c4f482af0a0a14f468f83b913ba03ac266842502b6054c17e832101f61b0c16c89cc855f00444f182af13aa0c64129c17d002227a40fe82531c350abe0be801113d207f40cf81f104a703ec157401980320916008822d8792271a013c02105c9006600c85bb00a21d8c1f180210f320c34172824b0eb603cc0e882451f9e0ebc11685bb002224b44e9896f13aa1a640c6838307ca20444098815102e210440487cf0f82224c3b38cfd0e3e27741a3857909fe03fc4f5856b004e2734215853513d1049610d853107f60492127cd8b06860d641bb4125833e14c42dd85cf1fb6367c7cf85e90b3216742d087570eb201a41c5888b0356183c166849508322a1200cc0510ec60f8c01080190f3104064f18e1313ad006600c82e50ec6004404483af054a1ad406e822d00220f8c1988c7516822e0409283c3125100663a18101049e15ec0cb81370031093e008896e8203093c172876300220f8c0d1820904960ebc15286b5045a0402127c0f304970044117c3bd13ad04de1ab8136845b004418a831f124d070e1018e7082f31a5c34c8a4e82ab01ec042411f89ce01ec1988b3c82030cc460940e58d7e13543b6409594f229c453681c314e9014602887870601014600889f280431e443ca878b06162aec028802080df0f645414051861a0baa010cab913b616dc55d874b00422aa4028806b075e292c34e80db0202366c45a883d00de09bc4a98253045e0bdc183811f155d01be4ed8f53142101ae2b9851b1552) (q (ReplayFast.packedGroup 6 0x14f40e881151c360ebc52586b5108a071c594834f01bd025655c83af1496025435a81c71652292c0d18a111552071406d8033008a2daa04ac37f19d2154c44280838462284203fc00d0072009c0238787034600bc1bf801900420ee403f80e1010610e41908229036208940ce81f081070e14533407f807200340238787077201a600c822d1421011e00c80210f321dcc1d883b7008e2aec0be8a4b00fe09a4034407f84c22a0a034c18f03820992023ca8314220f6455d402780720034017837f0032009c0fe826d1339009e01c800d005e006401080270f0e0dfc55c899d008e16dc1d78a4b1cca284455481c501b6096a023ce6515720ee4174827d1421009e01c800d003200843cc83b1133a009c12e4039801a00bc1bf802107de0fb43c78793002a0b0c1d98047034600e402d8e2100da1ad40348a5d01d6296a034c06d002a0c9c0b683b3075a060c111821280b717f43068735043d00e6023878f07660eb40068015064e1e4c1f683ef005e008416d82c30072016c0348a2507aa2a82034c1490d6a068c56781270d362ca4022850c80b70b0c01c86b502da016c03f833880b7068c21a850b010a056c34c8045165100e61bf85bb0a0a33a40ad8159019600e40248a2114fe01661e88a9c809305b42d88171015e173412c4047801a1e3c010879307da0fbc017837f008e09b44de826d002a0c9c2d88517075a01240c389c0809309b4161805a808f0eb401082db00421e4c3c783b3001a0fbc1f683ad00d200541938047004e0164285815b02b202dc6bc8049055901664e089c3134226140e98133116a20f44d380db0901011e010802f06fe00341f783ed0f1e0eb41d98069002a0c9c2d885170f2601640ad81590a1235e40888049008e10d427a8085010625f44ca83d91389020e0418997135602cc4d740838e9604cc455889d131602941ef8976808f056c02383ad090608ec33a802d13ed0166017837f004213042f384fb0a1601644e089c30d6a09442c589850d32049c15e828880b306dc0df8165030a016403f809515e62b0439d8acf01062b6203fc5b105462b0c13d803715a1016602c808480d31e3c1618e6500b701b403f40398aa615445cf894906f60d0403480e2801b00e400c800d13b500e600680190072016c03cc3b11571016e01c800d0032016c03bc7871571016e006801901d100e6006801912a6003401087630f32016c0f2802f00322ad401c85eb0bd2179403c83af01e607443ad8fcf0a1e292c18b80d30b6e0b3c2e788fb041a299c554811f070a2a9451880ff05361034557856b02de05b426a87230e42072409681d90b1a16243a680770faa21cc43088410d7a10a4251407980420064017800d00b61d8c3cc8ab50b6e00e416785e50bd217ac1bf83b90232067c3278743026e03f420681e50b9e08345418aa902da1d3c09885c90a822bdc57a8aaf01da356403c4119956a16dc16781e50b9e08345418a67155206341c28a3101da103407f8aa500f6139c1b58b4281db1d3c47e88ff029e04c403d85c9154a2abc64781e9053500e6186837f01da0ebc07981151c360cc442281e302320d341468039087103b655a876307720dfc0c08fdb161e067c261864f0e862e7c22f8199039e07c409b82290686045c2db82cf11fe2aa401286d701da346a0c0c1e503021034140c5730b6e0b3c5418aa91f2203fc78a8841154a155455741818b6e0b3c1068a8314ce2aa40c68d1f0302053a02dc019001a276c02d800d00322ae405fca1100df1e1c1d8806f1575016e006801912a6003400c8a1100b600340d182090032008405f414f8ad605b401d8890817f0ba40a98d1f017e2a9202dc00d029e006402d8ab8829f003414082090ec600640108a11029e1e62140c00d00320a0402dc78700b62aea140c00d00322ae4006802f06fe006401085b7133a0ba4508895309ba0a04554426d8af636c2006c78f001a0eb44fa805187ae275a006c3b3075a0b6418687930f1e0fb41f7802f004205a402885b7001a297c4b48a9f15e23da4686841c80a30524577896705060c5c58e8b5f00f6037468f8ac0801b0ecc1d6837f0b6e05c4006805104da296c54b8965083a1f7c45b83f10ed509b61d6837f05d603f42db83b3075a0b3c13682df148d09b62b981cb087e23ac52783d301860a3c520400d8b6e0ecc1d68327001a296c54b8965083a1f7c45b876b005709b4000400d82da16dc2b5802b0e3e172c1d6800d05d70f5c4a5400d87660eb40e48085148e01ec589835f001905a60b489c285cb072c22242df8d320c5c26242d980420b641d682db8f1e2bc454b83d9143d0b661d983ad0f261e3c15bc2b705ab2a7451083d915e50ade0b88339056e0554166c27b087d0ade4b4820b841624ca0aac9f502aa275a157c3d514210a6e21584670a3e3b4a12ec25d142629a2113c51b044d097612e82ae832b06544bd4281838a15ec0db81bf1e2a05940c28493155d09de4fa89e313ba27a44f3884e84e70f5c507423787ae2532028c6b504ee0d8c139402f805e00640288ab90f0e06e61d880e986262aea02dc3b115060f641064051805e00841da83ad07660fbc1f683e90f1e27cc48d891915de2a740a48af300a2259c00a832700b627040b683d9144238840368acf0d6a1a6c0c18bc680db141472c405b861a0f6451040518766) (ReplayFast.packedGroup 6 0xca42b985b904e23c4c6b08035154900fe00587630772008400a800d007e00cc3a188fd142223fc0a9819f014216ec2988063026e04943bf864b049e06ac6c9823f014e21dc2bc842b1c3e087201fc00b0ec60ee401d8021002a003403885cf006623f450888ff1506254c0a98a67039616ec0c680370652146c2b988a305020a7404380a71b3217ac03080650ac61df43c087410e7a39440f981ab0d1e0b1c15c403b802a002c4ce40399026205440487cf0ece06b40d3871f0ad6059467289ea8067002c017c6e50ec61e62010c3c9001601bc00589db001600bc1d78a4b03ca0054372800d00e2173c0e280270eb601dc4ce88ff11fa1a640c48021006e0ca428d80390b7200cc4168aa90a0a03fc0438f2d01ce2a9409f8aaf0ae208ac21284cd1fa900e62db803e8043002c03b85b7002a0ebc525820912a6054c0108f1b1a3e1ebc3ed8aa50d76224c273876c806f15ac02b816d007500d60b28571167100be00581c2804f002c0544015802a009c008802b0dca002c3cc89f507620f044eb402b8f0e27ca013c00b002a01e400a800b00ee03a200ac00b001a01c400a809d013e39940138d8100560ebc37287630d6a19d401a801102f227ac4e689dd005e278a01ac6e50cea2aa40a58a31154a2ac4017c6551d5100ae1018e650056004408089eb139a27744f188b5080215a426c8655024500ae3728675155228c45528ab10caa3b8a013c2031cca027c2dc81b3004d005600a8491002a1d8c372800b0f32347404d80218016020a00ac7630dca002c00a8393004201343cc4021848a002c03940178c96367a00ac0170b72344c0bf8359047a005200bc0890016005400689db1562254c2db8017059e2aa200bc95303f2347c55285690af607e478a8aaf1a3e2a942dd88fd11fe064c03881f107d607b45d1819900be00942cf839b007a010c518849d063a195434886e6802b002c04d8a6704ea2842005c00b0f2a27bc1d983ad00161e543c9878f07de00345778a9714b605c42db81cb002e0054193851700422b2c6cd88ab04d62b540be82da80431e5448a891700420b6a00bc00b075a1e5454b879315de16dc3c783b314b62bc41f7896507b2287c20e87df116e00ac7bb400b8f1e002c4fa800b07660eb400b8015064e1e3c3c98af302e22a7c52f8f6703961a6445a87dd107a00bc56880db0b0a12040b68ac30162270a017ce6500ae270a005c3ad00a20eb43c9800b00330f5c54e400b8f2a1e4c1d9800d07de0fa43c78017075a006435a8015064e16c416183ed006a016c0058339054605b40ca400b82fa3884017800b008200f414b40358f2a1e4c1d9800d07de0fa43c78017075a006435a801507da0274049809f083600d40be823d030600ba01ac6750e9609ec01a83d913fe066c33b869918f500d65448f43148d00be0428a530b26293a00cc015064e0b0c2dd85051cca016c010801907c209ca010cce90aa614142dd817d03b638840f6812f0086046a00cc74b0b62172c28b827b067204cc45588b5101e215c2308279021e37a402440178f1e00644fa801907661e543c9878f002e05244b580210d6a03741038ad280430ecc00b81490f1e1e4c00c896b01a60c5c1f683ef001a347c01082dd035e2d7a010c5bb0766005c0a4878f0f2600644b580d3062e1e541f683ef001a15ec2f6802f1c55005e00c83b3075a1e543c9878f07de005c35a80dd00421a641108b6a804329244a183f514a1005e00c83b3075a1e543c783e907da0fbc0068d1f002e00841938a5f12d2270c0b8816d0391005e00b8a5f12d205c41664019875a01441d987950f260fb41f780190d6a037401a8149052a38ac4ad894116d500d61d980190f2a1e4c1f780370d32037435a803516d500de00c83b3075a291c49f83f5149d009e2bd85b902fe0f9c123401987660eb43ca879307d20fb41f7800d1a3e009c16e8021035e00640a48237062e034c5af4019864e1e4c3c782b70e96347c2dd85cb02d205b401b8133039222ac45a895710ae006408784ef08ce379a01bc16d148e072c12b8890804f0fbc1d687930f1e0fa400b802705a900be0de824d01ad009e1f7857b1e2a0fa400b83b3075a09ec013820b026622cc44988b50fba03240728a18804f27fc49f811d14a500663a5895f099a058400c8946804302b42e7851b0ae6021c06180a700c2190c460836106be339200cc19f1b55003600c802713b6009c006802f00420fbc1f6878f0f260054193803712de0eb41d98039054a1ad45948165008a056c27d850b04ed00e6161806d06fe016c0f0403786fe15ec6d883ad02a9009e00680190072011c0fe80bf001a011c0fe85e50bd217ac0138039005e0064010807f00d22ae40278a11038a0ebc52581c7006e10340198aa8806f15ac0b6805705d22aa43ed80db1e8600dc41d88730b062a941ff84c709ea2aba027c0f1157228442db875b009e103455a83af14961a6407f88fd154a039c55786c3099a0c14081846e809f06240e285cd0b6e0dfc28b856b02da013c12c81dd05d21d943ea87d9195e1f3c3f68d770352043c07d83ff012a216439b83711922299c35d833f1a1e115c6528aa5155e10f421d82f0812b0ffc211843708ae2a92034c0390772003402381fd007201a203fc03900421e62023c0270072003401780190042011c3c3807f012a)))) (q (q (ReplayFast.packedGroup 6 0xee14c82ff0d1231a41248c5880671d3c0e2843f004f0f4453e40238766008c4e98023004e00f44e4878d075a27641d989f1007607ec1118032807727c41d689d9076624bc18b83ef07da00ea01ec02312de1e34011803d075a275a01ec0270046002c46888d313de271c4f68e0b0ade16a445a837910e2278c2f085db0bb224b426889dd05de050c4f4403385320c141f68bf6804f008c1d683d513ad008e011802707662612017cf210749009e3c683b30046297401383ad005e00cc2b7885110da1a0c40488eb11ce296c52389ff05de0de40e5889119aa293c17c81650e3e04a41934033804600ca017c3b300460eb4015c3d5148d008e01589c10f1a00ac4de83ad0766009c01583ef07da00bc1f4803d00161a644c988cf119a25ec01182ef04460a641828565074631ac06186b4804716dc7058379116a21c42ec85db09a200fc0118041008604342eb855f03e1010e1e7897080830f3c4c340239196008a01fc743173e008c72b88c912ea25cc04b8c8f1daa041c44a8e7a8047008c4bb899f1346025c177403d8b6e002c4c889b712f2072c3a78f691156203414c83cf074a262419b864e805f00ac1d683d5132500ae013802b0f1a0ecc1d683ef005e0fb45778a9d14420c1401dc2230bbd00be1f7802f0ba61dbc193851b031207142b785ab07660eb41f688511aea21b407d86831b963cac0ef81650196055c01e85bf007632e434580f4807716fc0658fe302e6122c01d403d87aa2a2a01cc36106be0d34155402f80162baa015c02f0f1a00aa01ac3cf140d00ae2db83b3075a174c1f783ed10a221b4341880909ae00ac54b8a890d323d9c3b3858d0e92349438f82f903be0594193851b0b7e2d4401a85510f060ea466b8fe28057214443684d710121a0c1f483ed07de16dc0e5874f005638144488cd505f21dac56582bb0072059438f83271f020cdc1b58b51129229f201cc0cb0d220aec0af834d181100be3c683b3075a002c01c84730d3a1ad401e802f152100f60558039875a002c549800b158e002c57386990e9e072c1d98f67116a1f74448805702ca0c9c1d38035060a0f3c01c8a7a80770d8429b403980160fa41f6803907de304c79e86b1122632fc33e8d9e8073086c10c86051dce00b446e402f860a1312013c3b3075a009c0178a5d130a1e3400580390ade21444368809007624f47098938807716d416782ed148900e649d8a4307ea295a017c0270b6a0eb400580db0076264c4dc89c1124a0bb40e5874f0b8e137c34e80390a7215b479580b513421f5401789ac80771e3401383ad001600ec4b38aef15d62a7427082548077009c1d6800b007225944b1894b0ade0de201cc0270d3a0ecc23986b501ba0fbc67c40278f1a009a01ac5bf1e4500be00a846110cd009e1d98027005e297452d83b3130a0ecc49f85b707660eb400580330b8e15bc27485e110d621b44378683114a23a44728a4703961d3c1b78e0511220be43488693019603340688167064e03fc2df8a4d0a2a01ec1ff8da7088614fc2138465101d00ce1d9800b14b100be1f78027005e26f44b2800b07660eb4069803315322ba412a81cb0b56134c27281df15ae2afc01a87da8067034c1d983ad0b6e00cc54b8255083a134c27287db15aa2af401ac7fd09da391c14c830300020afa019c00b15cd00be1f78033124a0eb40058035005e26ea01ac5b7006a00de192886d0d0620240b5403580160eb4172899080670eb401989670b6e00d4019800b12c500d6428886d10123da44a5403381a60c5c1f683e91f0200cc01a84e910a2101443a81a51a5100d60698b5f07660eb40058a951d2638fa019c31701a60fb45af83b3075a002c34c84c5037a03e46078bf709d20a9a017c215132900ae7bd8850804f0ecc35a80dd075a002c527802715961a640ea8958804f2b244ad8acd042a2a2a010c3c913b500563a781cb101d00360d089f28017009c3c58301002a002c00682e90f222ae2006c00b13b6002c00a80210b6e00ac3b1802f133a009c55d874b001a2aa4019832904de01ac4a983af01aa0a4a019c74b001605b41eb808a801b002c00a8021004e23fc47e802f133a00ac3b1800d0b7601742b9826f114603fc16e8d9910aa359c005801500421d8c013802f133a017401585bb0ae60034451826f01fe029c0328d99194a2abc552895315762a0c0e68f90805f002c00a802100562aec0178491150500be47f88fd07a6299c1c98ba28057002c00a802105e5009e005801505d100863c582e8802b00bc0088033002a00bc00880210dca002c013802b138e00dc0708034806f004429e825313c500d6044802e802b00bc008801500671e1c17d4015805e00440108015001a01c4013802b138e25bc4968033075e03cc4e989d50d320e0c0c680391d9900ce125802f805e002c03b81b900162ae4017c00b13b61d8c01086e50016003401a83af006600bc52588fd142223fc0fe81d10a7a0454710813503de1ad44228041007a007a019c00b006a0084019802f01e62842019c00b006a0ebc525869900761d8c01086e5001a01c42e780330eb628444a9815314ce074418b80d30b76063401b83290bc615cc6de8227170100de0b680370b1a072201ac03f00161d8c01d80210dca00d401980e1142100d62db800b001a01c45088a8314ce07f40e5818d029e) (q (ReplayFast.packedGroup 6 0x24c44ae81cb1be6008c02b82b502ca00e4017403f874200fc15483b8807f010c1eb800500960fbc2d4874f0ade3c0443688090ed60e8401f404d83f600fa025c3cf1319010e02180458552327a021c0450ade067c3a783a10b523c0443688090085011600283d71385010e3b5804187de000201fc2a907e1000615480008067159c0194015800a0052000c2b3000100de162899a806705b4011402b8f923dda013c0811461008e7ca8f008037064c10840178326075a00ac00b0f2d001600a8011000a274c1d7822e802b009c0058ab300460abc00a802b009e008c0028a4b13b6072c47f8ab9032e0e4c3a18eb71a3a00cc0ff80a10c9e254c1a8834d0036005c5588aa50096320c2728aa910d6169401b86ab101a032c0218a30806f0c241a984e500fa21d43e1812b04c600da019c1cb0e9e0e840bf8ab1007e254c0b18033008a2aa201fc17f1562145c0b281f50892011c1488aaf154a2aa47c48f6a806705940bf889115621a0c4a740298ace2a8a011c00500510056011800b002a2aca010c5a90be10056027800b002a00ac4ce89db007e2a0a00ac99d157216a401583a10772171c4ed80211562145c02a87d50fb21a0c00a87ed10da043c5a583ff08ea2aa413f803312a50086157851b13b6072c3a785a90056013c3a180510ba6002c0cf80a1097e08141078575009a21b434188090ed62cdc348871f00823e7c01086cf1d0501460118050804b21dc0128105041e0faa02bc055011d01460028a4b04520ebc0058ab300ae0e440a38005157226745418a4b00a2276a02bc023009d01560e582f8809f013c0028a4a80a31d3c0e585ab10a221ac436880d0d0620244488e0519aa1dac0b280cb0e3e10ca027c3af07660124541404d90a23c042b6899880930f3c53340479a7a0d5c160404387261d0c22f8d150686064c08583231ee60b5c75e80990e9221dc7378d9e802f1d0c0c985d30afa0e5c12f8205047e166400b401b87262e7c3a181930ba6146c2bb8121040a099c11c8d1506861d0c0c985d30a3615dc051890100aa006c6cf86490956389a020c109027204ec7368e7f0e32030201ec3f70a320052010c5a903be032c005803d03e6154c2b0833d004100f600585a105921544010c7830f3e1c140f34005804e003401e8021000a0aa401383b901e60f0c4ea403d800a009c4ed4021800a009c01089c68067359440e84d3008500161548027001600442db83b9000a2acc01e8a111f82254c0a080d3006603ec174804115520a2c727804589a61394021caaf1cb62a92020c4d7056100f6008802705520ee40028d1d046100de07d8df1155d001601382a907721d6c00885d300162acc47e88ff133a00f401b803f14ce010c50880c703a238c4428886b10da210426b8aa90a0e0114194851b000a16fc07f8aaf0b460104552404590a221bc3e7886d0cbe1a0c0c6856f002205b40878b49035207641ff8a3100e2032c384818a80870044013800b05520ee44ce8037046200fe0088ab30ade03cc7828a11155e06240818d74807b0044559899d0552254c107803305d200fc533818d008600f4508404380660ba400881c501921f543418caf10da35dc6ee835301f62abc0f58aa4807f2acc0798f05007e2aba020c46109963aec1738e62807f0a2c046403d8282031c08a8c8500ce1b4c37e88451c3e113a01bc0270057002c3cf40278766008c0138a5d13a60ecc1cc83ad001616dc0158a5911d6239c52389ff03961d3c72681f703261e340f885970b42317405d8a5b0aa215942be832706f21e0c5268a4f0bb2138c435886d108220243b58691006e00f449f40378d7603ec76c85a514a6032c25782b880570eb41d9802a804f008c1d6800b004e27cc5758a9d1232246c01b8a210f1a2bbc10a8967007b04441774037804e00dc53f83ad00b100de01383ad153a002c57589f300460e641ca8743032e04dc3c6834d15de00f4100835b1d8a19d401b8a3a807b08544b3401384020cac1cc83b3073a02741af8225036205640a880130a0e0b8a01bc3ed1f19009e01183ad0016009c4eb89ed06ca16a446988d10732382c45a88710bb227742be8e03125a0444100809f012206447cc8025064e3b546f284d113d1009e3c68023075a002c01388f511f22a5c54980331296044410082ef141a0fb401a8cf71d8a2a1c515867506223f1a01ac16502fe372c3fd8326806716dc01b4027804600f40198111007e009c01a8915122e0bbc50f4035840204442db83991c1622d443885d9006a064c45c81f103320b040848905120e0092013c02703961d3c7a185b71c1622d443883d1190617644768a6f064e05dc535403f84020e641ad83951a160d3c1a6832707da3b1433a8c831f1a21b475f8a38806700f42db8023073200fc02080330086259446288c71266382c726819303e222d462e88710afa17644ab4043842a010c48a8917143e15f47268193036901060fb8033143e0854499403380660f444a3403f807a008c1cc839505c2065c5cf834f06820fbc68581bb036e0c9c2be80630082010c463803f1265010e10a8f790fd101062db8c8310da1a0c40480c91ed2259201ec0230016244c488803d12c604441778a1d00820f4453d4041801608041cc835b072a0d3c1a683ed1d8a28dc33a8f8c807b002c01e403f850a130a01ec2e515cd) (ReplayFast.packedGroup 5 0xc0008af28007000400683ad003100060018005001600045764003800e0eb4000800b07ae2a4a000c0050002000c00889f4800700140008003075a2aea001c00900030f841e58003075a000450840038002000c1f08a0c800300041d6800680030004004c00500062a7a000c00107c6001a000c005001600240038001001e07dc00d400f8006275c001800f07ba298a007c0030766003c52385a910a221b44048f77033e0102007c00313250006002800b000200261d6879a800300240018a83000616a41d98327001e064c0fb8c8310da20240008a46801f320c43686831326275c5238e4b02da0762004c015001e0ebc1d68a4b1f8216a41948c8310da26744ed86830cbe202426b8f7715521a44004400f80062a0c00183b3064e16a45238c83009a00aa004c16d021e07641ff8234800f0014005879a80070014005879b00060ecc00283d714bd000e1d082a907720fbc01083d7000a000c0178a228007001c1cc80171c9a167c2cb82a90006064c1f5801f07da00541d082b300123cbc00e800f006100261d0800703260aa4159800307da00841eb80050062247c004400387da00841eb800707320e84002800300460e7467b81b709120aa41d08e81005a004c017c3d1150100b61508e951d9200b2009c2d31411000e08883ed07320aa41d08015000a04f411180131c42000c10c803b11c1008e4fa8035144500860038d0b064e0f5c2d480050042320c436868313ea10744b44021800e008c1cc8033032e0084031803d00720f5c1b480050a020fb415483a105ea3a0c150860302e6038c017403d832e05d41a08f928073065c1af834d1f2500ce0cb8db3026e06da017c2011a16002c2e280230732065c0108111000a03dc28480b9017a08fc2ff86010c9a1d8409b81130375008e10083991efe1494762400180023dda00fc19300ea363c0db400f9b7e1c3424e87f9003d0026726859f0b36165c0fb8199032607c41cc801705520054002800909e21b44011800f0c1a39546df87471ab5008e278859f03260d7462e817b0a9e06dc25b86fd1b250026726859f0b2e07dc0c983eb03e20fb41cc801705520e2408b84b1001202440db8dbf06be1c3400f402186e60dec1a78dc6800f01142d4874f07ae001401f80390ade3c0443688090ed61a5401086190d0621ac40683a10b8e005402181cb1be600cc011803d019e036415a82bb02ce0e941f48007083a00bc4a28934800f1c6c10b832b0e4e0b2c44c8805000e17cc7d180530c7208cc1b4836b0486316a021c3d5139500e61eb8005007e0f544bf402f8b521d3c2b78f0110da20243b58c8d0d0621ac40680210e3e))) (q (ReplayFast.packedGroup 3 0x1e1455d40038006002600083b507622a0a001c0090b5600041da83b714960ec4005800f041e0cc4006885110da1a0c20e82d112aa0a64182800317ed003e00083b5156a00440e585ab00020ed41db8009133a2144436868303ba0594525847100ae17043988b4f01de077c065886f114a0124000815d0a9e0fe41da8abb11fa2aa40a28417155e003c0134011839616ac00083b5133a2144436868303ba059402b8ce71549003e2a9855100020ed4005839108be25241a08024801b248410a8036801300041da83b10625001e00083b5009100160058001076a1e72001c7510baa32e4159829f018a1dd41204001800a) (q (ReplayFast.packedGroup 2 0x2a0c0038001076a000c2998047005207d400281cb0b560edc52583b10bba21b4341847103be077406581651d8a2aa42e186a90a0e3c9c1438cbb0825001600280078006000429985ab076a0edc525808f190621b4341841d00020ed44a94005800600140ff8006800700041da83b11506000c1eb8001076a) (ReplayFast.packedGroup 1 0x16000c4f6800b00020ed40a680038002000c1d8824a800700041da89db0012000400183b5055d000e00083b1076a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22227 : (runProg 6 (evenMask 217) (s22227,get4 s22227 0) p22227).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [40, 46] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h31 h60 h64 h78 h87 h90 h94 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u95 := (R u31 Z1572 31)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22227 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z820,Z5221,Z820,Z820⟩,⟨Z1742,(R Z7327 u16 16),Z1742,Z1742⟩,(R u113 Z2512 113)⟩,⟨⟨Z162,Z3799,Z162,Z162⟩,⟨Z1028,(R (R Z5706 u60 60) u124 124),Z1028,Z1028⟩,Z1966,(R u113 Z2713 113)⟩,⟨⟨(R u23 Z310 23),Z4592,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1203 23),(R Z6242 u16 16),(R u23 Z1203 23),(R u23 Z1203 23)⟩,Z2088,(R u128 Z2871 128)⟩,⟨⟨(R u90 Z505 90),Z4943,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1418,Z6978,Z1418,Z1418⟩,(R u45 Z2299 45),(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z883,(R (R Z5310 u60 60) u124 124),Z883,Z883⟩,⟨Z1782,(R Z7355 u16 16),Z1782,Z1782⟩,(R u49 Z2531 49)⟩,⟨⟨Z186,Z3849,Z186,Z186⟩,⟨(R Z1090 u87 87),Z5752,(R Z1090 u87 87),(R Z1090 u87 87)⟩,Z1996,Z2757⟩,⟨⟨Z360,Z4741,Z360,Z360⟩,⟨Z1239,(R Z6769 u16 16),Z1239,Z1239⟩,(R u109 (R u107 Z2141 107) 109),Z2952⟩,⟨⟨(R u107 Z558 107),(R (R Z5026 u60 60) u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1466,Z7160,Z1466,Z1466⟩,(R u109 Z2327 109),Z3317⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z986,(R (R Z5451 u60 60) u124 124),Z986,Z986⟩,⟨Z1858,(R Z7392 u16 16),Z1858,Z1858⟩,(R u113 Z2602 113)⟩,⟨⟨(R u65 Z232 65),Z3885,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 Z1123 94),(R (R Z5814 u60 60) u124 124),(R u94 Z1123 94),(R u94 Z1123 94)⟩,Z2049,(R u23 Z2796 23)⟩,⟨⟨Z391,Z4811,Z391,Z391⟩,⟨(R u90 Z1283 90),Z6825,(R u90 Z1283 90),(R u90 Z1283 90)⟩,(R u43 Z2221 43),(R u107 Z3042 107)⟩,⟨⟨Z617,(R (R Z5054 u60 60) u124 124),Z617,Z617⟩,⟨(R u31 Z1576 31),Z7233,(R u31 Z1576 31),(R u31 Z1576 31)⟩,(R u109 Z2361 109),Z3395⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1004,Z5653,Z1004,Z1004⟩,⟨Z1890,Z7508,Z1890,Z1890⟩,(R Z2654 u60 60)⟩,⟨⟨Z276,Z4310,Z276,Z276⟩,⟨(R u23 Z1154 23),Z5858,(R u23 Z1154 23),(R u23 Z1154 23)⟩,Z2065,(R Z2838 u87 87)⟩,⟨⟨(R u65 Z437 65),(R (R Z4891 u60 60) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 (R u90 Z1351 90) 94),(R Z6921 u16 16),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,(R u107 Z2240 107),Z3153⟩,⟨⟨(R Z696 u30 30),(R Z5168 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u31 (R u23 Z1592 23) 31),(R Z7304 u16 16),(R u31 (R u23 Z1592 23) 31),(R u31 (R u23 Z1592 23) 31)⟩,(R (R Z2460 u16 16) u64 64),Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3582,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z824 u78 78),Z5257,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1768,(R Z7332 u16 16),Z1768,Z1768⟩,(R u113 Z2516 113)⟩,⟨⟨Z166,Z3818,Z166,Z166⟩,⟨Z1033,(R (R Z5729 u60 60) u124 124),Z1033,Z1033⟩,Z1979,(R u113 Z2720 113)⟩,⟨⟨Z331,Z4624,Z331,Z331⟩,⟨(R u23 Z1207 23),(R Z6715 u16 16),(R u23 Z1207 23),(R u23 Z1207 23)⟩,Z2092,(R u128 Z2877 128)⟩,⟨⟨(R u43 Z519 43),Z4997,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1434 u26 26),Z7032,(R Z1434 u26 26),(R Z1434 u26 26)⟩,(R u45 Z2309 45),(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z920 90),(R (R Z5360 u60 60) u124 124),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u43 Z1801 43),(R Z7360 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u113 Z2552 113)⟩,⟨⟨Z190,Z3868,Z190,Z190⟩,⟨Z1095,(R (R Z5765 u60 60) u124 124),Z1095,Z1095⟩,Z2021,Z2774⟩,⟨⟨(R Z377 u16 16),(R Z4756 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1246,(R Z6775 u16 16),Z1246,Z1246⟩,Z2177,(R Z2971 u26 26)⟩,⟨⟨(R Z587 u16 16),Z5034,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u94 Z1500 94),(R Z7175 u16 16),(R u94 Z1500 94),(R u94 Z1500 94)⟩,(R u45 Z2332 45),Z3324⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3686,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z991,Z5463,Z991,Z991⟩,⟨Z1867,Z7406,Z1867,Z1867⟩,(R u113 Z2613 113)⟩,⟨⟨Z244,Z4056,Z244,Z244⟩,⟨Z1131,Z5830,Z1131,Z1131⟩,Z2053,Z2808⟩,⟨⟨Z395,Z4848,Z395,Z395⟩,⟨Z1306,Z6863,Z1306,Z1306⟩,(R u43 Z2225 43),Z3105⟩,⟨⟨(R u45 Z627 45),(R Z5071 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u31 (R u23 Z1580 23) 31),Z7272,(R u31 (R u23 Z1580 23) 31),(R u31 (R u23 Z1580 23) 31)⟩,(R u45 (R u43 Z2393 43) 45),Z3418⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1008,Z5671,Z1008,Z1008⟩,⟨(R u109 Z1924 109),Z7568,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2670⟩,⟨⟨Z286,(R (R Z4359 u60 60) u124 124),Z286,Z286⟩,⟨(R u31 (R u23 Z1159 23) 31),Z5864,(R u31 (R u23 Z1159 23) 31),(R u31 (R u23 Z1159 23) 31)⟩,Z2069,Z2844⟩,⟨⟨Z466,(R (R Z4902 u60 60) u124 124),Z466,Z466⟩,⟨Z1360,(R Z6927 u16 16),Z1360,Z1360⟩,(R u43 Z2244 43),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z752,(R (R (R Z5175 u60 60) u78 78) u124 124),Z752,Z752⟩,⟨(R u128 (R u94 Z1664 94) 128),(R Z7309 u16 16),(R u128 (R u94 Z1664 94) 128),(R u128 (R u94 Z1664 94) 128)⟩,(R u128 Z2480 128),Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5274 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1772,(R Z7338 u16 16),Z1772,Z1772⟩,(R u49 Z2523 49)⟩,⟨⟨Z176,Z3828,Z176,Z176⟩,⟨Z1038,Z5743,Z1038,Z1038⟩,Z1988,Z2734⟩,⟨⟨Z344,(R (R Z4698 u60 60) u124 124),Z344,Z344⟩,⟨Z1214,Z6745,Z1214,Z1214⟩,Z2096,(R u128 Z2883 128)⟩,⟨⟨(R u107 Z542 107),Z5007,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1441 90),(R Z7054 u16 16),(R u90 Z1441 90),(R u90 Z1441 90)⟩,(R u109 Z2313 109),(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3658,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 Z941 23),(R (R Z5379 u60 60) u124 124),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u107 Z1828 107),(R Z7380 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2556 113)⟩,⟨⟨Z194,Z3876,Z194,Z194⟩,⟨Z1101,(R (R Z5776 u60 60) u124 124),Z1101,Z1101⟩,Z2035,Z2782⟩,⟨⟨Z381,(R Z4767 u78 78),Z381,Z381⟩,⟨(R Z1251 u87 87),Z6787,(R Z1251 u87 87),(R Z1251 u87 87)⟩,Z2203,(R u90 Z2991 90)⟩,⟨⟨Z593,Z5043,Z593,Z593⟩,⟨(R u94 (R u90 Z1552 90) 94),(R Z7181 u16 16),(R u94 (R u90 Z1552 90) 94),(R u94 (R u90 Z1552 90) 94)⟩,(R u45 Z2336 45),Z3337⟩⟩,⟨⟨⟨Z87,Z3708,Z87,Z87⟩,⟨Z995,Z5487,Z995,Z995⟩,⟨Z1882,Z7429,Z1882,Z1882⟩,Z2628⟩,⟨⟨Z258,(R (R (R Z4178 u60 60) u78 78) u124 124),Z258,Z258⟩,⟨(R u94 Z1136 94),(R (R Z5836 u60 60) u124 124),(R u94 Z1136 94),(R u94 Z1136 94)⟩,Z2057,Z2819⟩,⟨⟨Z400,Z4864,Z400,Z400⟩,⟨(R u94 (R u90 Z1340 90) 94),Z6871,(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,(R u107 Z2229 107),(R u109 Z3134 109)⟩,⟨⟨(R u109 Z660 109),(R Z5098 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u31 Z1584 31),(R Z7294 u16 16),(R u31 Z1584 31),(R u31 Z1584 31)⟩,(R u109 (R u107 Z2419 107) 109),Z3436⟩⟩,⟨⟨⟨Z141,Z3762,Z141,Z141⟩,⟨Z1018,Z5685,Z1018,Z1018⟩,⟨Z1939,Z7647,Z1939,Z1939⟩,Z2677⟩,⟨⟨(R Z295 u78 78),Z4510,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u31 (R u23 Z1163 23) 31),(R (R Z5870 u60 60) u124 124),(R u31 (R u23 Z1163 23) 31),(R u31 (R u23 Z1163 23) 31)⟩,Z2078,Z2859⟩,⟨⟨(R Z483 u26 26),Z4925,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u31 Z1367 31),Z6933,(R u31 Z1367 31),(R u31 Z1367 31)⟩,(R u43 Z2251 43),(R u128 (R u94 Z3197 94) 128)⟩,⟨⟨(R Z775 u95 95),(R Z5188 u78 78),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R u128 Z1669 128),(R Z7315 u16 16),(R u128 Z1669 128),(R u128 Z1669 128)⟩,(R u49 Z2496 49),Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3618,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5295 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1776,(R Z7343 u16 16),Z1776,Z1776⟩,(R u49 Z2527 49)⟩,⟨⟨Z181,Z3842,Z181,Z181⟩,⟨(R u23 Z1044 23),Z5748,(R u23 Z1044 23),(R u23 Z1044 23)⟩,Z1992,Z2749⟩,⟨⟨(R Z350 u87 87),(R (R Z4722 u60 60) u124 124),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1218,(R Z6765 u16 16),Z1218,Z1218⟩,(R u45 (R u43 Z2113 43) 45),Z2889⟩,⟨⟨(R u107 Z551 107),Z5012,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u90 Z1451 90),(R Z7064 u16 16),(R u90 Z1451 90),(R u90 Z1451 90)⟩,(R u109 Z2323 109),(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z971,(R (R Z5412 u60 60) u124 124),Z971,Z971⟩,⟨Z1849,(R Z7386 u16 16),Z1849,Z1849⟩,Z2575⟩,⟨⟨(R u65 Z225 65),Z3880,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1108,(R (R Z5786 u60 60) u124 124),Z1108,Z1108⟩,Z2044,Z2786⟩,⟨⟨Z387,Z4802,Z387,Z387⟩,⟨(R Z1275 u26 26),Z6812,(R Z1275 u26 26),(R Z1275 u26 26)⟩,(R u43 Z2210 43),(R u43 Z3011 43)⟩,⟨⟨Z613,(R (R Z5048 u60 60) u124 124),Z613,Z613⟩,⟨(R u94 (R Z1569 u78 78) 94),(R Z7186 u16 16),(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,(R u109 Z2356 109),Z3359⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1000,(R (R Z5500 u60 60) u124 124),Z1000,Z1000⟩,⟨Z1886,Z7489,Z1886,Z1886⟩,(R Z2650 u60 60)⟩,⟨⟨Z264,(R (R Z4243 u60 60) u124 124),Z264,Z264⟩,⟨(R u23 Z1149 23),(R (R Z5850 u60 60) u124 124),(R u23 Z1149 23),(R u23 Z1149 23)⟩,Z2061,Z2834⟩,⟨⟨Z404,(R (R Z4880 u60 60) u124 124),Z404,Z404⟩,⟨(R u94 (R u90 Z1346 90) 94),(R Z6917 u16 16),(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,(R u107 Z2234 107),(R u109 Z3145 109)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5146 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u31 Z1588 31),(R Z7300 u16 16),(R u31 Z1588 31),(R u31 Z1588 31)⟩,(R Z2456 u64 64),Z3454⟩⟩,⟨⟨⟨Z158,Z3773,Z158,Z158⟩,⟨Z1022,Z5696,Z1022,Z1022⟩,⟨Z1956,Z7755,Z1956,Z1956⟩,Z2681⟩,⟨⟨(R Z299 u78 78),(R (R Z4544 u60 60) u124 124),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1167 23),Z6006,(R u23 Z1167 23),(R u23 Z1167 23)⟩,Z2082,(R Z2866 u64 64)⟩,⟨⟨(R u90 Z495 90),Z4932,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1410,Z6959,Z1410,Z1410⟩,(R u107 Z2273 107),Z3211⟩,⟨⟨Z810,(R (R Z5205 u60 60) u124 124),Z810,Z810⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7321 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2508 113),Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3555,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z821,Z5247,Z821,Z821⟩,⟨Z1754,(R Z7328 u16 16),Z1754,Z1754⟩,(R u113 Z2513 113)⟩,⟨⟨Z163,Z3800,Z163,Z163⟩,⟨Z1030,(R (R Z5714 u60 60) u124 124),Z1030,Z1030⟩,Z1967,(R u113 Z2714 113)⟩,⟨⟨(R u23 Z320 23),Z4596,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1204 23),(R Z6244 u16 16),(R u23 Z1204 23),(R u23 Z1204 23)⟩,Z2089,Z2873⟩,⟨⟨(R Z507 u78 78),(R (R Z4949 u60 60) u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1419,Z6979,Z1419,Z1419⟩,(R u45 Z2300 45),(R Z3263 u95 95)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,(R (R Z5311 u60 60) u124 124),Z895,Z895⟩,⟨Z1784,(R Z7356 u16 16),Z1784,Z1784⟩,(R u113 Z2549 113)⟩,⟨⟨Z187,Z3854,Z187,Z187⟩,⟨(R Z1091 u87 87),Z5755,(R Z1091 u87 87),(R Z1091 u87 87)⟩,Z2017,Z2763⟩,⟨⟨Z365,Z4747,Z365,Z365⟩,⟨Z1240,(R Z6772 u16 16),Z1240,Z1240⟩,Z2155,Z2963⟩,⟨⟨Z565,Z5029,Z565,Z565⟩,⟨(R u31 Z1477 31),Z7164,(R u31 Z1477 31),(R u31 Z1477 31)⟩,(R u109 Z2328 109),Z3318⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3682,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z988 u87 87),Z5459,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1859,(R Z7393 u16 16),Z1859,Z1859⟩,(R u113 Z2603 113)⟩,⟨⟨(R u65 Z233 65),Z3886,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u94 Z1126 94),(R (R Z5815 u60 60) u124 124),(R u94 Z1126 94),(R u94 Z1126 94)⟩,Z2050,(R u23 Z2797 23)⟩,⟨⟨Z392,Z4812,Z392,Z392⟩,⟨(R u90 Z1284 90),Z6833,(R u90 Z1284 90),(R u90 Z1284 90)⟩,(R u43 Z2222 43),(R u107 Z3044 107)⟩,⟨⟨Z618,(R (R Z5055 u60 60) u124 124),Z618,Z618⟩,⟨(R u31 (R u23 Z1577 23) 31),Z7234,(R u31 (R u23 Z1577 23) 31),(R u31 (R u23 Z1577 23) 31)⟩,(R u109 Z2363 109),Z3399⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1005,(R (R Z5660 u60 60) u124 124),Z1005,Z1005⟩,⟨(R u45 Z1892 45),Z7526,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2661⟩,⟨⟨Z277,Z4348,Z277,Z277⟩,⟨(R u31 (R u23 Z1156 23) 31),(R (R Z5860 u60 60) u124 124),(R u31 (R u23 Z1156 23) 31),(R u31 (R u23 Z1156 23) 31)⟩,Z2066,(R Z2839 u87 87)⟩,⟨⟨Z455,(R (R Z4895 u60 60) u124 124),Z455,Z455⟩,⟨(R u94 (R u90 Z1352 90) 94),(R Z6922 u16 16),(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,(R u107 Z2241 107),Z3158⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R (R Z5169 u60 60) u78 78) u124 124),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1625,(R Z7305 u16 16),Z1625,Z1625⟩,(R u128 Z2475 128),Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z826 u78 78),Z5258,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1769,(R Z7333 u16 16),Z1769,Z1769⟩,(R u113 Z2517 113)⟩,⟨⟨Z167,Z3823,Z167,Z167⟩,⟨Z1034,Z5730,Z1034,Z1034⟩,Z1981,(R u113 Z2725 113)⟩,⟨⟨Z333,(R (R Z4640 u60 60) u124 124),Z333,Z333⟩,⟨(R u23 Z1209 23),Z6725,(R u23 Z1209 23),(R u23 Z1209 23)⟩,Z2093,Z2878⟩,⟨⟨(R u43 Z521 43),(R (R Z4999 u60 60) u124 124),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1435 u26 26) u60 60),(R Z7037 u16 16),(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,(R u45 Z2310 45),(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3652,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z923 90),(R (R Z5370 u60 60) u124 124),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u107 Z1815 107),(R Z7377 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2553 113)⟩,⟨⟨Z191,Z3873,Z191,Z191⟩,⟨Z1096,Z5766,Z1096,Z1096⟩,Z2028,Z2776⟩,⟨⟨(R Z378 u16 16),(R Z4764 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1247,(R Z6776 u16 16),Z1247,Z1247⟩,Z2178,(R (R Z2972 u26 26) u60 60)⟩,⟨⟨(R Z588 u16 16),Z5035,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1518 u95 95),(R Z7176 u16 16),(R Z1518 u95 95),(R Z1518 u95 95)⟩,(R u45 Z2333 45),Z3326⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3688,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z992,(R (R Z5470 u60 60) u124 124),Z992,Z992⟩,⟨Z1876,Z7411,Z1876,Z1876⟩,(R u113 Z2614 113)⟩,⟨⟨Z247,Z4094,Z247,Z247⟩,⟨(R u94 Z1132 94),(R (R Z5832 u60 60) u124 124),(R u94 Z1132 94),(R u94 Z1132 94)⟩,Z2054,Z2815⟩,⟨⟨Z396,(R (R Z4856 u60 60) u124 124),Z396,Z396⟩,⟨(R u94 (R u90 Z1334 90) 94),Z6867,(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,(R u107 Z2226 107),(R u45 Z3108 45)⟩,⟨⟨(R u45 Z628 45),(R Z5072 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u31 (R u23 Z1581 23) 31),Z7279,(R u31 (R u23 Z1581 23) 31),(R u31 (R u23 Z1581 23) 31)⟩,(R u45 (R u43 Z2394 43) 45),Z3420⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1009,(R (R Z5677 u60 60) u124 124),Z1009,Z1009⟩,⟨(R u109 Z1925 109),Z7574,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2673⟩,⟨⟨Z289,(R (R Z4360 u60 60) u124 124),Z289,Z289⟩,⟨(R u23 Z1160 23),(R (R Z5866 u60 60) u124 124),(R u23 Z1160 23),(R u23 Z1160 23)⟩,Z2070,Z2852⟩,⟨⟨Z470,Z4903,Z470,Z470⟩,⟨(R u31 Z1361 31),(R Z6928 u16 16),(R u31 Z1361 31),(R u31 Z1361 31)⟩,(R u43 Z2246 43),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z772,(R (R (R Z5180 u60 60) u78 78) u124 124),Z772,Z772⟩,⟨(R u94 Z1665 94),(R Z7310 u16 16),(R u94 Z1665 94),(R u94 Z1665 94)⟩,(R u128 Z2481 128),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5276,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1773,(R Z7339 u16 16),Z1773,Z1773⟩,(R u49 Z2524 49)⟩,⟨⟨Z178,Z3829,Z178,Z178⟩,⟨Z1040,(R (R Z5744 u60 60) u124 124),Z1040,Z1040⟩,Z1989,Z2736⟩,⟨⟨(R Z347 u87 87),(R (R Z4700 u60 60) u124 124),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1215,(R Z6748 u16 16),Z1215,Z1215⟩,Z2098,(R u128 Z2884 128)⟩,⟨⟨(R u107 Z545 107),(R (R Z5009 u60 60) u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 Z1442 90),(R Z7055 u16 16),(R u90 Z1442 90),(R u90 Z1442 90)⟩,(R u109 Z2315 109),(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3660,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z956,(R (R Z5387 u60 60) u124 124),Z956,Z956⟩,⟨Z1833,(R Z7381 u16 16),Z1833,Z1833⟩,(R u113 Z2557 113)⟩,⟨⟨(R u1 Z200 1),Z3877,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1102,(R (R Z5780 u60 60) u124 124),Z1102,Z1102⟩,Z2038,Z2783⟩,⟨⟨Z382,(R (R Z4781 u60 60) u124 124),Z382,Z382⟩,⟨(R Z1252 u87 87),Z6788,(R Z1252 u87 87),(R Z1252 u87 87)⟩,Z2204,(R u90 Z2992 90)⟩,⟨⟨Z605,(R (R Z5044 u60 60) u124 124),Z605,Z605⟩,⟨(R u94 (R u90 Z1556 90) 94),(R Z7182 u16 16),(R u94 (R u90 Z1556 90) 94),(R u94 (R u90 Z1556 90) 94)⟩,(R u45 Z2337 45),Z3339⟩⟩,⟨⟨⟨Z88,Z3710,Z88,Z88⟩,⟨Z996,(R (R Z5491 u60 60) u124 124),Z996,Z996⟩,⟨Z1883,Z7430,Z1883,Z1883⟩,Z2640⟩,⟨⟨Z261,(R (R (R Z4180 u60 60) u78 78) u124 124),Z261,Z261⟩,⟨(R u94 Z1138 94),Z5837,(R u94 Z1138 94),(R u94 Z1138 94)⟩,Z2058,Z2821⟩,⟨⟨Z401,(R (R Z4865 u60 60) u124 124),Z401,Z401⟩,⟨(R u90 Z1342 90),Z6872,(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u107 Z2230 107),(R u109 Z3137 109)⟩,⟨⟨(R u109 Z663 109),(R (R (R Z5099 u60 60) u78 78) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u31 Z1585 31),(R Z7295 u16 16),(R u31 Z1585 31),(R u31 Z1585 31)⟩,(R u109 (R u107 Z2420 107) 109),Z3439⟩⟩,⟨⟨⟨Z148,Z3763,Z148,Z148⟩,⟨Z1019,(R (R Z5690 u60 60) u124 124),Z1019,Z1019⟩,⟨Z1943,Z7648,Z1943,Z1943⟩,(R Z2678 u124 124)⟩,⟨⟨Z296,(R (R Z4541 u60 60) u124 124),Z296,Z296⟩,⟨(R u23 Z1164 23),(R (R Z5872 u60 60) u124 124),(R u23 Z1164 23),(R u23 Z1164 23)⟩,Z2079,(R Z2861 u64 64)⟩,⟨⟨(R Z484 u26 26),Z4928,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1407 u95 95),Z6934,(R Z1407 u95 95),(R Z1407 u95 95)⟩,(R u107 Z2269 107),(R u128 (R u94 Z3199 94) 128)⟩,⟨⟨(R Z776 u95 95),(R (R (R Z5190 u60 60) u78 78) u124 124),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u128 Z1671 128),(R Z7316 u16 16),(R u128 Z1671 128),(R u128 Z1671 128)⟩,(R u49 Z2505 49),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3619,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5300 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1779,(R Z7346 u16 16),Z1779,Z1779⟩,(R u49 Z2528 49)⟩,⟨⟨Z183,Z3843,Z183,Z183⟩,⟨(R u23 Z1045 23),Z5749,(R u23 Z1045 23),(R u23 Z1045 23)⟩,Z1993,Z2750⟩,⟨⟨(R Z351 u87 87),(R (R Z4724 u60 60) u124 124),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1219,(R Z6766 u16 16),Z1219,Z1219⟩,(R u109 (R u107 Z2129 107) 109),(R u49 Z2902 49)⟩,⟨⟨(R u107 Z554 107),Z5017,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u90 Z1453 90),(R Z7065 u16 16),(R u90 Z1453 90),(R u90 Z1453 90)⟩,(R u109 Z2324 109),(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z983 u87 87),(R (R Z5415 u60 60) u124 124),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1850,(R Z7388 u16 16),Z1850,Z1850⟩,(R u49 Z2576 49)⟩,⟨⟨(R u65 Z226 65),Z3881,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1111,(R (R Z5787 u60 60) u124 124),Z1111,Z1111⟩,Z2046,Z2787⟩,⟨⟨Z388,Z4808,Z388,Z388⟩,⟨(R Z1278 u26 26),Z6819,(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u43 Z2212 43),(R u43 Z3018 43)⟩,⟨⟨Z614,Z5049,Z614,Z614⟩,⟨(R u31 Z1573 31),Z7203,(R u31 Z1573 31),(R u31 Z1573 31)⟩,(R u109 Z2357 109),Z3375⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3718,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1001,(R (R Z5503 u60 60) u124 124),Z1001,Z1001⟩,⟨Z1887,Z7502,Z1887,Z1887⟩,Z2651⟩,⟨⟨Z267,(R (R Z4244 u60 60) u124 124),Z267,Z267⟩,⟨(R u31 (R u23 Z1150 23) 31),(R (R Z5851 u60 60) u124 124),(R u31 (R u23 Z1150 23) 31),(R u31 (R u23 Z1150 23) 31)⟩,Z2062,(R Z2835 u87 87)⟩,⟨⟨Z405,Z4881,Z405,Z405⟩,⟨(R u90 Z1347 90),(R Z6918 u16 16),(R u90 Z1347 90),(R u90 Z1347 90)⟩,(R u107 Z2236 107),(R u109 Z3147 109)⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5154 u60 60) u78 78) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u31 (R u23 Z1589 23) 31),(R Z7301 u16 16),(R u31 (R u23 Z1589 23) 31),(R u31 (R u23 Z1589 23) 31)⟩,(R Z2457 u16 16),Z3455⟩⟩,⟨⟨⟨Z159,Z3793,Z159,Z159⟩,⟨Z1025,(R (R Z5699 u60 60) u124 124),Z1025,Z1025⟩,⟨Z1962,Z7823,Z1962,Z1962⟩,(R u49 Z2688 49)⟩,⟨⟨Z300,(R (R Z4577 u60 60) u124 124),Z300,Z300⟩,⟨(R u31 (R u23 Z1168 23) 31),Z6008,(R u31 (R u23 Z1168 23) 31),(R u31 (R u23 Z1168 23) 31)⟩,Z2084,Z2867⟩,⟨⟨(R u90 Z499 90),(R (R Z4934 u60 60) u124 124),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1411 u95 95),Z6967,(R Z1411 u95 95),(R Z1411 u95 95)⟩,(R u107 Z2275 107),(R Z3232 u64 64)⟩,⟨⟨Z811,Z5207,Z811,Z811⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7322 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2509 113),Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3561,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z822,Z5248,Z822,Z822⟩,⟨Z1755,(R Z7329 u16 16),Z1755,Z1755⟩,(R u113 Z2514 113)⟩,⟨⟨Z164,Z3810,Z164,Z164⟩,⟨Z1031,Z5716,Z1031,Z1031⟩,Z1968,(R u113 Z2718 113)⟩,⟨⟨Z328,(R (R Z4610 u60 60) u124 124),Z328,Z328⟩,⟨(R u23 Z1205 23),(R Z6265 u16 16),(R u23 Z1205 23),(R u23 Z1205 23)⟩,Z2090,(R u128 Z2874 128)⟩,⟨⟨Z512,(R (R Z4963 u60 60) u124 124),Z512,Z512⟩,⟨Z1421,Z6997,Z1421,Z1421⟩,(R u45 Z2301 45),(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3637,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z906,Z5312,Z906,Z906⟩,⟨(R u43 Z1789 43),(R Z7357 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2550 113)⟩,⟨⟨Z188,Z3861,Z188,Z188⟩,⟨Z1093,(R (R Z5758 u60 60) u124 124),Z1093,Z1093⟩,Z2018,Z2770⟩,⟨⟨Z366,(R (R Z4748 u60 60) u124 124),Z366,Z366⟩,⟨Z1243,(R Z6773 u16 16),Z1243,Z1243⟩,Z2170,(R (R Z2968 u26 26) u60 60)⟩,⟨⟨Z579,Z5032,Z579,Z579⟩,⟨(R Z1491 u30 30),(R Z7173 u16 16),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u45 Z2330 45),Z3320⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3683,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z989,Z5460,Z989,Z989⟩,⟨Z1862,Z7399,Z1862,Z1862⟩,(R u113 Z2604 113)⟩,⟨⟨(R u65 Z237 65),(R (R Z4038 u60 60) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1127,(R (R Z5825 u60 60) u124 124),Z1127,Z1127⟩,Z2051,(R u23 Z2803 23)⟩,⟨⟨Z393,Z4838,Z393,Z393⟩,⟨(R u90 Z1286 90),Z6842,(R u90 Z1286 90),(R u90 Z1286 90)⟩,(R u43 Z2223 43),(R u107 Z3045 107)⟩,⟨⟨(R u45 Z622 45),Z5056,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u31 Z1578 31),Z7251,(R u31 Z1578 31),(R u31 Z1578 31)⟩,(R Z2381 u78 78),Z3412⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1006,Z5663,Z1006,Z1006⟩,⟨Z1913,Z7554,Z1913,Z1913⟩,Z2664⟩,⟨⟨Z283,(R (R Z4357 u60 60) u124 124),Z283,Z283⟩,⟨(R u31 (R u23 Z1157 23) 31),(R (R Z5861 u60 60) u124 124),(R u31 (R u23 Z1157 23) 31),(R u31 (R u23 Z1157 23) 31)⟩,Z2067,Z2840⟩,⟨⟨Z459,(R (R Z4898 u60 60) u124 124),Z459,Z459⟩,⟨(R u90 Z1353 90),(R Z6925 u16 16),(R u90 Z1353 90),(R u90 Z1353 90)⟩,Z2242,Z3163⟩,⟨⟨Z724,(R Z5170 u78 78),Z724,Z724⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z7307 u16 16),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u128 Z2477 128),Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z827 u78 78),(R (R Z5265 u60 60) u124 124),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1770,(R Z7336 u16 16),Z1770,Z1770⟩,(R u113 Z2519 113)⟩,⟨⟨Z173,Z3826,Z173,Z173⟩,⟨Z1036,(R (R Z5735 u60 60) u124 124),Z1036,Z1036⟩,Z1982,(R u113 Z2726 113)⟩,⟨⟨Z335,(R (R Z4664 u60 60) u124 124),Z335,Z335⟩,⟨(R u23 Z1210 23),(R Z6732 u16 16),(R u23 Z1210 23),(R u23 Z1210 23)⟩,Z2094,(R u128 Z2880 128)⟩,⟨⟨(R u43 Z522 43),Z5001,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1437 u26 26) u60 60),Z7041,(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,(R u45 Z2311 45),(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3653,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z924 90),Z5372,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u107 Z1819 107),(R Z7378 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2554 113)⟩,⟨⟨Z192,Z3874,Z192,Z192⟩,⟨Z1098,Z5770,Z1098,Z1098⟩,Z2029,Z2777⟩,⟨⟨(R Z379 u16 16),(R (R (R Z4765 u60 60) u78 78) u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1248 u87 87),(R Z6777 u16 16),(R Z1248 u87 87),(R Z1248 u87 87)⟩,Z2201,(R u90 Z2979 90)⟩,⟨⟨(R Z590 u16 16),(R (R Z5039 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u94 (R u90 Z1546 90) 94),(R Z7177 u16 16),(R u94 (R u90 Z1546 90) 94),(R u94 (R u90 Z1546 90) 94)⟩,(R u45 Z2334 45),Z3327⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3691,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z993,(R (R Z5478 u60 60) u124 124),Z993,Z993⟩,⟨Z1878,Z7419,Z1878,Z1878⟩,(R u113 Z2616 113)⟩,⟨⟨Z249,(R (R Z4110 u60 60) u124 124),Z249,Z249⟩,⟨Z1133,Z5833,Z1133,Z1133⟩,Z2055,Z2816⟩,⟨⟨Z398,Z4857,Z398,Z398⟩,⟨(R u94 (R u90 Z1338 90) 94),Z6869,(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,(R u107 Z2227 107),(R u45 Z3113 45)⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5085 u60 60) u78 78) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u31 Z1582 31),Z7280,(R u31 Z1582 31),(R u31 Z1582 31)⟩,(R u45 (R u43 Z2395 43) 45),Z3433⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1016,Z5678,Z1016,Z1016⟩,⟨(R u109 Z1930 109),Z7593,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2675 u124 124)⟩,⟨⟨Z292,(R (R Z4502 u60 60) u124 124),Z292,Z292⟩,⟨(R u23 Z1161 23),(R (R Z5867 u60 60) u124 124),(R u23 Z1161 23),(R u23 Z1161 23)⟩,Z2076,Z2853⟩,⟨⟨Z472,(R Z4917 u78 78),Z472,Z472⟩,⟨Z1362,(R Z6929 u16 16),Z1362,Z1362⟩,(R u43 Z2247 43),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z773 u95 95),(R (R (R Z5184 u60 60) u78 78) u124 124),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R u128 (R u94 Z1666 94) 128),(R Z7313 u16 16),(R u128 (R u94 Z1666 94) 128),(R u128 (R u94 Z1666 94) 128)⟩,Z2483,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5282 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1774,(R Z7340 u16 16),Z1774,Z1774⟩,(R u49 Z2525 49)⟩,⟨⟨Z179,Z3830,Z179,Z179⟩,⟨Z1041,Z5745,Z1041,Z1041⟩,Z1990,Z2743⟩,⟨⟨Z348,(R (R Z4710 u60 60) u124 124),Z348,Z348⟩,⟨Z1216,Z6758,Z1216,Z1216⟩,Z2100,Z2885⟩,⟨⟨(R u107 Z547 107),Z5010,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1445,(R Z7056 u16 16),Z1445,Z1445⟩,(R u109 Z2316 109),(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z960,(R (R Z5405 u60 60) u124 124),Z960,Z960⟩,⟨Z1837,(R Z7383 u16 16),Z1837,Z1837⟩,(R u113 Z2558 113)⟩,⟨⟨(R u1 Z206 1),Z3878,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1105,(R (R Z5783 u60 60) u124 124),Z1105,Z1105⟩,Z2041,Z2784⟩,⟨⟨Z384,Z4783,Z384,Z384⟩,⟨Z1253,Z6796,Z1253,Z1253⟩,Z2205,(R Z2993 u124 124)⟩,⟨⟨Z608,Z5045,Z608,Z608⟩,⟨(R u94 (R u90 Z1558 90) 94),(R Z7183 u16 16),(R u94 (R u90 Z1558 90) 94),(R u94 (R u90 Z1558 90) 94)⟩,(R u45 Z2338 45),Z3351⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3712,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z997,(R (R Z5496 u60 60) u124 124),Z997,Z997⟩,⟨Z1884,Z7448,Z1884,Z1884⟩,Z2647⟩,⟨⟨Z262,(R (R Z4241 u60 60) u124 124),Z262,Z262⟩,⟨(R u94 Z1141 94),(R (R Z5847 u60 60) u124 124),(R u94 Z1141 94),(R u94 Z1141 94)⟩,Z2059,Z2827⟩,⟨⟨Z402,Z4867,Z402,Z402⟩,⟨(R u94 (R u90 Z1344 90) 94),(R Z6885 u16 16),(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,(R u107 Z2232 107),(R u109 Z3141 109)⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5135 u60 60) u78 78) u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u31 (R u23 Z1586 23) 31),(R Z7296 u16 16),(R u31 (R u23 Z1586 23) 31),(R u31 (R u23 Z1586 23) 31)⟩,(R u109 (R u107 Z2421 107) 109),Z3451⟩⟩,⟨⟨⟨Z149,Z3764,Z149,Z149⟩,⟨Z1020,Z5691,Z1020,Z1020⟩,⟨Z1944,Z7674,Z1944,Z1944⟩,(R Z2679 u124 124)⟩,⟨⟨(R Z297 u78 78),(R (R Z4542 u60 60) u124 124),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u31 (R u23 Z1165 23) 31),Z5887,(R u31 (R u23 Z1165 23) 31),(R u31 (R u23 Z1165 23) 31)⟩,Z2080,(R Z2864 u64 64)⟩,⟨⟨(R u90 Z488 90),Z4929,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1408 u95 95),Z6942,(R Z1408 u95 95),(R Z1408 u95 95)⟩,(R u107 Z2270 107),(R u128 (R u94 Z3200 94) 128)⟩,⟨⟨Z808,(R (R (R Z5191 u60 60) u78 78) u124 124),Z808,Z808⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7318 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2506 113),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3620,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5304 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1780,(R Z7347 u16 16),Z1780,Z1780⟩,(R u49 Z2529 49)⟩,⟨⟨Z184,Z3847,Z184,Z184⟩,⟨Z1067,(R (R Z5750 u60 60) u124 124),Z1067,Z1067⟩,Z1994,Z2754⟩,⟨⟨(R Z352 u87 87),(R (R Z4726 u60 60) u124 124),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1220,(R Z6767 u16 16),Z1220,Z1220⟩,(R u109 (R u107 Z2139 107) 109),Z2942⟩,⟨⟨(R u107 Z556 107),(R (R Z5018 u60 60) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1456,(R Z7066 u16 16),Z1456,Z1456⟩,(R u109 Z2325 109),(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z984 u87 87),(R (R Z5416 u60 60) u124 124),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1853,(R Z7389 u16 16),Z1853,Z1853⟩,(R u49 Z2579 49)⟩,⟨⟨(R u65 Z227 65),Z3882,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1114,(R (R Z5811 u60 60) u124 124),Z1114,Z1114⟩,Z2047,Z2793⟩,⟨⟨Z389,Z4809,Z389,Z389⟩,⟨(R Z1279 u26 26),Z6823,(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u43 Z2214 43),(R u107 Z3037 107)⟩,⟨⟨Z615,(R (R Z5051 u60 60) u124 124),Z615,Z615⟩,⟨(R u31 (R u23 Z1574 23) 31),Z7215,(R u31 (R u23 Z1574 23) 31),(R u31 (R u23 Z1574 23) 31)⟩,(R u109 Z2358 109),Z3392⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3721,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1002,(R (R Z5506 u60 60) u124 124),Z1002,Z1002⟩,⟨Z1888,Z7506,Z1888,Z1888⟩,(R Z2652 u60 60)⟩,⟨⟨Z268,Z4294,Z268,Z268⟩,⟨(R u23 Z1152 23),(R (R Z5854 u60 60) u124 124),(R u23 Z1152 23),(R u23 Z1152 23)⟩,Z2063,(R Z2836 u87 87)⟩,⟨⟨Z406,Z4882,Z406,Z406⟩,⟨(R u90 Z1349 90),(R Z6919 u16 16),(R u90 Z1349 90),(R u90 Z1349 90)⟩,(R u107 Z2238 107),(R u109 Z3150 109)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R (R Z5162 u60 60) u78 78) u124 124),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u31 (R u23 Z1590 23) 31),(R Z7302 u16 16),(R u31 (R u23 Z1590 23) 31),(R u31 (R u23 Z1590 23) 31)⟩,(R (R Z2458 u16 16) u64 64),Z3456⟩⟩,⟨⟨⟨Z160,Z3794,Z160,Z160⟩,⟨Z1026,(R (R Z5702 u60 60) u124 124),Z1026,Z1026⟩,⟨Z1964,Z7837,Z1964,Z1964⟩,(R u113 Z2708 113)⟩,⟨⟨(R u23 Z308 23),(R (R Z4578 u60 60) u124 124),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1201,(R Z6233 u16 16),Z1201,Z1201⟩,Z2085,(R u128 Z2868 128)⟩,⟨⟨Z500,Z4935,Z500,Z500⟩,⟨(R Z1412 u95 95),Z6972,(R Z1412 u95 95),(R Z1412 u95 95)⟩,(R u107 Z2277 107),(R u128 Z3238 128)⟩,⟨⟨Z812,Z5211,Z812,Z812⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7325 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2510 113),Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3581,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z823,(R (R Z5255 u60 60) u124 124),Z823,Z823⟩,⟨Z1756,(R Z7330 u16 16),Z1756,Z1756⟩,(R u113 Z2515 113)⟩,⟨⟨Z165,Z3816,Z165,Z165⟩,⟨Z1032,(R (R Z5722 u60 60) u124 124),Z1032,Z1032⟩,Z1969,(R u113 Z2719 113)⟩,⟨⟨Z330,(R (R Z4612 u60 60) u124 124),Z330,Z330⟩,⟨(R u23 Z1206 23),(R Z6278 u16 16),(R u23 Z1206 23),(R u23 Z1206 23)⟩,Z2091,(R u128 Z2875 128)⟩,⟨⟨(R u43 Z516 43),Z4994,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1430,Z7018,Z1430,Z1430⟩,(R u45 Z2306 45),(R u128 Z3293 128)⟩⟩,⟨⟨⟨Z35,Z3639,Z35,Z35⟩,⟨(R Z907 u26 26),(R (R Z5324 u60 60) u124 124),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u43 Z1793 43),(R Z7358 u16 16),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u113 Z2551 113)⟩,⟨⟨Z189,Z3866,Z189,Z189⟩,⟨(R Z1094 u87 87),Z5764,(R Z1094 u87 87),(R Z1094 u87 87)⟩,Z2020,Z2772⟩,⟨⟨(R Z374 u16 16),(R Z4753 u78 78),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1244,(R Z6774 u16 16),Z1244,Z1244⟩,Z2175,(R (R Z2970 u26 26) u60 60)⟩,⟨⟨(R Z586 u16 16),(R (R Z5033 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u94 Z1497 94),(R Z7174 u16 16),(R u94 Z1497 94),(R u94 Z1497 94)⟩,(R u45 Z2331 45),Z3321⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3684,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z990,(R (R Z5461 u60 60) u124 124),Z990,Z990⟩,⟨Z1863,Z7401,Z1863,Z1863⟩,(R u113 Z2605 113)⟩,⟨⟨(R u65 Z239 65),(R (R Z4040 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 Z1129 94),(R (R Z5829 u60 60) u124 124),(R u94 Z1129 94),(R u94 Z1129 94)⟩,Z2052,(R u23 Z2807 23)⟩,⟨⟨Z394,(R (R Z4846 u60 60) u124 124),Z394,Z394⟩,⟨(R u90 Z1287 90),Z6843,(R u90 Z1287 90),(R u90 Z1287 90)⟩,(R u43 Z2224 43),(R Z3047 u124 124)⟩,⟨⟨(R u45 Z625 45),(R (R (R Z5070 u60 60) u78 78) u124 124),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u31 Z1579 31),Z7253,(R u31 Z1579 31),(R u31 Z1579 31)⟩,(R u45 (R u43 Z2383 43) 45),Z3417⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3741,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1007,(R (R Z5669 u60 60) u124 124),Z1007,Z1007⟩,⟨(R u109 Z1918 109),Z7561,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2667⟩,⟨⟨Z285,(R (R Z4358 u60 60) u124 124),Z285,Z285⟩,⟨(R u23 Z1158 23),(R (R Z5863 u60 60) u124 124),(R u23 Z1158 23),(R u23 Z1158 23)⟩,Z2068,Z2841⟩,⟨⟨Z460,(R (R Z4901 u60 60) u124 124),Z460,Z460⟩,⟨(R u90 Z1357 90),(R Z6926 u16 16),(R u90 Z1357 90),(R u90 Z1357 90)⟩,(R u43 Z2243 43),(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z746 u16 16),(R Z5174 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u94 Z1662 94),(R Z7308 u16 16),(R u94 Z1662 94),(R u94 Z1662 94)⟩,(R u128 Z2478 128),Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z829 u78 78),Z5266,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1771,(R Z7337 u16 16),Z1771,Z1771⟩,(R u113 Z2521 113)⟩,⟨⟨Z175,Z3827,Z175,Z175⟩,⟨Z1037,(R (R Z5740 u60 60) u124 124),Z1037,Z1037⟩,Z1985,Z2731⟩,⟨⟨Z341,(R (R Z4684 u60 60) u124 124),Z341,Z341⟩,⟨(R u23 Z1211 23),Z6742,(R u23 Z1211 23),(R u23 Z1211 23)⟩,Z2095,(R u128 Z2881 128)⟩,⟨⟨(R u43 Z531 43),Z5006,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1439 u26 26) u60 60),(R Z7053 u16 16),(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,(R u45 Z2312 45),(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3654,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z932,Z5373,Z932,Z932⟩,⟨(R u107 Z1827 107),(R Z7379 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2555 113)⟩,⟨⟨Z193,Z3875,Z193,Z193⟩,⟨Z1099,(R (R Z5771 u60 60) u124 124),Z1099,Z1099⟩,Z2032,Z2779⟩,⟨⟨Z380,(R Z4766 u78 78),Z380,Z380⟩,⟨(R Z1249 u87 87),Z6783,(R Z1249 u87 87),(R Z1249 u87 87)⟩,Z2202,(R u90 Z2982 90)⟩,⟨⟨(R Z591 u16 16),Z5041,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u94 (R u90 Z1550 90) 94),(R Z7178 u16 16),(R u94 (R u90 Z1550 90) 94),(R u94 (R u90 Z1550 90) 94)⟩,(R u45 Z2335 45),Z3328⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z994,(R (R Z5485 u60 60) u124 124),Z994,Z994⟩,⟨Z1879,Z7424,Z1879,Z1879⟩,(R u113 Z2617 113)⟩,⟨⟨Z255,(R (R Z4112 u60 60) u124 124),Z255,Z255⟩,⟨(R u94 Z1135 94),(R (R Z5835 u60 60) u124 124),(R u94 Z1135 94),(R u94 Z1135 94)⟩,Z2056,Z2818⟩,⟨⟨Z399,Z4858,Z399,Z399⟩,⟨(R u94 (R u90 Z1339 90) 94),Z6870,(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,(R u107 Z2228 107),(R u45 Z3115 45)⟩,⟨⟨(R u109 Z659 109),(R Z5094 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u31 (R u23 Z1583 23) 31),(R Z7293 u16 16),(R u31 (R u23 Z1583 23) 31),(R u31 (R u23 Z1583 23) 31)⟩,(R u109 (R u107 Z2409 107) 109),Z3434⟩⟩,⟨⟨⟨Z139,Z3760,Z139,Z139⟩,⟨Z1017,(R (R Z5684 u60 60) u124 124),Z1017,Z1017⟩,⟨(R u109 Z1931 109),Z7627,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2676 u124 124)⟩,⟨⟨(R Z294 u78 78),(R (R Z4504 u60 60) u124 124),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u31 (R u23 Z1162 23) 31),(R (R Z5869 u60 60) u124 124),(R u31 (R u23 Z1162 23) 31),(R u31 (R u23 Z1162 23) 31)⟩,Z2077,Z2856⟩,⟨⟨Z477,(R (R (R Z4918 u60 60) u78 78) u124 124),Z477,Z477⟩,⟨(R u31 Z1365 31),(R Z6930 u16 16),(R u31 Z1365 31),(R u31 Z1365 31)⟩,(R u43 Z2249 43),(R u94 Z3193 94)⟩,⟨⟨(R Z774 u95 95),(R (R (R Z5187 u60 60) u78 78) u124 124),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R u128 (R u94 Z1667 94) 128),(R Z7314 u16 16),(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,(R u49 Z2490 49),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3617,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5289 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1775,(R Z7341 u16 16),Z1775,Z1775⟩,(R u49 Z2526 49)⟩,⟨⟨Z180,Z3831,Z180,Z180⟩,⟨Z1042,(R (R Z5747 u60 60) u124 124),Z1042,Z1042⟩,Z1991,Z2748⟩,⟨⟨(R Z349 u87 87),(R (R Z4712 u60 60) u124 124),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1217,(R Z6764 u16 16),Z1217,Z1217⟩,(R u45 (R u43 Z2103 43) 45),(R u128 Z2886 128)⟩,⟨⟨(R u107 Z548 107),Z5011,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1447,(R Z7062 u16 16),Z1447,Z1447⟩,(R u109 Z2317 109),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z970,(R (R Z5409 u60 60) u124 124),Z970,Z970⟩,⟨Z1841,(R Z7384 u16 16),Z1841,Z1841⟩,Z2574⟩,⟨⟨(R u65 Z221 65),Z3879,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1107,Z5784,Z1107,Z1107⟩,Z2043,Z2785⟩,⟨⟨Z385,(R (R Z4796 u60 60) u124 124),Z385,Z385⟩,⟨Z1254,Z6800,Z1254,Z1254⟩,Z2206,Z2999⟩,⟨⟨Z612,Z5047,Z612,Z612⟩,⟨(R u94 (R u90 Z1563 90) 94),(R Z7184 u16 16),(R u94 (R u90 Z1563 90) 94),(R u94 (R u90 Z1563 90) 94)⟩,(R u45 Z2339 45),Z3357⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3713,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z998,Z5499,Z998,Z998⟩,⟨Z1885,Z7449,Z1885,Z1885⟩,(R Z2649 u60 60)⟩,⟨⟨Z263,(R (R Z4242 u60 60) u124 124),Z263,Z263⟩,⟨Z1144,Z5848,Z1144,Z1144⟩,Z2060,Z2830⟩,⟨⟨Z403,(R (R Z4873 u60 60) u124 124),Z403,Z403⟩,⟨(R u94 (R u90 Z1345 90) 94),(R Z6901 u16 16),(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,(R u107 Z2233 107),(R u109 Z3143 109)⟩,⟨⟨(R Z665 u78 78),(R (R (R Z5145 u60 60) u78 78) u124 124),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u31 (R u23 Z1587 23) 31),(R Z7297 u16 16),(R u31 (R u23 Z1587 23) 31),(R u31 (R u23 Z1587 23) 31)⟩,Z2435,Z3452⟩⟩,⟨⟨⟨Z152,Z3765,Z152,Z152⟩,⟨Z1021,(R (R Z5695 u60 60) u124 124),Z1021,Z1021⟩,⟨Z1955,Z7682,Z1955,Z1955⟩,(R Z2680 u124 124)⟩,⟨⟨(R Z298 u78 78),(R (R Z4543 u60 60) u124 124),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u31 (R u23 Z1166 23) 31),Z5963,(R u31 (R u23 Z1166 23) 31),(R u31 (R u23 Z1166 23) 31)⟩,Z2081,(R Z2865 u64 64)⟩,⟨⟨Z489,Z4930,Z489,Z489⟩,⟨(R Z1409 u95 95),Z6947,(R Z1409 u95 95),(R Z1409 u95 95)⟩,(R u107 Z2272 107),(R u94 Z3204 94)⟩,⟨⟨Z809,Z5197,Z809,Z809⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z7320 u16 16),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2507 113),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3632,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5307 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1781,(R Z7348 u16 16),Z1781,Z1781⟩,(R u49 Z2530 49)⟩,⟨⟨Z185,Z3848,Z185,Z185⟩,⟨(R Z1089 u87 87),(R (R Z5751 u60 60) u124 124),(R Z1089 u87 87),(R Z1089 u87 87)⟩,Z1995,Z2755⟩,⟨⟨Z353,(R (R Z4728 u60 60) u124 124),Z353,Z353⟩,⟨Z1221,(R Z6768 u16 16),Z1221,Z1221⟩,(R u109 (R u107 Z2140 107) 109),Z2946⟩,⟨⟨(R u107 Z557 107),Z5022,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1464 u124 124),Z7155,(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u109 Z2326 109),(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3679,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z985 u87 87),Z5443,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1856,(R Z7390 u16 16),Z1856,Z1856⟩,(R u49 Z2587 49)⟩,⟨⟨(R u65 Z231 65),Z3884,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1119 u30 30),Z5812,(R Z1119 u30 30),(R Z1119 u30 30)⟩,Z2048,Z2795⟩,⟨⟨Z390,(R (R Z4810 u60 60) u124 124),Z390,Z390⟩,⟨(R u90 Z1281 90),Z6824,(R u90 Z1281 90),(R u90 Z1281 90)⟩,(R u43 Z2216 43),(R u107 Z3041 107)⟩,⟨⟨Z616,Z5052,Z616,Z616⟩,⟨(R u31 Z1575 31),Z7232,(R u31 Z1575 31),(R u31 Z1575 31)⟩,(R u109 Z2360 109),Z3393⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1003,(R (R Z5507 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1889,Z7507,Z1889,Z1889⟩,(R Z2653 u60 60)⟩,⟨⟨Z270,(R (R Z4304 u60 60) u124 124),Z270,Z270⟩,⟨(R u31 (R u23 Z1153 23) 31),(R (R Z5857 u60 60) u124 124),(R u31 (R u23 Z1153 23) 31),(R u31 (R u23 Z1153 23) 31)⟩,Z2064,(R Z2837 u87 87)⟩,⟨⟨(R u1 Z414 1),(R (R Z4886 u60 60) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R u90 Z1350 90) 94),(R Z6920 u16 16),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,(R u107 Z2239 107),(R u109 Z3151 109)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5166 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u31 Z1591 31),(R Z7303 u16 16),(R u31 Z1591 31),(R u31 Z1591 31)⟩,(R (R Z2459 u16 16) u64 64),Z3458⟩⟩,⟨⟨⟨Z161,Z3797,Z161,Z161⟩,⟨Z1027,(R (R Z5705 u60 60) u124 124),Z1027,Z1027⟩,Z1965,(R u113 Z2712 113)⟩,⟨⟨Z309,(R (R Z4580 u60 60) u124 124),Z309,Z309⟩,⟨(R u23 Z1202 23),(R Z6235 u16 16),(R u23 Z1202 23),(R u23 Z1202 23)⟩,Z2086,Z2870⟩,⟨⟨(R u90 Z501 90),Z4936,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1413,Z6976,Z1413,Z1413⟩,(R Z2294 u124 124),(R u128 Z3239 128)⟩,⟨⟨Z813,(R (R Z5219 u60 60) u124 124),Z813,Z813⟩,⟨Z1731,(R Z7326 u16 16),Z1731,Z1731⟩,(R u113 Z2511 113),Z3534⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22227 ok22227)
