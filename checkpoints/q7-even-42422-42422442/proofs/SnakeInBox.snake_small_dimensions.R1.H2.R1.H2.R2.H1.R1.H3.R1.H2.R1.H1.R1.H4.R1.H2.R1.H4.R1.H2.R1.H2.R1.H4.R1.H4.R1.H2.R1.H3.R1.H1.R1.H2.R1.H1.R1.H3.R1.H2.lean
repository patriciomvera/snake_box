import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s32583 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445854496202495295672) (lf 140750642249788) (lf 57349)) (node (lf 128104447402121) (lf 123158389719136) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302181895) (lf 1135020365459718222) (lf 5302181895) (lf 5302181895)) (node (lf 7047258149) (lf 139651399532616) (lf 7047258149) (lf 7047258149))) (node (node (lf 110511187435657) (lf 141303956250817) (lf 110511187435657) (lf 110511187435657)) (node (lf 62126769446953) (lf 12214255651) (lf 62126769446953) (lf 62126769446953)) (node (lf 15906480331) (lf 8265096191712208519192) (lf 15906480331) (lf 15906480331)) (node (lf 9150666052579048063176) (lf 9372081006510169096264) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14027202705) (lf 3359031) (lf 14027202705) (lf 14027202705)) (node (lf 1515577) (lf 1135043458626453624) (lf 1515577) (lf 1515577)) (node (lf 8855446076609906966672) (lf 9298275992726942973982) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 69826438094895) (lf 127557509644348) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1843393) (lf 3228009) (lf 1843393) (lf 1843393)) (node (lf 69823216705583) (lf 112159850332206) (lf 69823216705583) (lf 69823216705583)) (node (lf 761931) (lf 13690830894) (lf 761931) (lf 761931)) (node (lf 68727597867123) (lf 140749836845076) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 1204363) (lf 16846250171) (lf 1153035866970128452) (lf 1204363)) (node (lf 8560118009301034107016) (lf 1080971123154092056) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57730333810761) (lf 7526983234382605828120) (lf 57730333810761) (lf 57730333810761)) (node (lf 15369543845) (lf 136354475212896) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476787339) (lf 3547567) (lf 11476787339) (lf 11476787339)) (node (lf 1080969475564830864) (lf 16644333688) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 131405666967751) (lf 1008900885134966814) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846266603) (lf 116007604027400) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268893331) (lf 3440961) (lf 10268893331) (lf 10268893331)) (node (lf 101717107875993) (lf 1134990678645768216) (lf 101717107875993) (lf 101717107875993)) (node (lf 118761551708356) (lf 112161460944936) (lf 118761551708356) (lf 118761551708356)) (node (lf 1144045712696983758) (lf 1062977069569114216) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 125905692598437) (lf 3506545) (lf 125905692598437) (lf 125905692598437)) (node (lf 1144019871287656606) (lf 16107307120) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6510321749) (lf 918839882200645678) (lf 6510321749) (lf 6510321749)) (node (lf 9298276040563618513108) (lf 1153025969217847332) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 13221798021) (lf 14093884496544902529118) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125925) (lf 1008895937332641822) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668971721) (lf 918817891967942680) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 7379562422871689527354) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 3522841) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 1008911880586788928) (lf 1499191) (lf 1499191)) (node (lf 62127843434569) (lf 116558836432926) (lf 62127843434569) (lf 62127843434569)) (node (lf 13429788191944845590604) (lf 122606552842276) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10268893321) (lf 3391821) (lf 10268893321) (lf 10268893321)) (node (lf 67624193466427) (lf 1144001176435408926) (lf 67624193466427) (lf 67624193466427)) (node (lf 1777815) (lf 1409070) (lf 1777815) (lf 1777815)) (node (lf 13577312604388730732592) (lf 8560081958509419560968) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1035920284480454790) (lf 3391869) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 141300197744817) (lf 927843787484020794) (lf 141300197744817) (lf 141300197744817)) (node (lf 12986944728738600517712) (lf 102266795671606) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16712130803) (lf 1153018273038991402) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 11208417415) (lf 9408965512754617893054) (lf 11208417415) (lf 11208417415)) (node (lf 34637770743847) (lf 136350985904248) (lf 34637770743847) (lf 34637770743847)) (node (lf 15772278987) (lf 138548666662936) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803303) (lf 7527172407557188288576) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14026940559) (lf 3309863) (lf 14026940559) (lf 14026940559)) (node (lf 105015777091751) (lf 1080976073842098252) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912858284177) (lf 8265006123018195828766) (lf 114912858284177) (lf 114912858284177)) (node (lf 139104127393965) (lf 1071972721200316458) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10551960982613777367054) (lf 3440987) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 173731159187514) (lf 1409168) (lf 173731159187514) (lf 173731159187514)) (node (lf 8120967257) (lf 17047060606) (lf 8120967257) (lf 8120967257)) (node (lf 141303419314353) (lf 7010555459613533536270) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 31338833158153) (lf 13087637648) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734412128261) (lf 954873081829687368) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876163) (lf 136351925076026) (lf 1876163) (lf 1876163)) (node (lf 13872496543862660726840) (lf 8707718983484380266544) (lf 13872496543862660726840) (lf 13872496543862660726840))))) (node (node (node (node (lf 155655) (lf 8389615723) (lf 1071984262045827132) (lf 155655)) (node (lf 101716168319113) (lf 138551552508028) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512007) (lf 1135030261064368224) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 136353133035596) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379382255801213173892) (lf 9482770504547611443392) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1369155863667154984) (lf 12483584058) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 15906480325) (lf 9372080980121890029592) (lf 15906480325) (lf 15906480325)) (node (lf 9150666052579047833768) (lf 9372081008709192351820) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 115460667523219) (lf 3178809) (lf 115460667523219) (lf 115460667523219)) (node (lf 31339772715033) (lf 83572547764248) (lf 31339772715033) (lf 31339772715033)) (node (lf 696403) (lf 819747494782418984) (lf 696403) (lf 696403)) (node (lf 140203907735787) (lf 17180647484) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 319523) (lf 3178861) (lf 319523) (lf 319523)) (node (lf 69823216672799) (lf 131951059927086) (lf 69823216672799) (lf 69823216672799)) (node (lf 1007699) (lf 16643981358) (lf 1007699) (lf 1007699)) (node (lf 68727597867093) (lf 6494001601647080685604) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 7158066364012550996100) (lf 68727329366077) (lf 1153055658985029712) (lf 7158066364012550996100)) (node (lf 10994736874783047434250) (lf 878294296917508126) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 99135754527527676485877768) (lf 7379454317788934766616) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7986815079) (lf 138555109113976) (lf 7986815079) (lf 7986815079))) (node (node (lf 11611021451) (lf 3293449) (lf 11611021451) (lf 11611021451)) (node (lf 11289920815357227327522) (lf 16913031292) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 131405532717199) (lf 837756396002197534) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943819) (lf 116008006352910) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671546515) (lf 3547567) (lf 10671546515) (lf 10671546515)) (node (lf 136902151184553) (lf 86871082647582) (lf 136902151184553) (lf 136902151184553)) (node (lf 974937) (lf 138549740404776) (lf 974937) (lf 974937)) (node (lf 62129856946225) (lf 140753462091886) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1026913085091496068) (lf 3277173) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 35738356260913) (lf 837769595913191478) (lf 35738356260913) (lf 35738356260913)) (node (lf 8389369941) (lf 1116998268757737518) (lf 8389369941) (lf 8389369941)) (node (lf 1135041812513980628) (lf 1153018272770555942) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 2617319431) (lf 115457101795695841518534718) (lf 2617319431) (lf 2617319431)) (node (lf 15906250925) (lf 1134996726899245086) (lf 15906250925) (lf 15906250925)) (node (lf 7969930299079227113608) (lf 1134990677302951960) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 9371810782835944980538) (lf 1908841) (lf 1908841))) (node (node (lf 9961593105863866925062) (lf 3473695) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 31339772698647) (lf 918844288233209928) (lf 31339772698647) (lf 31339772698647)) (node (lf 62128917192781) (lf 138549069316126) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057873069) (lf 1062965521677123622) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14563877001) (lf 3490127) (lf 14563877001) (lf 14563877001)) (node (lf 94905178124558541550665754) (lf 837761899331797032) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827015) (lf 136350985551918) (lf 1827015) (lf 1827015)) (node (lf 132507192107185) (lf 1062924286098374664) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 26940786663461) (lf 3359103) (lf 26940786663461) (lf 26940786663461)) (node (lf 17248559289) (lf 1135009370343440442) (lf 17248559289) (lf 17248559289)) (node (lf 15101272273) (lf 123157516910646) (lf 15101272273) (lf 15101272273)) (node (lf 17114783987) (lf 1044928579018129450) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 40133852209159) (lf 141304359002305) (lf 40133852209159) (lf 40133852209159)) (node (lf 61027123585067) (lf 107214866432046) (lf 61027123585067) (lf 61027123585067)) (node (lf 44535388921925) (lf 8264979098121896673304) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835915945) (lf 8265060184905422045248) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11879456911) (lf 3244331) (lf 11879456911) (lf 11879456911)) (node (lf 135802102669479) (lf 1008922877850550356) (lf 135802102669479) (lf 135802102669479)) (node (lf 132505178579145) (lf 8265042151815214858270) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298240007368015970476) (lf 950367285326413872) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 999903581552427150) (lf 3440993) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 35738356244511) (lf 112161729937484) (lf 35738356244511) (lf 35738356244511)) (node (lf 8120901657) (lf 1008918478260535372) (lf 8120901657) (lf 8120901657)) (node (lf 9445818464107210014896) (lf 1153022669206519822) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 57728186064937) (lf 1335440) (lf 57728186064937) (lf 57728186064937)) (node (lf 117111747322053) (lf 1135017066924834888) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 112163071557696) (lf 1892547) (lf 1892547)) (node (lf 141303956283625) (lf 855785088431390776) (lf 141303956283625) (lf 141303956283625))))) (node (node (node (node (lf 1138821) (lf 17114833147) (lf 140753461166140) (lf 1138821)) (node (lf 128105521225897) (lf 107212584632344) (lf 128105521225897) (lf 128105521225897)) (node (lf 1646665) (lf 1144046256412147824) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 136353267253326) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379454317793767399556) (lf 3195139) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 132504104607917) (lf 13423370312) (lf 132504104607917) (lf 132504104607917)) (node (lf 100949364644900102929465414) (lf 7084306415907579953182) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8255283307) (lf 9298276022413756923988) (lf 8255283307) (lf 8255283307))) (node (node (lf 1243039678052057092) (lf 3506491) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 66524816023577) (lf 864774701003046936) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728707) (lf 927833887449923624) (lf 1728707) (lf 1728707)) (node (lf 140203907735759) (lf 1044951125180874820) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1368227) (lf 3342701) (lf 1368227) (lf 1368227)) (node (lf 140200686117047) (lf 12214992950) (lf 140200686117047) (lf 140200686117047)) (node (lf 1007643) (lf 1008906378532012078) (lf 1007643) (lf 1007643)) (node (lf 13724936101522781798484) (lf 8560081973902582349860) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 2483200005) (lf 139105067245805) (lf 2483200005) (lf 2483200005)) (node (lf 837764100167843978) (lf 13087522846) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128107132035271) (lf 9297915701458217795608) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798631) (lf 7527136373262611120182) (lf 7986798631) (lf 7986798631))) (node (node (lf 11611021445) (lf 3178773) (lf 11611021445) (lf 11611021445)) (node (lf 102816619585683) (lf 954870335600754742) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092566125297806) (lf 1116979577059917854) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9224444023324234301610) (lf 116010288283668) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12282159239) (lf 3293509) (lf 12282159239) (lf 12282159239)) (node (lf 1116998273120780456) (lf 864777999537930270) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 974919) (lf 9371783751342576058408) (lf 974919) (lf 974919)) (node (lf 62129722695761) (lf 6493992579054663139336) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88858040197222780681601030) (lf 3408249) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11806208975238779568176) (lf 954863186225037366) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1040479) (lf 1008918473160097838) (lf 1040479) (lf 1040479)) (node (lf 8523817079) (lf 936839987327369254) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 4765048839) (lf 141304358887615) (lf 4765048839) (lf 4765048839)) (node (lf 34637904994347) (lf 11275624488) (lf 34637904994347) (lf 34637904994347)) (node (lf 8560262142083443753096) (lf 105563317338136) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642313) (lf 9371864826031473524794) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 711647915559436422) (lf 3195173) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93694038668630720082395158) (lf 1080973874818842696) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12396716473473078771784) (lf 8264961087021922041886) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 139104396091621) (lf 950360687853895722) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2080595987) (lf 3375445) (lf 2080595987) (lf 2080595987)) (node (lf 138001528610987) (lf 927833891879370792) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023575) (lf 13423181896) (lf 2023575) (lf 2023575)) (node (lf 141303419363537) (lf 7674728314962298044424) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 31339370061863) (lf 3473791) (lf 31339370061863) (lf 31339370061863)) (node (lf 565315) (lf 927847086018904128) (lf 565315) (lf 565315)) (node (lf 843877) (lf 139650191573046) (lf 843877) (lf 843877)) (node (lf 16577781943) (lf 8781587021274110623786) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9740205152082650513412) (lf 141304358904033) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61026049777679) (lf 112163272884270) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249052440094493458500) (lf 8265006119719660945432) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 132506789388457) (lf 8855446067257749012544) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11879456905) (lf 3211569) (lf 11879456905) (lf 11879456905)) (node (lf 105015642742935) (lf 1144030866671910996) (lf 105015642742935) (lf 105015642742935)) (node (lf 132505178579089) (lf 9298077834343338311710) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856929839) (lf 1098994319367241776) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1843359) (lf 3539297) (lf 1843359) (lf 1843359)) (node (lf 69823350956087) (lf 136350985748600) (lf 69823350956087) (lf 69823350956087)) (node (lf 14564368537) (lf 1080987067414872160) (lf 14564368537) (lf 14564368537)) (node (lf 9445818463007429755056) (lf 140747018305550) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 101716168335525) (lf 107214598701110) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670172896167502018) (lf 1008918476381487180) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 131954281152576) (lf 1925283) (lf 1925283)) (node (lf 141303956185305) (lf 8781505964177399201848) (lf 141303956185305) (lf 141303956185305))))) (node (node (node (node (lf 1138823) (lf 17114816755) (lf 1153049060707205182) (lf 1138823)) (node (lf 8560118009301034123428) (lf 918841536568459288) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729796874309) (lf 711652307095502872) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 136353669906516) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033517067) (lf 3293443) (lf 5033517067) (lf 5033517067)) (node (lf 864788446778294416) (lf 14228676692) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 100949364644899552838074382) (lf 8855193846986918133790) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449960491) (lf 9298276029010826690656) (lf 7449960491) (lf 7449960491))) (node (node (lf 1677910023) (lf 3277117) (lf 1677910023) (lf 1677910023)) (node (lf 11511308765289750265880) (lf 954846693550620696) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 64327135043605) (lf 100066832859176) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144046262788374758) (lf 1062965524495695952) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1315073083908046852) (lf 3342703) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 140200551833759) (lf 13691387980) (lf 140200551833759) (lf 140200551833759)) (node (lf 1728715) (lf 1008908577555300398) (lf 1728715) (lf 1728715)) (node (lf 139104933028069) (lf 936838887815741476) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 11074084997) (lf 140754468946156) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 878307491057238046) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455598217) (lf 1008900884732313624) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 8265060179407863906358) (lf 15638257863) (lf 15638257863))) (node (node (lf 1417349) (lf 3375385) (lf 1417349) (lf 1417349)) (node (lf 1089973376620322978) (lf 900827140340645946) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 44535523156041) (lf 105563719991326) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727060930637) (lf 129756532932628) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 31337759285257) (lf 3375433) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 1008893187614048286) (lf 1531963) (lf 1531963)) (node (lf 1777875) (lf 8855364989270316662824) (lf 1777875) (lf 1777875)) (node (lf 13577312605488510992464) (lf 747672308961034248) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 100616656707719) (lf 3539321) (lf 100616656707719) (lf 100616656707719)) (node (lf 1441187618913452080) (lf 1144014370574942262) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 2089183) (lf 1117015860944044078) (lf 2089183) (lf 2089183)) (node (lf 7986896951) (lf 8560145025396877279270) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 13355786375) (lf 9445881521099734106334) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060967) (lf 1409059) (lf 61026184060967) (lf 61026184060967)) (node (lf 7181295691) (lf 116558433779736) (lf 7181295691) (lf 7181295691)) (node (lf 108807456308923179341512744) (lf 8855446063959214129210) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 927828394254614662) (lf 3326245) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 93696104730989123407757334) (lf 927853686511222860) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178595533) (lf 9150422816960100646942) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104396091565) (lf 936842186552115242) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 34636696870927) (lf 3424599) (lf 34636696870927) (lf 34636696870927)) (node (lf 137451504287914) (lf 1116985076229275688) (lf 137451504287914) (lf 137451504287914)) (node (lf 5973385289) (lf 15033794656) (lf 5973385289) (lf 5973385289)) (node (lf 132507057856689) (lf 747675607495917582) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 57727112241161) (lf 89620399390744) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663171) (lf 1135012668878323776) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 113262180548666) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 13872496543863466164312) (lf 9002839867066505691184) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 92918464454791) (lf 141304224751809) (lf 92918464454791) (lf 92918464454791)) (node (lf 1450033) (lf 136352529055790) (lf 1450033) (lf 1450033)) (node (lf 12249124504285802504260) (lf 8265042148516679974936) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 136905372803273) (lf 8855355999663247949896) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14027202705) (lf 3195187) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925142) (lf 1144037463741677664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132506252353681) (lf 8855446048566051340318) (lf 132506252353681) (lf 132506252353681)) (node (lf 69826438324303) (lf 950367285863284792) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1581209) (lf 3309923) (lf 1581209) (lf 1581209)) (node (lf 34638576148527) (lf 100065222246446) (lf 34638576148527) (lf 34638576148527)) (node (lf 16711885001) (lf 12214255662) (lf 16711885001) (lf 16711885001)) (node (lf 16443662515) (lf 1153055654555844622) (lf 16443662515) (lf 16443662515))) (node (node (lf 97318121824393) (lf 109964250185800) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670172895966150788) (lf 1144026465202847820) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 123158724870216) (lf 1876069) (lf 1876069)) (node (lf 9445854497302812360888) (lf 9003056044246666379320) (lf 9445854497302812360888) (lf 9445854497302812360888)))))) (node (node (node (node (node (lf 90117) (lf 2056315) (lf 1044949469739221052) (lf 90117)) (node (lf 101716705222821) (lf 131952335257712) (lf 101716705222821) (lf 101716705222821)) (node (lf 98531217785703672605851654) (lf 1135023663994601556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852630117) (lf 116561923440716) (lf 7852630117) (lf 7852630117))) (node (node (lf 110512261177481) (lf 9482770506747171700928) (lf 110512261177481) (lf 110512261177481)) (node (lf 1369129474381430824) (lf 12215148598) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 130306155323589) (lf 8855446045267516456984) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579048063144) (lf 8855446073854818779212) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1543675923) (lf 3424567) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558569) (lf 1144050657881211000) (lf 35737953558569) (lf 35737953558569)) (node (lf 8855446076609906933904) (lf 9372062969021915398174) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 110621361578709332567834702) (lf 129756532932668) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 15100747921) (lf 3309929) (lf 15100747921) (lf 15100747921)) (node (lf 69823216705567) (lf 113259361976366) (lf 69823216705567) (lf 69823216705567)) (node (lf 1007709) (lf 13825065006) (lf 1007709) (lf 1007709)) (node (lf 66528306159701) (lf 107756703416340) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 1335435) (lf 9372081034555501134010) (lf 8781695128555888640080) (lf 1335435)) (node (lf 1400875) (lf 1116999920173121560) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 9297870665461944008728) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074085041038983332) (lf 138553498501216) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624270987) (lf 3178761) (lf 13624270987) (lf 13624270987)) (node (lf 8855301943827363070096) (lf 16644595832) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 114912858267791) (lf 1144008873956327454) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906726091) (lf 950367282642059272) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671562903) (lf 3473729) (lf 10671562903) (lf 10671562903)) (node (lf 136901614297257) (lf 1143997877900525592) (lf 136901614297257) (lf 136901614297257)) (node (lf 134154915848402) (lf 123156577386536) (lf 134154915848402) (lf 134154915848402)) (node (lf 1974385) (lf 1062977070374420584) (lf 1974385) (lf 1974385))) (node (node (lf 774711505958748292) (lf 3178869) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1144019321196298398) (lf 16644178040) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 6510321741) (lf 927847081589604398) (lf 6510321741) (lf 6510321741)) (node (lf 1135043461982863588) (lf 765703200144965670) (lf 1135043461982863588) (lf 1135043461982863588)))) (node (node (node (lf 1105927) (lf 14093884496544902398014) (lf 1105927) (lf 1105927)) (node (lf 15906218155) (lf 1008913529518686238) (lf 15906218155) (lf 15906218155)) (node (lf 128107132035209) (lf 1008889885857529880) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 7527136375461634375738) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603750407) (lf 3359007) (lf 25840603750407) (lf 25840603750407)) (node (lf 34638441930803) (lf 1008913531800387648) (lf 34638441930803) (lf 34638441930803)) (node (lf 62128917192783) (lf 123155906297886) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429788193594314358860) (lf 950352991003951142) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 12416393367) (lf 3359055) (lf 12416393367) (lf 12416393367)) (node (lf 33539064487979) (lf 92368640786472) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728711) (lf 109962706092078) (lf 1728711) (lf 1728711)) (node (lf 132507192107241) (lf 9002839845076273135624) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8486322021408760414342) (lf 3416479) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17248559295) (lf 1008908580776837178) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401457348696) (lf 105565330604086) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17114800375) (lf 828755793951522858) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 13356032135) (lf 141304359002361) (lf 13356032135) (lf 13356032135)) (node (lf 25841409253391) (lf 136352529481848) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893197963) (lf 139648178307096) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404873) (lf 8265042170506912530496) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731956873) (lf 3326247) (lf 9731956873) (lf 9731956873)) (node (lf 105015777091735) (lf 1117004870861127756) (lf 105015777091735) (lf 105015777091735)) (node (lf 132506252353743) (lf 9150449838557864919070) (lf 132506252353743) (lf 132506252353743)) (node (lf 9298240007368016167116) (lf 1098994318964588586) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 86441664369572064459407374) (lf 3318163) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 100067102031926) (lf 1564735) (lf 1564735)) (node (lf 6510288921) (lf 918844286689706056) (lf 6510288921) (lf 6510288921)) (node (lf 132506789224625) (lf 1153018271159943182) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 57728185999397) (lf 10939924526) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681079912863791333380) (lf 1008916277358231624) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 138550948364346) (lf 1876131) (lf 1876131)) (node (lf 13872496542763149099064) (lf 1153055656837546032) (lf 13872496542763149099064) (lf 13872496542763149099064))))) (node (node (node (node (lf 155659) (lf 8389615675) (lf 140753058463804) (lf 155659)) (node (lf 128105521160357) (lf 139651064135806) (lf 128105521160357) (lf 128105521160357)) (node (lf 15503843527) (lf 1144037460319125600) (lf 15503843527) (lf 15503843527)) (node (lf 7852564517) (lf 138552156323916) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379454313395251101828) (lf 9482761497348356702400) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 106114751766697) (lf 13087752250) (lf 106114751766697) (lf 106114751766697)) (node (lf 1062963875027697860) (lf 756691601904173086) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9150666052578913616040) (lf 9372081009808703979598) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 46730922074131) (lf 3277113) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524279136281) (lf 10201727000) (lf 66524279136281) (lf 66524279136281)) (node (lf 942163) (lf 864783491727212584) (lf 942163) (lf 942163)) (node (lf 132507192090831) (lf 17181696060) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 352291) (lf 3195245) (lf 352291) (lf 352291)) (node (lf 69823216607263) (lf 136349106503726) (lf 69823216607263) (lf 69823216607263)) (node (lf 679963) (lf 16912449582) (lf 679963) (lf 679963)) (node (lf 66528306045013) (lf 747687702123823140) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 1409359877) (lf 14020088513050675347548) (lf 1153052362060709992) (lf 1409359877)) (node (lf 10994736881380117200906) (lf 107213927727134) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912455614661) (lf 7527028270378879615000) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274567) (lf 139654620758136) (lf 7047274567) (lf 7047274567))) (node (node (lf 1417355) (lf 3326217) (lf 1417355) (lf 1417355)) (node (lf 11289920813158002606098) (lf 17046683683) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 131405532684431) (lf 864777994169073694) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943787) (lf 950352989393338382) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282159251) (lf 3178821) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184537) (lf 10604380190) (lf 136902151184537) (lf 136902151184537)) (node (lf 729111) (lf 9371765736944066543656) (lf 729111) (lf 729111)) (node (lf 62129856913489) (lf 140753863868499) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1026915284114751620) (lf 3309941) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356228145) (lf 900819990696493110) (lf 35738356228145) (lf 35738356228145)) (node (lf 8389369933) (lf 1135012667535654958) (lf 8389369933) (lf 8389369933)) (node (lf 1135043461982748884) (lf 828753594928267302) (lf 1135043461982748884) (lf 1135043461982748884)))) (node (node (node (lf 4764803079) (lf 141304358985967) (lf 4764803079) (lf 4764803079)) (node (lf 15906218149) (lf 1135014319085289502) (lf 15906218149) (lf 15906218149)) (node (lf 8560226109437932765320) (lf 1143997876691910680) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642343) (lf 8265042167208377647162) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 113810124972175) (lf 3490079) (lf 113810124972175) (lf 113810124972175)) (node (lf 65424767508519) (lf 927851487487967304) (lf 65424767508519) (lf 65424767508519)) (node (lf 62128917192777) (lf 139648580960286) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127639757) (lf 1098994318696153126) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14564139161) (lf 3539279) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550600218) (lf 864783497096069160) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826967) (lf 12215222326) (lf 1826967) (lf 1826967)) (node (lf 141303419363561) (lf 1071931485487333384) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 31338833174565) (lf 3383707) (lf 31338833174565) (lf 31338833174565)) (node (lf 17248559281) (lf 1144016569598197818) (lf 17248559281) (lf 17248559281)) (node (lf 17248821465) (lf 131953610063926) (lf 17248821465) (lf 17248821465)) (node (lf 16577880247) (lf 1062942977796046890) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 40133852209157) (lf 141304358969585) (lf 40133852209157) (lf 40133852209157)) (node (lf 61026049810447) (lf 105564055535662) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928551710789) (lf 9297996766251510611992) (lf 59928551710789) (lf 59928551710789)) (node (lf 128108608430249) (lf 9298077853035035983936) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14026940559) (lf 3326251) (lf 14026940559) (lf 14026940559)) (node (lf 105015642841255) (lf 1080980471888609364) (lf 105015642841255) (lf 105015642841255)) (node (lf 114912724066449) (lf 9298059819944828796958) (lf 114912724066449) (lf 114912724066449)) (node (lf 9298226494919463764140) (lf 950373882396278832) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1302681) (lf 3473761) (lf 1302681) (lf 1302681)) (node (lf 69823350956091) (lf 113261241565262) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101272277) (lf 1080976072298594380) (lf 15101272277) (lf 15101272277)) (node (lf 8892402629997261095088) (lf 855761998687207438) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 57727649128457) (lf 1179715) (lf 57727649128457) (lf 57727649128457)) (node (lf 125908377215173) (lf 1144024266179592264) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 113262583201856) (lf 1892515) (lf 1892515)) (node (lf 141303956283577) (lf 936849882932019256) (lf 141303956283577) (lf 141303956283577))))) (node (node (node (node (lf 1204357) (lf 16980599027) (lf 140753863868476) (lf 1204357)) (node (lf 128104984289417) (lf 10939990040) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259987013) (lf 1135043455203901560) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 138552290541646) (lf 15638241477) (lf 15638241477))) (node (node (lf 1138699) (lf 3227907) (lf 1138699) (lf 1138699)) (node (lf 132503030833297) (lf 13691543628) (lf 132503030833297) (lf 132503030833297)) (node (lf 100948774286038799349235726) (lf 7379454321087469649950) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315742795) (lf 9150666047623862812768) (lf 7315742795) (lf 7315742795))) (node (node (lf 1243039678253408260) (lf 3178813) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 66524279021593) (lf 900803498022076440) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990867) (lf 1008898681950552104) (lf 1990867) (lf 1990867)) (node (lf 140203773485263) (lf 1062965523690389572) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1400995) (lf 3162479) (lf 1400995) (lf 1400995)) (node (lf 105015911309471) (lf 12483428410) (lf 105015911309471) (lf 105015911309471)) (node (lf 104576584825608356753915930) (lf 1144014369366392878) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104933028083) (lf 828752495416639524) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 4630683653) (lf 141304224719085) (lf 4630683653) (lf 4630683653)) (node (lf 1053936882281627786) (lf 819744752982736926) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912455614601) (lf 94568200912920) (lf 114912455614601) (lf 114912455614601)) (node (lf 6912794663) (lf 8265006136212335362102) (lf 6912794663) (lf 6912794663))) (node (node (lf 1417361) (lf 3227925) (lf 1417361) (lf 1417361)) (node (lf 133603213631667) (lf 1008913531129298998) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092566125265038) (lf 1144001175226794014) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1941613) (lf 14160461844) (lf 1941613) (lf 1941613))) (node (node (lf 6715326495144419672198) (lf 3342661) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1116998273120780440) (lf 900806796556959774) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 581655) (lf 8265006128515753967656) (lf 581655) (lf 581655)) (node (lf 62129722695729) (lf 738665109706276872) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 88859811120685952419553314) (lf 3424633) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1441187619047702584) (lf 1008906381753581622) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778271) (lf 1117004865827602478) (lf 778271) (lf 778271)) (node (lf 8121147495) (lf 1062940778772791334) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 9597689991) (lf 140204578889919) (lf 9597689991) (lf 9597689991)) (node (lf 26941189349391) (lf 878304193193394216) (lf 26941189349391) (lf 26941189349391)) (node (lf 1663051) (lf 109961363914776) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 8265069188806141919290) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 927820697673220230) (lf 3227941) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 93696104730989123407855654) (lf 1117002671837872200) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12396716473473078755400) (lf 9371765731446508404766) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507057823949) (lf 116009885728810) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 2080595979) (lf 3391829) (lf 2080595979) (lf 2080595979)) (node (lf 104466155454634) (lf 954855489643642920) (lf 104466155454634) (lf 104466155454634)) (node (lf 9076798002143725928598) (lf 13691617356) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141303419363505) (lf 1153029265873731592) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 26940786663433) (lf 3506559) (lf 26940786663433) (lf 26940786663433)) (node (lf 581699) (lf 1008911879311720512) (lf 581699) (lf 581699)) (node (lf 876647) (lf 105565599039546) (lf 876647) (lf 876647)) (node (lf 2039929) (lf 1153019372953288752) (lf 2039929) (lf 2039929)))) (node (node (node (lf 79791760605869319544422404) (lf 141304358904001) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61027123585039) (lf 116561319460910) (lf 61027123585039) (lf 61027123585039)) (node (lf 12249124497688531386436) (lf 9150449835259330035736) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 136904835899593) (lf 9150593972437638709312) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14026940553) (lf 3244337) (lf 14026940553) (lf 14026940553)) (node (lf 135802505322663) (lf 1080987068958376032) (lf 135802505322663) (lf 135802505322663)) (node (lf 132506252353737) (lf 8265069173412979130398) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826572574799) (lf 140751649767472) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12953313433) (lf 3162467) (lf 12953313433) (lf 12953313433)) (node (lf 35738356146207) (lf 138550009004156) (lf 35738356146207) (lf 35738356146207)) (node (lf 15101272265) (lf 1117015864433901664) (lf 15101272265) (lf 15101272265)) (node (lf 7852679219) (lf 8781505941087655018510) (lf 7852679219) (lf 7852679219))) (node (node (lf 92919941079177) (lf 107214867136570) (lf 92919941079177) (lf 92919941079177)) (node (lf 7822338331541218279556) (lf 1080976070419546188) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 136352327729216) (lf 1990851) (lf 1990851)) (node (lf 141303956185273) (lf 1153025970560024632) (lf 141303956185273) (lf 141303956185273))))) (node (node (node (node (lf 1204359) (lf 17114816747) (lf 1153051259730493502) (lf 1204359)) (node (lf 8560081976655523119240) (lf 954870333587488792) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535120437257) (lf 86871619387416) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 138552693194836) (lf 15906676901) (lf 15906676901))) (node (node (lf 1171595) (lf 3318163) (lf 1171595) (lf 1171595)) (node (lf 1080969475564863656) (lf 15033983072) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 114912858300615) (lf 9371702681051725103134) (lf 114912858300615) (lf 114912858300615)) (node (lf 7181262891) (lf 9372063005305799114848) (lf 7181262891) (lf 7181262891))) (node (node (lf 3691192343) (lf 3350935) (lf 3691192343) (lf 3691192343)) (node (lf 106115288719529) (lf 1008889889079164952) (lf 106115288719529) (lf 106115288719529)) (node (lf 102762974726248130400632900) (lf 102265856147496) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1080995317913796814) (lf 1098994321514725456) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1315106069458231330) (lf 3375473) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 864796144299327646) (lf 13825605710) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 2056403) (lf 1080966172666970158) (lf 2056403) (lf 2056403)) (node (lf 139104933028053) (lf 1062939679261163556) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 13221568645) (lf 139105000128748) (lf 13221568645) (lf 13221568645)) (node (lf 11879686315) (lf 900827138461597726) (lf 11879686315) (lf 11879686315)) (node (lf 128107668906181) (lf 10200924184) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 8265096208204882935862) (lf 15638257831) (lf 15638257831))) (node (node (lf 1679493) (lf 3424537) (lf 1679493) (lf 1679493)) (node (lf 1089971177395601554) (lf 918841538850160698) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53331750412365) (lf 109961766567966) (lf 53331750412365) (lf 53331750412365)) (node (lf 68726792429645) (lf 950352990869733412) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10330573011789929414664) (lf 3424585) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638710399027) (lf 1080950781652107294) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827033) (lf 9371873823335123632168) (lf 1827033) (lf 1827033)) (node (lf 13577312605488510992432) (lf 8560036922513145774088) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 127005875314855) (lf 3187075) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115691389105) (lf 864793392700719162) (lf 106115691389105) (lf 106115691389105)) (node (lf 1826975) (lf 1135030259721961518) (lf 1826975) (lf 1826975)) (node (lf 8523800679) (lf 1153025969352065062) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 10134610055) (lf 9445881521099733975230) (lf 10134610055) (lf 10134610055)) (node (lf 34637904994319) (lf 1409187) (lf 34637904994319) (lf 34637904994319)) (node (lf 5302214667) (lf 123155503644696) (lf 5302214667) (lf 5302214667)) (node (lf 108807751456828358694338600) (lf 9150593969139103825978) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9731956873) (lf 3162407) (lf 9731956873) (lf 9731956873)) (node (lf 105015777091763) (lf 954875282128011340) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912858316945) (lf 7379562407478526738462) (lf 114912858316945) (lf 114912858316945)) (node (lf 139104127590605) (lf 950373881993625642) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10551960965571011592206) (lf 3490135) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 68723839311931) (lf 1134999474738790440) (lf 68723839311931) (lf 68723839311931)) (node (lf 8120901717) (lf 16107536496) (lf 8120901717) (lf 8120901717)) (node (lf 141303419347153) (lf 7010510423617259749390) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 31339370061861) (lf 107212585435160) (lf 31339370061861) (lf 31339370061861)) (node (lf 1613893) (lf 1144019868133081152) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 116560715481146) (lf 1892581) (lf 1892581)) (node (lf 13872496543863466164280) (lf 1153022671488221232) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 92919001325703) (lf 141304224686305) (lf 92919001325703) (lf 92919001325703)) (node (lf 35737416622121) (lf 138549404860462) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912724082885) (lf 8265060162915189489688) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803241) (lf 8265096218100487585864) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11879456905) (lf 3227955) (lf 11879456905) (lf 11879456905)) (node (lf 9076626847213796245654) (lf 1117024662070427760) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8855446076609906966728) (lf 9150593953745941037086) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 69826438291535) (lf 950373882933149752) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1843353) (lf 3342691) (lf 1843353) (lf 1843353)) (node (lf 34638576148511) (lf 102264245534766) (lf 34638576148511) (lf 34638576148511)) (node (lf 14564270233) (lf 12482723886) (lf 14564270233) (lf 14564270233)) (node (lf 16846315699) (lf 90163980304404) (lf 16846315699) (lf 16846315699))) (node (node (lf 128104984289447) (lf 112161125957708) (lf 128104984289447) (lf 128104984289447)) (node (lf 1630279) (lf 1008919575893114958) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 131954818023496) (lf 7315726437) (lf 7315726437)) (node (lf 9445854497302812229816) (lf 1153055657374416952) (lf 9445854497302812229816) (lf 9445854497302812229816)))))) (node (node (node (node (node (lf 155653) (lf 8523849851) (lf 1071971067906097212) (lf 155653)) (node (lf 97318121808009) (lf 131954482741360) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893181639) (lf 1080987065535823968) (lf 13893181639) (lf 13893181639)) (node (lf 7315693637) (lf 123158993305676) (lf 7315693637) (lf 7315693637))) (node (node (lf 110512261243017) (lf 9482770506747171569856) (lf 110512261243017) (lf 110512261243017)) (node (lf 11216124835161333678120) (lf 12214362166) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14027432133) (lf 9150593950447406153752) (lf 14027432133) (lf 14027432133)) (node (lf 8855486620552901755048) (lf 9298167931624653324364) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3422724115) (lf 3506487) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558553) (lf 711652313672171544) (lf 35737953558553) (lf 35737953558553)) (node (lf 8855446076609772716176) (lf 11544100904) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 110621361578709332567834670) (lf 17180549180) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1008911880251703440) (lf 3342697) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 34638307647519) (lf 116557896908846) (lf 34638307647519) (lf 34638307647519)) (node (lf 761883) (lf 14227767342) (lf 761883) (lf 761883)) (node (lf 68727329415253) (lf 130849266171924) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1597579) (lf 2072701) (lf 1153049061915164752) (lf 1597579)) (node (lf 10994520702000933650442) (lf 1135014318682636312) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 99135754527527676485877828) (lf 9371657641756916432920) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892455) (lf 139653010145376) (lf 1892455) (lf 1892455))) (node (node (lf 13624500363) (lf 3211529) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 16912449571) (lf 1466419) (lf 1466419)) (node (lf 131405666967695) (lf 10603577374) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906726059) (lf 1062965519663857672) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268893319) (lf 3506497) (lf 10268893319) (lf 10268893319)) (node (lf 136901614297241) (lf 756691608480841758) (lf 136901614297241) (lf 136901614297241)) (node (lf 134154714497220) (lf 131952670539816) (lf 134154714497220) (lf 134154714497220)) (node (lf 62129856946281) (lf 1099005866588143720) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1026915284316102818) (lf 3195253) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1581121) (lf 16912613500) (lf 1581121) (lf 1581121)) (node (lf 8389402717) (lf 1008911876090232878) (lf 8389402717) (lf 8389402717)) (node (lf 1135043461982863572) (lf 7010555472807673069606) (lf 1135043461982863572) (lf 1135043461982863572)))) (node (node (node (lf 1006706695) (lf 14093884496544365527102) (lf 1006706695) (lf 1006706695)) (node (lf 11879686309) (lf 1080971123556745246) (lf 11879686309) (lf 11879686309)) (node (lf 128107668906121) (lf 1080947480969199640) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 9150449853951027707962) (lf 15503777959) (lf 15503777959))) (node (node (lf 43433863667727) (lf 3408159) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339772796967) (lf 1080971125838446656) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750395977) (lf 131951999451166) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091627) (lf 950356289538883622) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 101715094462601) (lf 3440975) (lf 101715094462601) (lf 101715094462601)) (node (lf 33539064487963) (lf 11275468840) (lf 33539064487963) (lf 33539064487963)) (node (lf 2023635) (lf 112161729380398) (lf 2023635) (lf 2023635)) (node (lf 141303419363565) (lf 1153022668803866632) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1035927981061849222) (lf 3506557) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953526449) (lf 1080966174814896186) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457348688) (lf 112162400469046) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16712130791) (lf 855777391849996330) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 7305658333200028598407) (lf 141304359002353) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049810471) (lf 1335342) (lf 61026049810471) (lf 61026049810471)) (node (lf 8634004080183119200394) (lf 9297978751853001097240) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789404841) (lf 8855337980866691924032) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 97316511015049) (lf 3162411) (lf 97316511015049) (lf 97316511015049)) (node (lf 135802505339063) (lf 1144026468625399884) (lf 135802505339063) (lf 135802505339063)) (node (lf 132505178595473) (lf 9298023791147809767454) (lf 132505178595473) (lf 132505178595473)) (node (lf 9298240007368016167084) (lf 140751649718314) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12819095703) (lf 3375457) (lf 12819095703) (lf 12819095703)) (node (lf 35738356244535) (lf 102266125287482) (lf 35738356244535) (lf 35738356244535)) (node (lf 8120901705) (lf 1008916279237279816) (lf 8120901705) (lf 8120901705)) (node (lf 141303419117745) (lf 7010564466812788293646) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 57727112224777) (lf 13087408174) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115941660810297348) (lf 1080973871396290632) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 139650460008506) (lf 1925351) (lf 1925351)) (node (lf 136905775554793) (lf 140749434224690) (lf 136905775554793) (lf 136905775554793))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8523833459) (lf 1071986461069115452) (lf 77978150488493595035746308)) (node (lf 128104447385737) (lf 878288798956634136) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893165191) (lf 1117024658647875696) (lf 13893165191) (lf 13893165191)) (node (lf 6778560549) (lf 139651667968076) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454317793297612932) (lf 3162371) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318390276241) (lf 12885426211) (lf 97318390276241) (lf 97318390276241)) (node (lf 1695823) (lf 92369580261406) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 9298167936022699835476) (lf 1925227) (lf 1925227))) (node (node (lf 46730922074117) (lf 3359035) (lf 46730922074117) (lf 46730922074117)) (node (lf 35737953443865) (lf 819738704729260056) (lf 35737953443865) (lf 35737953443865)) (node (lf 679955) (lf 900812289283047464) (lf 679955) (lf 679955)) (node (lf 140203907735783) (lf 950373883335802942) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 417827) (lf 3244397) (lf 417827) (lf 417827)) (node (lf 106115691405495) (lf 138548129792046) (lf 106115691405495) (lf 106115691405495)) (node (lf 1007691) (lf 17046683694) (lf 1007691) (lf 1007691)) (node (lf 13724936103172250681444) (lf 8560036937906308562980) (lf 13724936103172250681444) (lf 13724936103172250681444)))) (node (node (node (lf 2483101701) (lf 14020088513050675216444) (lf 1153055660595642472) (lf 2483101701)) (node (lf 102815948431499) (lf 107212987285534) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595147973) (lf 7822176175558769311768) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 139654889193596) (lf 7047274535) (lf 7047274535))) (node (node (lf 1679499) (lf 3244303) (lf 1679499) (lf 1679499)) (node (lf 11289920815357025861650) (lf 17047249022) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8781650092566125297862) (lf 918821190502826014) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846250155) (lf 140752454795278) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671546503) (lf 3195205) (lf 10671546503) (lf 10671546503)) (node (lf 136901614182553) (lf 819742003264143390) (lf 136901614182553) (lf 136901614182553)) (node (lf 679959) (lf 7379535391378320605224) (lf 679959) (lf 679959)) (node (lf 62129856913457) (lf 140753864646772) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1368103) (lf 3252619) (lf 1368103) (lf 1368103)) (node (lf 35738222010417) (lf 918834389206007862) (lf 35738222010417) (lf 35738222010417)) (node (lf 794719) (lf 1144019866924613678) (lf 794719) (lf 794719)) (node (lf 2023543) (lf 9002839861568947552294) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617368583) (lf 141304358985919) (lf 2617368583) (lf 2617368583)) (node (lf 1062946280693907620) (lf 1144021518340046878) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8560262138234951729288) (lf 100065759117336) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500755017) (lf 9371846811632964010042) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 113810124955787) (lf 3522847) (lf 113810124955787) (lf 113810124955787)) (node (lf 30239992635415) (lf 954873085252239432) (lf 30239992635415) (lf 30239992635415)) (node (lf 12396644407632502292552) (lf 6863008537417445982238) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 139104127639725) (lf 950356289807319082) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 119309428007049) (lf 3244369) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015911276715) (lf 900812294115098664) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023623) (lf 12483657786) (lf 2023623) (lf 2023623)) (node (lf 132507192074449) (lf 140746615652360) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 22542605918217) (lf 3408255) (lf 22542605918217) (lf 22542605918217)) (node (lf 1153027620231119024) (lf 900825488254632000) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 17248821457) (lf 136351656640566) (lf 17248821457) (lf 17248821457)) (node (lf 17114783975) (lf 1071950177185005610) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 40134926082057) (lf 141304358969569) (lf 40134926082057) (lf 40134926082057)) (node (lf 34637770711055) (lf 107215269134382) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928820162629) (lf 9371783742546483036184) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803301) (lf 9371864829330008408128) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 114910844559503) (lf 3359023) (lf 114910844559503) (lf 114910844559503)) (node (lf 105015642841239) (lf 1117009268907638868) (lf 105015642841239) (lf 105015642841239)) (node (lf 132506252353741) (lf 8265060166213724373022) (lf 132506252353741) (lf 132506252353741)) (node (lf 9298240007367613317292) (lf 1044951123838697520) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1302673) (lf 3490145) (lf 1302673) (lf 1302673)) (node (lf 35738356211759) (lf 116559776448596) (lf 35738356211759) (lf 35738356211759)) (node (lf 14564368585) (lf 1117004869317623884) (lf 14564368585) (lf 14564368585)) (node (lf 9445818464107209818288) (lf 936826793187835918) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 57728185999369) (lf 1597584) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111478853765) (lf 927853683088670796) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 116561118134336) (lf 1990891) (lf 1990891)) (node (lf 136905641238713) (lf 1071957873766400056) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 1335429) (lf 16980599019) (lf 8781587032269226901566) (lf 1335429)) (node (lf 128105521160329) (lf 13087473688) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874311) (lf 1144050654458658936) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241445) (lf 139651802185806) (lf 15638241445) (lf 15638241445))) (node (node (lf 2885804043) (lf 3252619) (lf 2885804043) (lf 2885804043)) (node (lf 132504104607913) (lf 13691805772) (lf 132504104607913) (lf 132504104607913)) (node (lf 100949364644900102929465358) (lf 7600815249972386922526) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742763) (lf 9298240000213807661152) (lf 7315742763) (lf 7315742763))) (node (node (lf 1237015) (lf 3195197) (lf 1237015) (lf 1237015)) (node (lf 11511056563710617518104) (lf 918817896531591192) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1728659) (lf 1080956277062221864) (lf 1728659) (lf 1728659)) (node (lf 140203773452495) (lf 1098994320709419076) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1466531) (lf 3244399) (lf 1466531) (lf 1466531)) (node (lf 140200551866551) (lf 12886081600) (lf 140200551866551) (lf 140200551866551)) (node (lf 1827019) (lf 864793387331960878) (lf 1827019) (lf 1827019)) (node (lf 136905641320661) (lf 9002839860469435924516) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 4630814725) (lf 1153060609606975724) (lf 4630814725) (lf 4630814725)) (node (lf 8633913990596238000266) (lf 878301993499017246) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595147913) (lf 11543969816) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 9371810780636921724982) (lf 16040927463) (lf 16040927463))) (node (node (lf 1679505) (lf 3277077) (lf 1679505) (lf 1679505)) (node (lf 133603213598867) (lf 1135014320695902262) (lf 133603213598867) (lf 133603213598867)) (node (lf 8781650092016033906830) (lf 100066161770526) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727060930667) (lf 116011630624788) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1253401) (lf 3162439) (lf 1253401) (lf 1253401)) (node (lf 1116994424628641944) (lf 918821195066474526) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 974871) (lf 7600959370658021179432) (lf 974871) (lf 974871)) (node (lf 62129722499121) (lf 8560027915313891016712) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 88859811084653856798556166) (lf 3449251) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187619047702576) (lf 1080963975791640630) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843423) (lf 1135019264605519918) (lf 1843423) (lf 1843423)) (node (lf 8121147447) (lf 1071947978161750054) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 10134560903) (lf 140204578824383) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060971) (lf 1144021519011135528) (lf 61026184060971) (lf 61026184060971)) (node (lf 5302231115) (lf 112160387203096) (lf 5302231115) (lf 5302231115)) (node (lf 66527500509225) (lf 9371873833230728282170) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 927828394321764490) (lf 3260709) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 93696104730989123407855638) (lf 1135017070347386952) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912858317001) (lf 7084387480700872769566) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057823917) (lf 950363986388828202) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3959676955) (lf 3473749) (lf 3959676955) (lf 3959676955)) (node (lf 137451705688242) (lf 1008898685172187176) (lf 137451705688242) (lf 137451705688242)) (node (lf 1777753) (lf 13825835086) (lf 1777753) (lf 1777753)) (node (lf 132507191877809) (lf 1153035862943596552) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 57727649128487) (lf 3539327) (lf 57727649128487) (lf 57727649128487)) (node (lf 1614019) (lf 1080969473349779520) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 109963645616186) (lf 942183) (lf 942183)) (node (lf 66528440393833) (lf 7010591507102250238000) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 9740205152083657170950) (lf 141304224751857) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 91277957943850287122169894) (lf 123158389325870) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12249124504285802504266) (lf 9371810764144247308312) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 136904835899561) (lf 9298167925027583557696) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1450129) (lf 3326257) (lf 1450129) (lf 1450129)) (node (lf 7010591510958326464662) (lf 1117015865977405536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709085524113) (lf 8265096195010743402526) (lf 123709085524113) (lf 123709085524113)) (node (lf 69826572574767) (lf 950373882530496562) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 15100797073) (lf 3195235) (lf 15100797073) (lf 15100797073)) (node (lf 69823350956079) (lf 139649520631934) (lf 69823350956079) (lf 69823350956079)) (node (lf 16711950553) (lf 1144037462198173792) (lf 16711950553) (lf 16711950553)) (node (lf 16577896691) (lf 1153025967741452302) (lf 16577896691) (lf 16577896691))) (node (node (lf 128104447402149) (lf 105564056191040) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412634141899923931268) (lf 1117004867438575692) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 138551351017536) (lf 1990819) (lf 1990819)) (node (lf 136904835801273) (lf 1153029269094957112) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 1335431) (lf 17114816699) (lf 1153055657777070142) (lf 1335431)) (node (lf 8560118005452542083208) (lf 1008895936929988632) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333745221) (lf 6862900447727854010392) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 139652204838996) (lf 16443547845) (lf 16443547845))) (node (node (lf 1400971) (lf 3350935) (lf 1400971) (lf 1400971)) (node (lf 1080961228892078224) (lf 16107462768) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 131405666967755) (lf 94568603566110) (lf 131405666967755) (lf 131405666967755)) (node (lf 109412288176133265261412394) (lf 116009886015530) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 2080563219) (lf 3375425) (lf 2080563219) (lf 2080563219)) (node (lf 106115288719513) (lf 1080947483117223960) (lf 106115288719513) (lf 106115288719513)) (node (lf 102762974726248130400632852) (lf 105564391079976) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144046262788374734) (lf 140751447679056) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10773348921001831055364) (lf 3457393) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1144019871287689398) (lf 14228258900) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 2056395) (lf 1116994970222805038) (lf 2056395) (lf 2056395)) (node (lf 136905641205973) (lf 1071946878650122276) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 1351813) (lf 140754468897004) (lf 1351813) (lf 1351813)) (node (lf 130304007577771) (lf 918841536971112478) (lf 130304007577771) (lf 130304007577771)) (node (lf 119310502109321) (lf 837753097467314200) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577847527) (lf 9150593966940080570422) (lf 16577847527) (lf 16577847527))) (node (node (lf 1679533) (lf 3473689) (lf 1679533) (lf 1679533)) (node (lf 1089973376418857106) (lf 1080971125435793466) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 62127843434573) (lf 112160789856286) (lf 62127843434573) (lf 62127843434573)) (node (lf 13429788193594314408036) (lf 950356289404665892) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10330573028832560988180) (lf 3457353) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638710399019) (lf 1116979578671136798) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777863) (lf 9371954888128416448552) (lf 1777863) (lf 1777863)) (node (lf 13577312605488510795824) (lf 1153012773199069192) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 819747502366670982) (lf 3219847) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 12953575609) (lf 900822189719748666) (lf 12953575609) (lf 12953575609)) (node (lf 1843297) (lf 1144037459110920238) (lf 1843297) (lf 1843297)) (node (lf 8523800631) (lf 8781587019075087368230) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 11208351879) (lf 9445881521099197104318) (lf 11208351879) (lf 11208351879)) (node (lf 61027123601455) (lf 1409091) (lf 61027123601455) (lf 61027123601455)) (node (lf 7181262859) (lf 131951596797976) (lf 7181262859) (lf 7181262859)) (node (lf 108807751488355205487591464) (lf 9298167921729048674362) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1187983) (lf 3211559) (lf 1187983) (lf 1187983)) (node (lf 101717107957927) (lf 954875284275494988) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085573321) (lf 7527136360068471586846) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104127590573) (lf 1044951123436044330) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10551960982613777399830) (lf 3359067) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 173727132655674) (lf 1144006673993547816) (lf 173727132655674) (lf 173727132655674)) (node (lf 5973385241) (lf 16644407416) (lf 5973385241) (lf 5973385241)) (node (lf 141303419347121) (lf 765690006005432334) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 26940786647049) (lf 89620802043934) (lf 26940786647049) (lf 26940786647049)) (node (lf 46734412161093) (lf 918844284810657864) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 123157785346106) (lf 1925349) (lf 1925349)) (node (lf 13872496543863466033208) (lf 855780690384879664) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 110512261111943) (lf 141304224686273) (lf 110512261111943) (lf 110512261111943)) (node (lf 62125695688745) (lf 138551552344110) (lf 62125695688745) (lf 62125695688745)) (node (lf 14027432139) (lf 9298077831044803428376) (lf 14027432139) (lf 14027432139)) (node (lf 132506789159081) (lf 9298167929425630068808) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14026940553) (lf 3277107) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651826838) (lf 1135039060579942512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8265082710607389065360) (lf 9298167906335885885470) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 69826438291503) (lf 1062965522885083192) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1581201) (lf 3178857) (lf 1581201) (lf 1581201)) (node (lf 69823216705591) (lf 105562780467246) (lf 69823216705591) (lf 69823216705591)) (node (lf 16711884953) (lf 12885426222) (lf 16711884953) (lf 16711884953)) (node (lf 9224480056519836713138) (lf 91263491948564) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101716168335497) (lf 112163273441356) (lf 101716168335497) (lf 101716168335497)) (node (lf 5302198343) (lf 1080977169931173966) (lf 5302198343) (lf 5302198343)) (node (lf 7852597349) (lf 136352864600136) (lf 7852597349) (lf 7852597349)) (node (lf 9187586568371679461560) (lf 140750239547452) (lf 9187586568371679461560) (lf 9187586568371679461560)))))) (node (node (node (node (node (lf 90119) (lf 8389615731) (lf 140751447654460) (lf 90119)) (node (lf 128104984289445) (lf 136352529252472) (lf 128104984289445) (lf 128104984289445)) (node (lf 15503794375) (lf 1117015862554853472) (lf 15503794375) (lf 15503794375)) (node (lf 7315693605) (lf 131955086458956) (lf 7315693605) (lf 7315693605))) (node (node (lf 6198790635083801870468) (lf 9482770506746634698944) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1369155862660497448) (lf 13087719478) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 15906513101) (lf 9298167903037351002136) (lf 15906513101) (lf 15906513101)) (node (lf 9150634525732254580904) (lf 9371954907919625748556) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12013723795) (lf 3522871) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023607) (lf 756688309945958424) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728595) (lf 11274666024) (lf 1728595) (lf 1728595)) (node (lf 110620845065368920025317422) (lf 17181597756) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 303139) (lf 3359083) (lf 303139) (lf 303139)) (node (lf 69823216672815) (lf 123154966773806) (lf 69823216672815) (lf 69823216672815)) (node (lf 680011) (lf 15033172014) (lf 680011) (lf 680011)) (node (lf 68727597867109) (lf 17180360724) (lf 68727597867109) (lf 68727597867109)))) (node (node (node (lf 1597587) (lf 68727732084845) (lf 1153052360450097232) (lf 1597587)) (node (lf 10994736881380318601250) (lf 1144021517937393688) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 99135164195684672269221896) (lf 92369177608216) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 138554572243056) (lf 7449944167) (lf 7449944167))) (node (node (lf 1187979) (lf 3227913) (lf 1187979) (lf 1187979)) (node (lf 11289668611578869858322) (lf 16912449603) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 113813078204559) (lf 819741997224280094) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846282987) (lf 140751649439752) (lf 16846282987) (lf 16846282987))) (node (node (lf 12282175639) (lf 3522881) (lf 12282175639) (lf 12282175639)) (node (lf 106115288604825) (lf 94568604368926) (lf 106115288604825) (lf 106115288604825)) (node (lf 729159) (lf 136350717116456) (lf 729159) (lf 729159)) (node (lf 62129856946257) (lf 1099008065611399276) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 8412490009117514285188) (lf 3228021) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356260921) (lf 17046831230) (lf 35738356260921) (lf 35738356260921)) (node (lf 6241820749) (lf 1080969471201902638) (lf 6241820749) (lf 6241820749)) (node (lf 1117027414004498644) (lf 8560081975002093977638) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 1543577607) (lf 14093884494345342271550) (lf 1543577607) (lf 1543577607)) (node (lf 130304007577765) (lf 1116999920575774750) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443769540) (lf 1116976278525034520) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266164902) (lf 9298023806540972556346) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961448981879698046982) (lf 3440927) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 34638441930791) (lf 1135014321366990912) (lf 34638441930791) (lf 34638441930791)) (node (lf 62127843418185) (lf 136350046027806) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873101) (lf 116009617293350) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12416393353) (lf 3457359) (lf 12416393353) (lf 12416393353)) (node (lf 67624059232307) (lf 819747500822282280) (lf 67624059232307) (lf 67624059232307)) (node (lf 1728663) (lf 116559775957038) (lf 1728663) (lf 1728663)) (node (lf 132507192107217) (lf 936823494652952584) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1384489) (lf 3539325) (lf 1384489) (lf 1384489)) (node (lf 141300197695665) (lf 1116994971833925690) (lf 141300197695665) (lf 141300197695665)) (node (lf 1585320401457315920) (lf 116560447045686) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 16712130743) (lf 936842186350624810) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1122313) (lf 141304359002337) (lf 1122313) (lf 1122313)) (node (lf 34637770743823) (lf 1597486) (lf 34637770743823) (lf 34637770743823)) (node (lf 1679437) (lf 7084387477402337886232) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 9150485886046581620800) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 114908697059465) (lf 3195179) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107859607) (lf 1008919579315667022) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085556937) (lf 9371810767442782191646) (lf 123709085556937) (lf 123709085556937)) (node (lf 8855504637150434525356) (lf 950363986791481392) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12819095695) (lf 3408225) (lf 12819095695) (lf 12819095695)) (node (lf 35738356244527) (lf 109962706681928) (lf 35738356244527) (lf 35738356244527)) (node (lf 5973286937) (lf 1080973873275338824) (lf 5973286937) (lf 5973286937)) (node (lf 9445818464107210014928) (lf 7010591488410552565774) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 31339370061833) (lf 1179683) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681115943859833552900) (lf 1117002668415320136) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 109964048269376) (lf 1990887) (lf 1990887)) (node (lf 136905775456441) (lf 1153025970157371442) (lf 136905775456441) (lf 136905775456441))))) (node (node (node (node (lf 1106053) (lf 8523833403) (lf 140753326932028) (lf 1106053)) (node (lf 101716705222793) (lf 107213927677976) (lf 101716705222793) (lf 101716705222793)) (node (lf 8486430125394151096454) (lf 1135039057157390448) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906709733) (lf 123159127523406) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379454317793767399558) (lf 3187075) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 132503030833321) (lf 13087801408) (lf 132503030833321) (lf 132503030833321)) (node (lf 61028331806735) (lf 6715371534432717832222) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449976939) (lf 9371954912317672259668) (lf 7449976939) (lf 7449976939))) (node (node (lf 1243006692703223812) (lf 3391803) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 66524816023593) (lf 837753103238774808) (lf 66524816023593) (lf 66524816023593)) (node (lf 1745107) (lf 918826688060964904) (lf 1745107) (lf 1745107)) (node (lf 132507192058063) (lf 950373883738456132) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1351843) (lf 3309933) (lf 1351843) (lf 1351843)) (node (lf 140200686117051) (lf 139647641436206) (lf 140200686117051) (lf 140200686117051)) (node (lf 614427) (lf 864791188308672558) (lf 614427) (lf 614427)) (node (lf 13724918087124272316500) (lf 765702100633337892) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 4630585349) (lf 14020088513050138345532) (lf 1153055660998295662) (lf 4630585349)) (node (lf 129205167038635) (lf 10940039198) (lf 129205167038635) (lf 129205167038635)) (node (lf 110514274869385) (lf 8264898033328603856920) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 7084387493895012302902) (lf 7449927719) (lf 7449927719))) (node (node (lf 1187973) (lf 3293455) (lf 1187973) (lf 1187973)) (node (lf 92487031319406406267060242) (lf 918841538581725238) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8191291231262545068174) (lf 1008893184392413214) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15772246187) (lf 116009885581332) (lf 15772246187) (lf 15772246187))) (node (node (lf 12282224791) (lf 3227973) (lf 12282224791) (lf 12282224791)) (node (lf 864792845495894168) (lf 837756401773658142) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 778263) (lf 8264979106917989695528) (lf 778263) (lf 778263)) (node (lf 62129856716849) (lf 6125057697579801018376) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 30239724216359) (lf 3375481) (lf 30239724216359) (lf 30239724216359)) (node (lf 11806208975238779568176) (lf 927841588460765238) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 778319) (lf 918844280247222318) (lf 778319) (lf 778319)) (node (lf 8121147507) (lf 855775192826740774) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 2617434119) (lf 141304358953151) (lf 2617434119) (lf 2617434119)) (node (lf 26941189349415) (lf 107213658374184) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262142083443769480) (lf 102264782405656) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642341) (lf 8265060181606887161914) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 113810124955783) (lf 3178789) (lf 113810124955783) (lf 113810124955783)) (node (lf 34638307581975) (lf 1008916280780783688) (lf 34638307581975) (lf 34638307581975)) (node (lf 12396716465226540220488) (lf 7084369466302363254814) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 130307900154029) (lf 950357389318963242) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 972878684850667656) (lf 3293521) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 138001528610995) (lf 918826692624613416) (lf 138001528610995) (lf 138001528610995)) (node (lf 1630359) (lf 12886310976) (lf 1630359) (lf 1630359)) (node (lf 132507192074417) (lf 1153025967338799112) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 57727112241189) (lf 3441023) (lf 57727112241189) (lf 57727112241189)) (node (lf 1597507) (lf 918839886764146752) (lf 1597507) (lf 1597507)) (node (lf 1153045214564909264) (lf 138550679928886) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 17114783927) (lf 140748897353770) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 9740061028098481635332) (lf 141304358969537) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61027123585063) (lf 109964249595950) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344827939109294114947140) (lf 7527136356769936703512) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789388489) (lf 8265069192104676802624) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1187977) (lf 3178801) (lf 1187977) (lf 1187977)) (node (lf 135802505322675) (lf 1135023667417153620) (lf 135802505322675) (lf 135802505322675)) (node (lf 123709085556881) (lf 9150503881753393463326) (lf 123709085556881) (lf 123709085556881)) (node (lf 1957999) (lf 1044957720908464176) (lf 1957999) (lf 1957999))) (node (node (lf 1581215) (lf 3514795) (lf 1581215) (lf 1581215)) (node (lf 35738356211743) (lf 131952939237488) (lf 35738356211743) (lf 35738356211743)) (node (lf 16711885013) (lf 1080977171810222158) (lf 16711885013) (lf 16711885013)) (node (lf 9445818464106941382832) (lf 1044913185855340558) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 97318121824421) (lf 100066498052150) (lf 97318121824421) (lf 97318121824421)) (node (lf 125908377247941) (lf 954875280852942924) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 123158187999296) (lf 1925315) (lf 1925315)) (node (lf 136905641107641) (lf 140749836877880) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 1597573) (lf 16980598971) (lf 1153035866567475262) (lf 1597573)) (node (lf 6789194545579406164104) (lf 900827138058944536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729259986953) (lf 1144052853481914492) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 123159530176596) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885902347) (lf 3285391) (lf 2885902347) (lf 2885902347)) (node (lf 132503030800529) (lf 13826023502) (lf 132503030800529) (lf 132503030800529)) (node (lf 100949364644900102929432590) (lf 8264898036627138740254) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255299691) (lf 9372026976508780085344) (lf 8255299691) (lf 8255299691))) (node (node (lf 2080579607) (lf 3244349) (lf 2080579607) (lf 2080579607)) (node (lf 11511308769138242404392) (lf 927825095786348568) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1744981) (lf 1144006672784932904) (lf 1744981) (lf 1744981)) (node (lf 9372026984762366017742) (lf 140751649931332) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1351717) (lf 3285391) (lf 1351717) (lf 1351717)) (node (lf 140200551866527) (lf 13422952520) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056415) (lf 918836583665713198) (lf 2056415) (lf 2056415)) (node (lf 139104664576213) (lf 882795691481989156) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1122437) (lf 140754468946164) (lf 1122437) (lf 1122437)) (node (lf 1053944578863022218) (lf 878304192522305566) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128107132035269) (lf 927836091439497240) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 8265042165009354391606) (lf 16577798375) (lf 16577798375))) (node (node (lf 13758734481) (lf 3293461) (lf 13758734481) (lf 13758734481)) (node (lf 837769598262853778) (lf 1144021519950659638) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1712209) (lf 102265185058846) (lf 1712209) (lf 1712209)) (node (lf 68726792478797) (lf 127557509644308) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 31337759301653) (lf 3293511) (lf 31337759301653) (lf 31337759301653)) (node (lf 1116998273120665752) (lf 927828394321231902) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 103367511432038938879508502) (lf 8855355982071061905448) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 62129454063665) (lf 6494001586253917896712) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88859811120682653817520134) (lf 3506553) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187619047669808) (lf 1135007171320184886) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1827023) (lf 954876376337989678) (lf 1827023) (lf 1827023)) (node (lf 8523800691) (lf 140748628918310) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 11208302727) (lf 140204310388927) (lf 11208302727) (lf 11208302727)) (node (lf 26941189316623) (lf 11543273518) (lf 26941189316623) (lf 26941189316623)) (node (lf 5167996939) (lf 113259898847256) (lf 5167996939) (lf 5167996939)) (node (lf 108807751488355205487820840) (lf 8265096210403906191418) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 927828394321764486) (lf 3309861) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 93696104703966975552176150) (lf 1144024269602144328) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709085573325) (lf 8264979101420431556638) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104396091597) (lf 950367284923760682) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1302559) (lf 3359063) (lf 1302559) (lf 1302559)) (node (lf 137451705688234) (lf 1080956279210246184) (lf 137451705688234) (lf 137451705688234)) (node (lf 6510288981) (lf 14228488276) (lf 6510288981) (lf 6510288981)) (node (lf 132507057856721) (lf 738668408241160206) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 31338833174537) (lf 13086605347) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630403) (lf 1116998270368809024) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 112162668904506) (lf 942187) (lf 942187)) (node (lf 66528306077753) (lf 8707691961886615994416) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 9740205152083657170948) (lf 141304224751841) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 91277957943850287122169870) (lf 131954482479150) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124504285601153092) (lf 7822320290746845429784) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 128108474212521) (lf 9371954901322555981888) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1712273) (lf 3162419) (lf 1712273) (lf 1712273)) (node (lf 9076653869361651925158) (lf 1135030264486920288) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132505178546321) (lf 9298113863140357341214) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856700463) (lf 116010825252920) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1253521) (lf 3260771) (lf 1253521) (lf 1253521)) (node (lf 69823350956063) (lf 1179694) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272217) (lf 1117024660526923888) (lf 15101272217) (lf 15101272217)) (node (lf 16846332147) (lf 1153035863346249742) (lf 16846332147) (lf 16846332147))) (node (node (lf 101716705222823) (lf 107215269789760) (lf 101716705222823) (lf 101716705222823)) (node (lf 8412670170696942895236) (lf 1135019265948090444) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 139650862661696) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445854497302812360920) (lf 9002947957855609290808) (lf 9445854497302812360920) (lf 9445854497302812360920))))) (node (node (node (node (lf 1597575) (lf 16846315707) (lf 8560226106682844512324) (lf 1597575)) (node (lf 8560118009301034123400) (lf 1008913529116033048) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259970569) (lf 7084261376612771282968) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 131956428636256) (lf 16443547813) (lf 16443547813))) (node (node (lf 1663115) (lf 3514795) (lf 1663115) (lf 1663115)) (node (lf 1080969475564863632) (lf 16107724912) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 114912858300559) (lf 11544018974) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040960235) (lf 950352988990685192) (lf 16040960235) (lf 16040960235))) (node (node (lf 3691241495) (lf 3408193) (lf 3691241495) (lf 3691241495)) (node (lf 136902151184567) (lf 1116976280136253464) (lf 136902151184567) (lf 136902151184567)) (node (lf 1098997070630109380) (lf 109962437656616) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1144046262788341966) (lf 140752455336016) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1315106069256880132) (lf 3482023) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1144019871287689374) (lf 15033565280) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 137453853360330) (lf 1135009369000722478) (lf 137453853360330) (lf 137453853360330)) (node (lf 139104664461525) (lf 140748494700580) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1613957) (lf 2089087) (lf 1613957) (lf 1613957)) (node (lf 11611234469) (lf 954870333990141982) (lf 11611234469) (lf 11611234469)) (node (lf 128106595131529) (lf 864774695634190360) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 9371954895824997842998) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891648376964) (lf 3490073) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 8929061901273685835922) (lf 954870336271843392) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412361) (lf 113260301500446) (lf 53331750412361) (lf 53331750412361)) (node (lf 13429734148749317144652) (lf 116009483075620) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10330573028832560988168) (lf 3375437) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 34638710399003) (lf 1134993977180651550) (lf 34638710399003) (lf 34638710399003)) (node (lf 2023641) (lf 9372026945722454507560) (lf 2023641) (lf 2023641)) (node (lf 13577312605488242360368) (lf 765686707470549000) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1035927981128999074) (lf 3375485) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12953575601) (lf 918836588229263418) (lf 12953575601) (lf 12953575601)) (node (lf 12986944728738600517712) (lf 1144050653250650158) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 7986798647) (lf 7010555475006696325162) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 13355835527) (lf 9445881518900173848766) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060943) (lf 131952938975299) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893214411) (lf 136349643374616) (lf 13893214411) (lf 13893214411)) (node (lf 108807751488355205353373736) (lf 9371954898024021098554) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11879456911) (lf 3227943) (lf 11879456911) (lf 11879456911)) (node (lf 101717107957911) (lf 1008918479804039244) (lf 101717107957911) (lf 101717107957911)) (node (lf 132505178595529) (lf 7822284265248361283614) (lf 132505178595529) (lf 132505178595529)) (node (lf 130307497500845) (lf 1062965521945559082) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10551960982613777399822) (lf 3391835) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1423205656265465914) (lf 11543904302) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 6510288969) (lf 16912842876) (lf 6510288969) (lf 6510288969)) (node (lf 132507057660081) (lf 7010528438015769264142) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 57727649128485) (lf 107212988088350) (lf 57727649128485) (lf 57727649128485)) (node (lf 55531042086981) (lf 927851484065415240) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990885) (lf 131953878499386) (lf 1990885) (lf 1990885)) (node (lf 113643491687329514818043960) (lf 140749300006960) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 92919001325701) (lf 141303956250849) (lf 92919001325701) (lf 92919001325701)) (node (lf 62126769446959) (lf 139651063988270) (lf 62126769446959) (lf 62126769446959)) (node (lf 13758980293) (lf 8265069170114444247064) (lf 13758980293) (lf 13758980293)) (node (lf 136904835670185) (lf 9371954905720602493000) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 114910844559497) (lf 3309875) (lf 114910844559497) (lf 114910844559497)) (node (lf 9076653868811560468630) (lf 1144046259834699888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8855378520966094717072) (lf 9371954882630858309662) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 61029808201775) (lf 116012436029500) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 1843345) (lf 3211625) (lf 1843345) (lf 1843345)) (node (lf 34638576082975) (lf 109960827043886) (lf 34638576082975) (lf 34638576082975)) (node (lf 761939) (lf 13422362670) (lf 761939) (lf 761939)) (node (lf 2007157) (lf 93462515236884) (lf 2007157) (lf 2007157))) (node (node (lf 128105521160359) (lf 123156242235488) (lf 128105521160359) (lf 128105521160359)) (node (lf 6912860231) (lf 1117005966950203470) (lf 6912860231) (lf 6912860231)) (node (lf 7047258181) (lf 138551887888456) (lf 7047258181) (lf 7047258181)) (node (lf 9445854497302006923448) (lf 1062957271447273532) (lf 9445854497302006923448) (lf 9445854497302006923448)))))))
set_option maxRecDepth 524288 in
private def p32583 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x463648e8925139625bc461896d02ba16142e1514b86e2452c8aa5127a24e27228b2c5ad02aa17044b289cb022e0dfc8b25167a2ce230a8c5c81b103217da8c4c51310321df2465c8cb22be0ed28c3c50f0a4546161f4851ea307047c8a051818b4a16b448e8965137e0ed42e28735105d45fe287851ea2fb25bc4b6517ba0b204f28bcc117228102462048552811f023c0078090a26b19b489a5177860a0eda472c6350c1e23928bac52b0b8545ce13f8fdea2e309fc1db516d90d61f0c2dc87930f3220448b6516f90160d6c416516d90b245ae384870d0bed45a637a8844a27b16c489e5167939625928b2c8c302b944f62e189651396230c4e4913c938316c44e049079252241a8b1d039076645864b6915f92de24928aec5790cf21ffa8adc96522b3272c4e451578dae20e28aac5b10f7a0dc4421515392ca40e28a8c5b10f7a0e24421514f8ac6170a8a6c843229727248a4c9cb123a0eca4e0c5a5224644fc4e085291386259c2e15147880a113a8a2d0711059450e4e189c0a28316cc1b4815502b944fe2d888052246210c4e089c3139944f60ae8535108544ee40e87c30b7221bc1c7885aa27318d442c5137905a170c838d071138144d63e185b90cc217dc40d870910b144ce287879d0d4e17da898c7930f3217da897c96f119544b64b6896f136d44ae1d991299186449e4e5891ca24b049c3e782f8a2472014416419d806a0672890c56d0a41447e1f48520a23b0c442b4813e8c8b027484c46438c8a190c2a9511b8d561c6288cc81d222f1f3c42d488f8322191444745f18be2179402b81c0917f25bc45f511591ee233a889c60f0d05067e30786e6800b061c1538005033d08d6352809d048608d24c8c99111a143f6163862f21f9437631d90dca22315e42a9510f8d3209ac04a8228a21b18ec0fd90bea217028c253910981a2016c2a9493d8a7a14fc49e4919932e2462883c6350e31441604a82630451440e3a983c1054144063e390ff8af219fc3fe50fd830e072c13781b2a1f7028411950f984220a8287bc1950ef20aea87ac1950ef60aea498c963126143ce46d88cea1e3061c0cf50ef88fe167a876c6370bed0eee1dd82a0a1cb1c9487250cf8e4a433a875c409005143a61e8851907c9438e129809521c5439e0c3860b0335439634786bca1c7061c11250e18ada154a858c6110d0923963a18684911f018c0e1480191ca223c85847f98ff214fc40050df91e626064d68980a1bb01740e250db90aa1c6286cc8e9112a425a446c88d0019431e31a874b218d2246448800c916722cc4d68916934f269c86bc9ad131926964d289bd12fd0fe61ea848907f143561e886090a320f9a47bc9bb11ed230609f88a191422302869c851073926ae3c88111113626aa868c8fb135a23a2867c68f0c4e433a0d4c18f0351433e35e85d9131226ec4b941a98c2a06a2861d0c311ed43360c781a8a1970f541fc50c980c6154a863c8510e31431631a86849353265c4d450c39376244a860c991131542fe02e81c0932326f447841a58c3e063c0d2489d913a264246dc9bb11b5237e0c780410c4206a244ac89511bd25ee2ec889d12f542f61eb805f095618fc20750bb8d2a089a85cc6e3216f1a84351859ea16b236c4dd88eea16704c417e50b191de0a1a0d5c18f0c3e1de40d58013057542be46e88e7937a239a852c1ef031e42bc0d385db0bba4292857c00f002207042f2823291fb1a941194897912e23f2856c18f0355242647b89bb121142ae1ea80410c420fd245bc3d5008218841fb489b913622da854c18f0c2a0692853c9bb11c923e646e89bd11f142960e080190465428e2b68522a14326b4497509f8ef20af20d1c18f034542760c780410c42069a84dc98d11a726b446950998d5608ca376c8e513762622374c6e90bba1bb284bc18b009a098c0da50959396230a06bc6191069035606a801901ad424e3bc87a6a123424c84884c709722ff2849d09117ca12f45ef509197da2fcc2608bdca11f012431681b4a11b02942cf508b8ef218443d050898a7614e4051859e89031a7c1ec84810bee1c542325087876e42164d989b5124124f62da85cb0b9221642ce84ac8d17267c49e46898d16176c34450838eca0a8279ac1d503923cd2840c5b509ae117c25750678b6e419a83fc6ab0e351ab63568232a0fb1a9c38b507b86b21146410881f0bed112e228853d089541e60c78621035541de42788888d4f1aa4353859ea0eb11842cf86a7096941ce2bd814e92a7259c32fc9c312a5197632f85d10cb941c64e18966a0df063c0c8821ca0db16e42a9894990a6167a44fc89f129141a62b985b509ba41a442885ce8a5f14d42978842a0d716dc202845f09aa12ba834c5b509ba419e20284b2a0cb207442e50638b6a139c2e75061902e20ea82fc45f0915417640e877b05791c7e35582368e3b1c7c2f2871ca0b716cc2b481170622058409f90599186272c45c50578f9e0e7a82ac5b302aa203c0af905390864146465896f13a5413e2a987d10bed413611986ad0d5e167a825c6950d79412631386990e0d411e0948168a08b184434050438d9a1b742fb504195462a842fb503f8f3e2a1c54185f6a07b15a418587dca0770dbc81a50398b5a155c2d085c2a06f317c6f983051b9940d608f815c8b7f158c2df5033813e167a818c1870339) (ReplayFast.packedGroup 6 0x42ea0afc5b302bd06c60c481b08b8f16b42e342af831a0aba155c18d05550aa60c682a8855b063415642a7831a0a9a0dac189036906ce0c481b28453062c114422583160892115c18b0455089e0c5822687c70f441f143e587a20f921f3c3d107cd066e0c3819a892716bc249451d8a12147228dc5090a3517162d685c4908716c442141638b66058a0adc5b302b505862d98160908b16c442248418b622102424c5b1109112662d78498892f16bc24b44918b5e124224ac5af092906660c38198926b25bc49a400d935a0032453c9ad114d256e4de895a912326f4448492d937a24b248ac9bd122923464de88d092eb26f44c54537936a14da4b9c9b5136524de4e189369283270c4a0469d93961a724acc9cb12b124364e5890c91db272c476491b923626624b1c91b130924ce48d89329127258c449494f92c6253a457c963115d22a64b188a89217265c48548b5932e22d24afc9bb12bd100e4dd8402911b26ec44649619376264a34ec9870d3917664bb85d892bf25cc2ec495d92f217624adc9750bb1164e4b0859292b325742c9493792be164a29bc9590a6d24d64ad8536880724d42014893926e100a006c893001948fe3d891d7901e05548eb523d8c5a06de0c481b6a477047c0aec5b302b948e62b185c18b5a17028c2c56d2309211e2d88846a07b1ed481e503b8b6640ea89cc5b92271482e2be920aa243143c89050d58066435286ec19121b9443e0c5910ea1f7064c87d51018646440285fc191217d19160c98644a13f065484f46ad83261ab2832c5b920c941760ca905c8e3f064c38f43f187aa0fc21fbc3d507ed1df6289877c8213145408441a7831e069a0e1c191038507160c881c48463064c11845cf8b6a173a0e0c191038106fe0c881be837b06440de45258a1e1492290c50f0a4111961ec846487e70f541f943f587aa0fd2257c5b7095d103e1eb840e846f064c11b4233832608ca258c5b7096112b62db84ac896716dc25944b58b6e12d2430c5b910c121662dc885890bb16e442e42bd832a0af215fc195057d0aee0ca82ba856f065415b42b9832a0ae242dc5b910b5217e2dc885ea46f0e4c8ea51e9902247a28e7c391239d46263e49188846b064c11a510d83224432852c2392149418e2b99062a08f16ec82341698b7605a22dfc5630b5a04fc8c985bea46b158c81c88c1918225c2919d1bf0fb948c601b8086a45f03f4047522d82360b6228fc50f0f3e147a89cc7cd227148ae3cf879722d51b1636291bca453029c01452278b6e10142a95225907e2014443882d0cf21dfc3fe5201921e23128a7c4350aa5435e1c9812f05f13bc628c8ef0925f435c49744ed8b6a13b24b6c1af1f6d22ee2d6914f12da25a44b789b5136e22ec2b4831300da195490045c38b5a170a911c9b10fb148862d9811702b9487e25f91fc876342141d8521da24e0eda90dc91d0769486640a88130bed24ee4da893aa42b1b4490a52178ace04fa900d201027d485636285f6a39316c440791c8a4271f844d789c9939616c44e4884291f726b447d5211a25a1f82907c80f0b620df43de8842a27b44f4906c52b0a52414a905c7c7064a1ffa904c5b90e22216442e87cf0735481e2b0880f070644f2902c7b50fc1445e2dd8399222d032e2dd8711019621642a6919aa38f16cc8e352038b32154a900c5350fc147fe34f91bca3fb0ff421448c39186272c4d787e08a4715bc29151fb90c647e63e187faa3c30f7421251198b72218c88c42f786ee1ec418785b3022e15a48f082f6913300344b18898a32b16cc8ca5099832642628fbc117027946de28791b6a06b16cc1c49034a3eb16e488c51f38b660e1481a49439396250a8f8c28116dd47be2d887b123dd23f60c988fca3bf0e1c8ef51ef8dea1cfc4239159133547b6480891c8a47143c29151858a1e461288fc50f223d267e13d8b5e933b267c4ce51eb8f8a19843fb451f87d6147a8f4c5b910c61f0c42d51e784f60dd41db45238f36148a8f2c91d076d478e43a9156a3c3272c48e89af11720edc3f081eb027d477e0d782d8a3bb137c833512b8b6644aa8edc369022e0ecc8949140a3b3450c48f51d78706414e2d89052a29b16c48a651d58b7604bc0b451d388be167a8e8c4530b3d46ae2d685a5100a46aa17bc8c3139205742c8884285eb0bd42a882f6a0a7414c0ae51cf8f9e46be2dc8869235d473628487890a39472e1ad83b2a2330e5488c51c98f620dac8a651c782ba44a41db51c5894a03528e1c65f136144fe3d8913ea26f16b42b085a5226d428e28790a2921f270c48751c18a120f7428d4901939624028dfd159135d255e4e589570a6d46f63e487cd0bed460e41b88390d3e185c373492986de24a48c151bba2c20eda8dcc59122a146de2b88522a36b1dfc3ee51b38b6a13cc2b985cea2931cb43f0492991860d6c8a449279252249a8afc96d06b6457a8d8c9d1128f267c4a351af9022216a8d6c5ad0f6a203c1be91ab9086456c2e151a98aca469e32887e0a2d316c41c59168a34b0f7423751a38a26167a8d0c63b0d09467e8198028a33b204c41b519b89ca12ca8ccc7c70ff5465e402915089db13b42e75175923a24944e5896f118625b48ba815ca32b453c08b897102ba233649488cc920726d4481519392d246464da88baa25744ac0ae515fa2be0eca8c7c817106d)) (q (ReplayFast.packedGroup 6 0x15cc27a844ea7931bbc42c53c78d72202c41753c58bda1b9a9e1c4650b3d4f060628d88a77f206c43053bd8cfa13dc22553bba4be1a042f387a6a773187c856533da68220448d788390eea4cf2712ccc302aa38929dac561276945ee08b917b24414ede2c185c2a76b156c2b48c80886311042188552a76718e431b8552a763187c3d35383928211d292fc611270538966618e251bba38846e48c5b022e1ec492f53af831606729d6c6d70db202fa9c9d3930b814eae30d824b21594ea608d813ca46720149198842a74f1f7489685c0a74b15a44b991910fc214d409e53a386aa1ab41a94225812a094c11248fd848623f29d0c5850b06414a9cfc22f0bed241e48389d4a73b239c478539b86de047c79a83b287db0fb48905399913a1afa9cbc6ef0ed14e5618f87c726d14e4e4e48964a55b115406292aca7231b5c245538f8f121f729c6c5790cf2111a7f9c3091fe541461c586f520a248829a1c811071e4d0c8c7518390220ef48c191af106e20e4365861723794e2e8a188c4a7130acc3d45199863e46629c3c0a100514e161c683cca707183c41e53818ebe173a9bfd18f10720d54849c61721254df604e8232a6f746e44b2537989b212c2918c05724614dde9a08869102220e430b85b9071e41941ab91af0d3e064c2a291bd26eb0f642cf53738cb2260448b537186360a541e6536fa6a6170a9b6d24326d744b481c5369910245729b3c5a10b814d9638884aca6c7459c81c5051a0a2211a8c1c811077a460c42e53618c6a462a9afc55102d14d763ff881b10324d6e31a86110bed4d661c092a6a6af462c42c5355a0724d4e1bd815512ca425491d53518d5e0294119534f920a240c897934d939e40d29a5c1550706203c89e5349807a42b29a3c7b10fb94cae9958d4ea68b19ac33b85f6a68720e430b91af23fe21729a0c869267f204441b533d8c2e1e9a99dc61726731a7c2fb5337903a0d5299ac3130ca61f8a999c67f0ffd4cc69918d4ea65f0e448c5885aa58f05549634b7582fa2dd2996c1a7001e0702995c17d02de2c9a994c6b91aa54c9e878932592662362991c17d16c14c8633d87f8a63f1c5438985f6a63b18641fa494b90b2216c37783631296125a98dc40f0aa54ad608f92b4a6331bdc39e51c38a36470c3ec5317901625624a5c94b119a057a98ac537139d4c4e30890450bce1e8a988c61d07e14c3e43691f8a61b23344dc530ba2fa170a984c7770f454c1e40e8860a60b10142565303a30e14843bf83db23bd4c064b9893b23bd4bfe4e292fda2fa171297dc07b024a4b6297cc71110b11b1636886c4a5ef11544ac52f5807e0fca979c61d07ed4bc61fe9134a5df15f433d832d0ffd4bb602e81c4a0bf136482f52eb872a2182974c86b0f861ffa973d1670b814b96431881125c71f0c42c52e185661df296fc53d0a9e053a96ec7bd24cd4b6e33a85f6a5b315f4196814ea5af188486552d5928e25aa969c4bb22694b461bd815524754b3e2028500a59b1a7c37352cb80ae0862964c6350e354b1e1c19220a58b00fc1fa52c3892246c442052c189be4a2a3e8c12f0f9e0e6417c41bb83761f4432352bf8076022295ec56d0f3a0fac8bf52bb8f9e0e6443052b98cfe19d41fa52b7902e4aa295ac15524bd4ace0298088a5630e5c957c81d10b549be40e926ea55b216c42c83630dde058424a92ab928e2322048c05b01214aa641c88370b3e185c35186e6a54f1bd442252a59286456424892a38b1a2102950c59110854a7e81980bea37342548ac9035a37240d294ec56b0b9d4a6e2fb84610e1612b294cc70b0bed4a5e34785fb0cb21afc4ba897ea4fb028484c5151871249f48a85295806e02fc00c8088a527203c948c7b110854a3e3bf9186a51b1a9c2548464a40b0c2c902528b880a12ba8f5d1eb243220da944c3dd24e54a1e08d830b027d4a163d891aaa5070ff424952818cae256e4ad897ea4ff185c37250558262415293ec9d324f744bc0b052798aea21fc2e752778aea21dc2e75275a12a25942e152738b421e2481c895392a6146a938d15b0b8549069208282a4df216424e859ea4db06b410d489f913e2682935c129005149a63d89267900a210a932c5630b8d498e32487fca4c318741fa47ab88be12b23d2c7ab0bbe1e9292fc80f06f6414a4c8d03113220a2292ec4550925496e3009030a4b316843c485c112a6147292bc129021149561a38958a4a7204442e525191322572912c8672449493e3e7885aa49b219c8fa524b882e255a924c61307e942ce0dc90b2a3bf477c3ec52478efe40f28cdc973233646b41ed877f0a49491644688b0a4871e2481e524192f623d283cc04120f148963e792099022216a903d12d0b8d477e2988424a35b19443f1519b927625cc32884250a621f828c6c71122eb204442c5165a456216289ac455092144ce37a8387108d44164029168a1cb184c1f850bb90d64572448c02b021601c444888a4a11f101422350758076148202cc0590aa541560958028a09b2094912503f8f2a44ca065c0cb24113cd62d6918c939716b48ba4481813e12024e1c797207d26f60c9904c9377055490349b58f7a477a4d9c56322c926b64359134933315848d649978b6e41d24c9c38320a9262e2db919a833b18340ce49878bf643924c2c189220925e60e98f3492ef0764847496f8316) (ReplayFast.packedGroup 6 0x4dbe42e885f0f9a462a066c54f025204b406684aea6ab168c2e053438b4613242e0528f819e0336066802886370c6c0b78e2582fa2caa555c9830cb12a4e27e895b8ee212943b447df92b6196222ec5e90bde1c6a193c1c50f9a1904430431b83024d8c2d684030a2e0c049f4856106361ed408f87df0b4a117419392450b862aac4b28969212a46449f3813f152648aa193c45d03024d8c9f4831b064e13c69228c6288bb117419384f118ba06049b187df0b4a4fa418d87b50ac2100c18085c3234e25944b3896918a642544a089730ada1f743bf918518aa1ae426493550b1e11bc1ed917e89e30f24201851703024d8c2d693e90ac20c6c3da811f06021f7c2d285c312d2464409f8965212a240416b93e724560d8c22e92d1240e14fc2b6885b103a377c8d38dd488bb06049b187df0b4a4fa418d83c90ac2100c28b832706020a5422e84f10b824a3c18093e903024d8c3ef85610636169419384030a2e0f2414a845d09e217044b290951c494cfe38884e50edd389608f92d1189e0e3c40e885d0e2230ec62b8385142703140b044f189e2389462a44f1896e047c3da85610b5a170c4b28969212a24044b9919105ae1f849f3813f0c9248ac3b783850e22360425d8d8288bb1584278845d251e170a22eca13142a117462b84bf18a62c2c1f493bc89e3047c3da85610b5a17044b489730fba1dfc8c2928f14262854629845d18ae0ff429b8f1d09e22c2a947c7b5023e259448082d712d2464484a85610b5a145c90393e7027e4b4429f922b06c60e1442d881d1af5117626c845c8fbf1f7c936c17d17491f7e3ef818126c64fa418d9245248f05f45d35245823e1ed42b083892742460e9bd85c295270e146c647df86360f240c0936327d215843ef85a32306170c5498968a45700ac91081610b16054c0a880450a6e04441e99244a30706049b185a306360f249f48561064e284c50a934326de313a3efc40306360f249f4818126c60c9c18087df1426285462a9343251e313c62e87b50ac24b448d388c718a625cc8da91848fbf0c6c9f487b5079206049b1856108060c043ef91a723062a4c46389690b8616148f98d81223e4ddc6ea5183a5a2231c549c973248e4cfa3efc3c90fbe381c54e8a9f102220e437091828fbf20441e4915707924fc414a818126c6204420193e906361ed42b0830115262a549a18dd706f64b444638973245619243ef877f106d48ae93690ab245614929f8c2951022100c33e93f115262a549f9c8390d8a20da9f8c4e90dae1dc2915c6c524561da2947c81122ad0c6e18d87b2a40f25cc94751a78ac2132c90391a685af06240c682d6a7df267439e5329a652357a9f6d38312cd4fae2d285c0a7d305f41948ba2951306540c9835315114f9e2b4813ca51f4a3c81e53e5a08620e29dac7a30c3a14829d5c4f70cfa113a8dfc7dd237e21029b1c17d173d447e2b6911ea2cb095c16c50358ada113a713c10900512a9e9929030954b00fc29046c590221b148b24a81a37a217a4ccc03d2755100e0c084031c2e0c6c6e483291c422664711816f0f4a0ef41e48cc30f1240741c28d8692bb202c41645bf8136034a201c329080614760be8ba288bb1c4422f876f095a1994338854d26ad100e4ae899906024d8c2df831b1b9e046c3da8aa5154e1684284851d0ac616b40e393e7207248d43c1878b12ca259c4b48957128225cc8c8804b240a469c09e864b021a14645d280711122228c4af840308ba130c05a84711c1525762df936306361e249f387b382fa2e423d7c5630b85147628e85bf82fa2e722c3c4c50b4a158c2d685bf027a00ac20b841f12ae161c286846f0d6e257444d81108a3b4d8c2b1831b0602071c2d0903912ce25a432f914312e6389c3c492430fba146c28e87e315022a1429a87af0f66043481a8419083e16fa81ac5ff0cb225f44bf895f125a20241f186b71055389e81c896912e625948ac90950a124d8c2b185ad13320c6c1808dcf1c4e1ed408d920512ae4f949da853f02de332496890351bc638b49f0c81d071e21cc42d53b587f619242d093b51bfe10549f053e59c4e16849f28dff09ee2e929f2c4b727c3105c2df53b5889e019c91a537f8cb24dae4b188d8a6c70ca44cc8181064e0c6c1808c5f18b631646268c61276a1ed43c4936b0fb94d568f98c3a9c4b12dc25d84c518ae314c388867d0edd266619381810652266418d8c4d18b64dfc627816f18364d5462c499983020ca4193831b13324dfc0b78ddd077a4f84712499986520c6c4cc8dcd1c324dfc0b78de126aa331a91dd36324752666194831b1332371c9f2877f02de330481e89af212a4dfc9688ddaa7cb05bc4cc8cc113320c6c6e3832902364dfc9a08ddb247e38724ccc329063616849f2877f13324dfc0b793411b8232d44dd8dd093334f943bf832926824fa42d089992072259484a9159206a4dfc0b78cb6a7d34dfc0b78de526aa332a9f2d3e527cf4dac81e526d82364644481813f05b2019c93653e58b420ca418d937f02de370465a89bb02aa37449f0836326c648829f1c5ed0f4d4ef604193bca7c321a499e53df8f7a46aa914c0af24514f7699283e2a6ff0ef41e4881726fd4f6e3708838a7b3196403893d79152260a9eac4a50a014f4e25d93d188aa12529e7c6d9107149ae096926aa79b156c2b28c76a797))) (q (q (ReplayFast.packedGroup 6 0x28d401454f786d20dbc5d44a499492292c01453e38bba4f8a961c7b1101e1bcc96154f58f9e1f2415d5459832251629bfc1df26fd50960ea9424a78f16ac9e352898abe4a2299ac5692669454608f9150a35b157c8d6546587165192899c7bd22654e9e0ee942ca50f18049d352738aae49ca902c5692409224e2b4928687a70f4c44954e58b725392a79c80522a948c60fc92309f7318d47dc53f580724fd29e6c569279953c60508230a61f15d4987419d830e0672a77c56b0a41147e2b6851ea293203c1b59290937322e48c888a122b224844dc884722920edaa66c80506ee44f2488c3491222243c89789cd299953b6465815ea9d71f343e4918b22d62172870c50f21c153a625f83fd092114b684a85b3101645040aa852d12b1539e2cf928d81464a32a6ac3d50be61784a6a541b88aa506aa72c51107ae15f43e18552a9c70d6c9e354e18ac6157457454df95321e2455454dd8ade45faa6dc9cd228620aa27ac3d507ae17a42f0857309ea111c22480830d0553663c4902c89d713ac7d354d787aa17cc2f0857129ab1e8c8bf54d39046167aa68c5b7298141062f085f30bde17a482054cf8e3212d2889c205034d3e3637b86f314fd3d062d1911295432a845794f3b8b424e4a797c4f71f4d25e67978f4112f23e340ee8f3aa99b0554a65c3832993210ca63c53502b95316a00824ca98716e428883d729671f3ca5954c187b2144440b859ea72313649c84ad9896e4e349c88acb95b212ec2628aca95b32b6425f8ac8a7230f541ec9390a97f15c429054bd902216e4a5dc3d90a22167a7d3c3d507ae02042bd84489f2313941ec83d726c93d067978f411f2207347d3538d87aa0f5c9c654b9840e42a2a5bc56f0a4152d62be851107ae1f1ca59c1270aa552c609782fca95f048c2a954ad95ca2b5c1ee8af0a9570c449f354a990d64b8aa53d4190dc61a8442c508f89be423aa52c79b231d4b6e33492daa6bb15d443687c3261e217c9ae885aa9472dac0628b5ea4b3158492c54a1a2b6483aa4fc5830b2246521fcc03f0c320fe2a4ec889106d29ee53d8a7d0bed4cb631d81ef0c2a4cb2a4dc8fd06ad52660ca819306b123f604e88fc8efb1df42fb54978d6217daa11c04d284525de0c48976a46303c4918549580ae021aa49c3b7224e211aa48c5a32695294601e8a50a91f51f4818548d81d20352a45c63b037d522631d82e1037d521e0aa9220a90b16e42da88850cf6221aa41c615041a00e40d35471840251c2a40c8d7115201baa3fc07128fb22a446b45e58bca1b9aa3dc75d0535501622a8805280951e6221808aa8ef2d04a3ac369179551ce46790a7221d51c631d8057038551be34a8228a22b0a9c88a90f0a8db1bb4887546b8c8206faa34c05d0379519e34786bea8cb0ddc1c48d8ea8b318eca2c546380ae0702a30c0570379517e02b863b0381344637a86f31a21345668a87011a7134ae02280709937517c64d83851a55517e1c58387191d4ad63de92b4a8bb43cca1f5255868a49523c6c60b0ee61e32a2dc8f7055151660e0801f0bed515e2d0934aa8ab0124a1c545383f2514602b944f8c820702a26c8f1050d512e13380950451512602481b6a88f108c32c54458d3208a29bfc6010e5a189c9bf819aa8871cb4a20c6270cb150fe0268271287150f631781b69a630ddc698543b912a06d2a1cc62f036950de36785f6a86b425c857910ea6cf028438f52e78aae4d9a479c5a325cd229e03888a711e550ce32c943192c6238a9cec09504a64e74141542f8c8242fa169c57d0ffd0b46169853505a150b60169030a857018c02e84aea1f71a9411e90faa85310e485554278d320954143939da73a08a2a12c04d0c5a508e12b8287216a06d2a10c5d10ba61afaa0fc071126622aaa0ec7011089506e1fe84bf09252b6e56e8adb0051506634f86e2a82f15bc3cd917ea82b1c3c20584aca827117c26c86d307de122aa08c43f0c2600ec1fb540f8c1e185c3fb540d8abe12fc2e053eb8abe4faaa05c55f0b8d433e2fd90cea54b157c1fe84bf0e02171c9528964a6b3203c9ac540980ba0c9aa03c5270a6617048b3815ca60315943289300a80b130c3799403108214a429885c125aa1242a01c9d113a6251c8be84910a4e1702a00c09d046d4ffe33a87fca7fb00ec309843f07e94fbe352861b04821b9a8dfc7b1237d3cde2b08f370b8d3e264ce896a9e6f4fbc4b54f318c32187441e4e79883239e2797cf3103be07540f58f2e9e633cc40f281cf1e6d3cc67c48f30a7f71c4427e87708db71b6c41c53a7839e066a9bac261044d4cf606a8064a35f037c07c84aea227158426493a69f731d0c8894ae7902220e2550caf50ca22b3a544c01d003e46f2528c61b034d28be46990f09387270c5178ad109922b22517c4cb098a2b824e1caf3159e130457340d790d2204442e88390d3e20dc8f4933d235e1f342a291cf0b7205bc9ba80d71386296c5448a2f0db20dec52883cd14cb05e49fb4a51953a2a840c8828b14ca444c52881af0ca63ee2908c5a324214fe626b85cea3ff100c19a40d7a35e14fc434881110ba47a499e883901ae47fa9fbc31b0669035e3cf80d722fd3e260ec8f88a423158432992110b854fd610281a2a5db190497653f1963a132458a53e9888e085422453a18ac2170a362c6c510714dee24a85810b81) (ReplayFast.packedGroup 6 0x42ac01d8613044155463a38858aa8f0f740368f528b2714dc2c955419e620fc2a9ac7b1101e0e0c90955338fba26bc84a915925424882a98c4430d11405e04d80d08a4b14948519017258906f60de81bf00c2190aa77c56b230e4984a77549b877a035a9f0c0a5046d4f162ef93c490d30e2c1c48d9088f321a441c447388e6160423c530da07a4c3496853b590d22b9a9b8d3710c32167c41086e2a49310dc9245373903a0d5a9b8c6190d461b8a204c40900fa11329a6c053010d430e2ee85ed0f410bd6861835c82570bd417e812b05794cbe10c953304414be611d8f1ca597187401f90caa48706049b142ef85de0bb42a950ad8f9e217a80ec2490dd1405e30b86190a493f8e2ef85ed0dc528d62d98a349cf7156c2b28e7a9ef3115425d87012806211a7bbc4bb26a93cae30d90ac9e3b027405f4e81a922313a6f2c22d06ad36de91f8dc09b0b187c866450b8a160e0c1c58d988a17142c72f407785aa0b64156863300ed2aae463934c82b305649b149bb8f62475a326c5b7080a43822c3d3b5230d14361bf8ffc8a170dfc6de41599c4a05642ec87b3155605f42b0830b2a4e25a48c891f7112600ac4b9903d0efe48142fe87b5023e259484a85a3230616b42c3864d082e255c284850b0a1a26aa326d2d10c9a3934aa08e808c9b4d045f44587aa4e25a44b9903d240a17f418587b5023e259448082d7212a4b448c889671282168c2b0918324861e044dd92070a7e361432689eb0b0d36166ea93e11c012aaea93896912e640f43bf90a302fa36121e9c3d3155536162b0952712d225cc81e8965212a4b442d1918313761dfc6c28e2d2a8237926c2c77f26822e924ddc97324862e7249bc38f20c9056671281590f6522ee96582208f6705f4585415982fa05621efc37f290d05662ec87b32a4e259484a896707be168c0ac89371fc60e345cb88bb168a3de45d24937822e26ec5c9923f174d056661e85a30b5a119c1c888730f9e216c42f88030e2213f406a8f1d202e3ddc0ac893708aa2e6a61ec4c5172d26eeaa68561174e1ec4235cd8523550f7e712817d07bd0fae43992f887bf168c3e98b9107be428c89083d507d611ac6db8c3d0b4626ea61ec7d3104a1e8c79585610b8625948ac8c63269649a41c58c3c9b6f549c4b290951fc6549c4b290950efe10443e988250f463cac80e952712ce450c4b290950b4636da80ecde5290e0dfc6c64f2b8f9617d42f38873265d11ae1c6953110fa205ca4d43df972211ac1ef8f2b203926ee5878b211376473c591501d8b46318462791cf1376318a795c7d316420e3443e9541102e20e41aa86d105661e9a1efc3df189e54d462c43dfaa9a318c1ef8c5888d7549c4b29095172211ac7958fe39fc64b1c5c94fe3974e473c5d24f7990fa4dc2795d52712ca4564aa887b12a5236161c58b7688d7549c4b290950822551c23587891bb6521c1bf8d8488d71f4c41287a52a4e259c8a18965212a168c2358ba71b6f4b1c9b9446baa4e259c4b285a30b5a0e4443987cf1e56407442d885f10061c4406a8f7926620564148846b12b23f8c22a825b1b6d551eaa783392a4e259c8a184110b4655449b9c8052a8e4dcaaa8d54d174d553e3c48b9ca6e715842d19372aa9b21cc8fa554b85220f32aa4c7891b8d551e35d882aaa8b1b242fb52cba59602229fdd3fb0ed1448e384871108c922ce8918bca87bf22cc94483dea937526c41c5123a90e0dfc5c743df8b4615842e18967228625948ac85ad0f1249cc934880522460f7c235833f26e725a44b98967228625948ac87b1100a448c3ee87d910820d74189862726e546d618091b491671e244595543871e4abaaa0c87d231d54fe439838f07994b3ea038424a39b1134967844a916720142b085a30b5a170c9399535226e259c1f0865f08d647340a8835d1166043a2ecd5231be111ae8a1865f0b56156c3c4851b08d617624a9c4c507ba254c2e0553d896212d42028504a77f50649df86e2aa7716e440e908d06ad54e61e491f4aa6b16ac2b085c30a1249cc3c49534aa6f1414256553592ce450c4b285b30b560554405895908d711ac4155349847e4d22a99c057038954c698487a305660d52a97c4c517c954b612480beaa5715a409f87e100ce192410f5529a93e210aa93c5a30f5d54968fb9193a3261ebaa91c17d174154861888c52a3af045c8eb551f86b6476a44fc6f72a36227c39e549384fe1ec437a837529255476231809101a1546e37b93d0a3b347641da5519801e004406855178ae613748a353c99242248c4b9899d0fba1cf43d693c8aa2b4aac2495513850234128f6d1ed05a9543e84a91592a1d44ae1bb912b0b224532a88c15506d2471a4e4c7b106ee0edc8e3891d0b222722a87c3772a1b4a442c89220aa170dac90e9148a0b30da408b948720b24472a84d09522b2057c2c89290aa0f15a418887e0a413219c90452c388aa0ff496155058cca19c48c555039bea1e246f6550187ae14442a953c3804214549e140b1815202c401454ffa97e15c4a7ed261230d3e8609081089e9f3d3c80c81e51f4153ee0ca819105f553e62a285131feb0af417d4f819ff63e0428c8ff4a62f113c22486132195225e029803701151f8e26484bd17f5176628485a7126d01de44b85d880eb01d400080768fb71f6c29487e2946b055498b4a339466)) (q (ReplayFast.packedGroup 6 0xedc0b0878102a2013431681d504ae0ab447c81b48d27576c2b095cd12e2249c4b3914312ca243484a85a502aa0da41ad880b22de14b48a0834b02be0ed41a4882f0f021a4c08e809504a6571c1555513924e0ed28f8d1f12a262d5aaf6c60d21e157ae02e80d09197232c0ae52f189724bc2af4c3b52bcf2c2413f8b1caa1f15841bb87b1022e543ca4f95cf92ca573c82955e58ac257321f4c3e9297d578e2a1859eabc32254a1c43b187621f6aaefc5a922dd577618891daabb70c1c49455d9a2c25732aebc27f174157561fe8b9aaba31ed408f82d5120a45f489795d0aba756244d789b7212a45f4ae8d03b2b9f16142e155cd8b4a170aae5c91b11b157261b9827f238d571e86882289b3f0da41b98d9eab8b1ed4183836f023e0b643f083b7284a05824aac4c712a936361bb8d8c9bc731848bc8de2ab870c1cae0c3111899497625d925cab7f1584183939aa3871c44ad04b7396e605ec8e155bd86d20dbc6e055bb86b62e4a4aac5a707ba19444aa55b99fae167a71dc3dd1c7556dea5f803f29fd56d611f8f1ca0eb15c4a7f9075029d56863e78395260d566e2b894ff20ea5602ac7c61907e125562b28954ab03049c190814eaae3383c0628d868197219406553c990222194994c39b10b54ab670b87891c4549a60938085064241ca926c6b308e9470e8e18b72a3bf16ac8b751c382ee2e7a28dc5650b4e0f7428d87d7084944762ad91c296e7490c5b99580a10f031458449b18ae613742e749558a36255432f868b1362477a7fbc6530fb53f6e84387dc987f0ddc61f4fd7903a54ec1ab8fd58d5e11927b4c4510b3d312e1bb9268987f0dcc6254b73827a24fe0bf8b0a909749a41c58c3e827b16d4233959b2b1e04f440e8f6902fe15ccac8884b2982219cab89499231e20e42e7877f0d66185c36684b709ba46f490483630622045c2b4893f16e609fc5bb4b73a7920eda49fcb89255a2ff2425d59b2b1e04f47b487d310960ccc49f959102fe2074188811716ee0dcc13f83b7123a42544a18161255603045b98fd520d22e6a5b9c31108ce4ca4374829f1fad212ead091f5072a24fcac8857302fe2074188811708ce0dcc13f83b71242464488e806716e65264425933706ae0ac411685cd017226e498b4b7388ce1ba45b9829f1fc1284e84a8a12927f564449f4f699fee566c09e881d249a563c2338f690e4655c40bf886710720c443e9833316ee09fc1248fda9ed33fdcacd813d1ed2563aab8c867231e207441c86170b6a1b9c95b869f0a8a21627b4d24d0fa63da27fdc65124093fdeac7831108ce1f4c7fd95b5066605fc5bb837304fe55c41db892112e62a943d28ff72a9f553c5d24ff79fee1cac3ed4fd586ae08ec7ea532988ce4ca2adacffb2b3604f440e958f06221f3c1ca88610dde05fc5bb957186e609fc1db8923133a55c45cb4b738d722dca7fdc13d2b1e1f4c7fd8f69866624fc188815710e2565c0bf95b52b4203147b451878ad6461aadad59721d705fc5cd4ffb827a566c8fa8871127f05fc5d045258ae6101426e8448827b119cacd958f127e04f47fd88170622045c3d883772a66543c292877f135e22e48c7883b2a0e44742e6864900ce0fe422549b987ae43aa23bc58d08ed24feada959b027a205cac78311022e15a42338ffb0f620ddc4e495332a1e26e4292877f135e24fca55883b2352541c0bf86b317c21cdc28c8472ab6b04f4ac7959b1ff654cc3bf918f02fe21ec5d055b390f64f3a09ec13d2b1d3fee0bf8ba6827b05fc5d28ba713ce04f26c6c3731b193fde7fb85cd1ff556c61858dc2909720742da850f0b3e0f641f694990ae61f3c1ca884b10c254ec1ab86ab08c956be1c28dacab5356a46fb55ad8f6237daad5c6b308e556a6a8695a7871635f2552c56b154a53baacdd59b02fe2e4aad1c7b12255566eac795a32b3556963bf930cab47045c188951104fe56860bf8b76ab37045c91f959b02fe2e9c5b0951b17413da606a8f68ab37566cacfc17f1749567635b9250aa670c442b487b106ee54caacdd58f02fe5666188951f1725366e1b98d9aab2f21c438884e32b2b24f42e755938f9e2162425c7cf0b6a489c20284dd20aa173c231859f109612b2ac8c8712365563e0bf8b94ab1b374cac5c37f1af9423684689bcab131ed418387dcab0f183c3405583862225cc8c88903240a40f4a55911d05aa0b643b981052b0556164548070ab070ab447c8976aaf70ddcabd47cd8f9a2182ac0cb9f01663562362c81710ca1b148c7557f86e60dbc6c8413d8622045c2b485b30f620ddc40288432a1a273c4e989af117244bc3ee911d027a1e24915557d81661912abdc3731b791e7e3cf86dd107514963d885692a1a26bc3ee877f0a4a20eaa86d09522b25432abcc86523e955de3cf86d1107555d62cf809f08c955ce73b838b1b4913862709066aae31944263873eaadf387c13f8d86aa37204443293cea55712f4062951a82c712f406281632556546aab6d3e10b3d55ae1b983691b3155a601e8d84aacf0c44a8f55658c86070aa69c5f30bde0f64a6945eb8bc617ac34055638bc217a43404217842e437411054cf8bd20f5c2f783d9299d558670b83dd1bf1557e25a8751095d557604d9554aab70f747255559824e0bf2aabc24527e9555602980d0a5af4564423404180824b5aaa9c3f307e2) (q (ReplayFast.packedGroup 6 0xddc8d58ba4a3ff4b5c4b251d38a7214548cd80288eb71d6caa843efa36e52fc1f7930908d501ee093919b00f606e429e933ca35317842f987a6a33701ecac044e98dae13a4245518585623e82843c1771729245e4b290952b16521a461c15902ae16f41c74791927625cc2b893028aff421c4c98415882a0c1c2b0811f06de3cd41db95bf11f21ed4b0082810afe170c2e385850e6e230c81d457f8f6a047c4b28969212a24044b992d102c20b643f08361009a18b4a1d8916882b1584ae9830706de57443b9811f1e6a0edc47c87b50b6646142e190390b8e16142bf903b118e25cc48185370fc20b6420a85fd0c5607543c8518592ca25a484a890112e657128abc80b0b4a5734838882e9e3f55246e7447f8a1e52fc8db83ef090a11fc9848f1f0b3d43be28a8513057d421e05a8b90932702d44c94ffb91f22e424c9c159172911ae28790ef297d0e3e05a818482b71584ae689692322045ca9294ab2b6105662de8157074a05e40ad872302b23fec1c7817918a90e3e7fd838f0f62056c0bc817d08d621f48ab881713b6276458796351326417e8438b16a0a315b42234ffb82b605f40bc8ffb0b7a0e940ab872302b22e627fdc17d071e11ac0ad887d22ae205c08b923f17253d0633e844688d705f41c787b10ac211ac9364c0388be4de25d8c50f0b6e117c26c941528250e3e1c78bb0976b16dc8e9487382f22c2a363c5b708be1364a0a905f0da61b1c8d1438f82fa2e9c5da815b0b7a05e41d281570e4605640be8f4110e61f4c601881d071e550c49b933706ae14fc3e48709057600842c3823323fe0a44a9f4c03974a2e4c0aa8c0323293d06b14951b16d1300e1bf837b16f12ed60ad887302fa55343e78391239e217c3888b9302ae03540aa8b7706fe46547ba80c51801056e0ad952284ef1bd413b415b82b62ec60bc87b2970b44145bb4b65974e49145c8415b82b605f49238b770f621584aff90512c12274a5b1c56123ee132c8cd8968922b2c8c9a58b0e9013507c1f1464f925a25fa23cc91511b9056e0be81791616202423c817902fa0e942de815702b62d94327817d1012056c2b095cd12d225cc5c2817d08f220240ad85612b9a25a44b9896512020e3c99b82a50f122d8c5c887b50616481c8d4856d172d2d965d085612b9a25a44b9838f266e0a945b28b85a07a2e425b2c5612b9a25a44b9896512021dfc3c48b63230a2e5c7fd8b9096c7045c5d887b506160b541c28b8482b7202423c838f02f205f41d285bd02ae2d8c3278561071e57345b1896b133a2d944f589e702b62e625b2c81d25d61bbc3bf8789173a2e6426486b90e7219448518b9696c7207497589b386ae23ce05e8644901311e49bb926c88f305e40be8b0b02fa58dc4048479136623cc5e48bbf17524d043da830b1e8123ce2b08b632682035c3bf8363261a521c4798bac96c72edc5fb92d111e7132447949b3ac6e05f44048479239e2f245fb85a3099226cc5c64809978a303c8e793412b4a2ed223cc17d10122d946018811268211e43bf86e1261a2d8a601c56118064d4c5db4b65901205f42b091cf16ca300e81c91f71806447c5f44b65a39e05544b2909524420dfc5c6480982fa2f2440884790dc22d92327c15917e5192e41586b91731056e1c887cf0d7213242b095cd12d626744b4897312ce450c4b290950b4a045c1d29335105616444018809293e201c0ad88610dde1ce439e864b0c9e096c9205637ac6e1584ae68965212a521c1bf817d16ed58de0be8b928fb31e243ec44d588be135498256358dae117c26c905f282a455c7989218ac6716dca0a91a2892b216442d86ef06c64dec0af85850b1e170496a8494a827504c7b451a38bee11448d156318b0a1702b17c7cf0722217a9bdc8c9212a251c4b2937aa6cb13949b246d1a31e5304a4c951b107258bc36885e70a261de4846907aac5f20e441b86d10f4d58b61588108a33f151c092919e9ef3168c7bc562ba31245aa7a0c77f1e8158a6408886522ad032e40880caab4f569c6fb54eba9d6216ab13c61921950c4e62883131a39589601696238c0e40c2b10c3dd19014bae3e792eaac3f549c5b955ef93960ed28fbc4cb0b8d464e3ee89b7935e57bc4db44f1aa1e13c28bdd17b23ee16148c954fd9236238a698c3691a611486a7e8520ac3b0ff4a05896512864b4ab0dd30b1249484e3d89212ac3309ec6215617861e0c44613561581821382b08c5612c21584e08f836f02c1584648e89252bdf45648be95eea4a32dcc70243e187c24942b07cddf2c0235eab06c27b076d582e6bc96011b9558262c2930a8e7f3e2439f4e4d86d20ddc72656078f2e4b82b02c1d328a90ec61408653076113c62788c4cac0706540c98352ac030dcc8b855adab5a1f6288ec6130d05391e3d8911c9097212c63a4dab9c8e0dfc6d555ff8f620e2ca9455fd897603149e851f38f9e0e54afe4da1a3e63682afed16b260d57ee1bd91958b4a4652afcc761111554962d29524abef390c91f8e6ca40348041a555f580a600a29c7c55b271d57ce3c48954abe3300c5f483dd17ed57be9db9290abb72e3413f8c0ea50f4a1c879923ca38f121497a49a586de047c8e349a392be268a3c8c791134a1962ae3c78922dd23e634985612b9a25c4493896912e6259448090950f6a0c1c1b7811f2ba2574c81d82d90fc2) (ReplayFast.packedGroup 6 0x574444918f10721acc30b847718961584a5f83db17f2168c2e18967128211cc2648c1088ef15843e985bd1112463c3bf95d3102e20e430b86b30f620ddc4db87dd18961584a5f83db17de168c2e1896512ce45644a084772521057623f8177174e11fc0bb84f10176205c4d985610f620ddcb0889b702ba0edc3ee877f10761b645b29269133e2d120aec56100f626cc23f817709e22e642d185c312ca42541bb9159252216440ae811506020c3c5a2808520e526de2b089b697df0c3c6e292691a4111fe05d8817136601ec0ac87d30b7a055c0c28bef1112463c41c877f0d66317423f4bef9366055c2de8159030a13c403d847f0ac2543c3d8837717de168c2e1896522b2542442380c10dde47743d88d9698bb15843d8837723260ddc3d8950f0ac214ec62e85a30992170c9c989670b1a4e0a29dc31118a913c605d8817136601ec0ac87d30b7a13c40bb95b70a7622248c788390c2e312e3d38779278a090c1ac453bab6e205c2b08b990b46170c4b389410a76312c61fc5610b46170c4b489730f621f743bf883b0db22d8229dc5610b46170c4b4893b12ce197c4a0896522b230f4625837725221644a038b9d0a362e5a278c0bb102e01ec0ac87d30b7a055c0c284f10a7622248c788390c2e1e9c05993c48a7701ec4d984f10a7602ec2b08c6b0b46170c4b38941187e312e2d188171c3a380426283dd12a61dfcad5883a987f15842d185c312d225cc40b950f0f621f743bf883b0db230d229dc561062254846f18c59187e315426287b10b4240e41ee8953272625a43eb859112764b3a278c1570b7a05640c280bb00f61f4c27888890a1e205c05980af255214ec29044f1936631f42788c4b1c5b055c2de815908fe06126f1c31118c5312e05d88172aee15842d185c312ca45640ab85bd02b20614a4c950f0f620ddca84884701821bbc3d88a151896365e61d8f7918ad13c64d9841509e2374263ec07b136631ae7068befaa1e31524d9c159210e05644d98bef18a1312e40b84e5131612c42a6840b08c2581c2fb4bef9bee2a36a4f81170ac21ec4a8695ce93670564ad3484b86e60da46cb469397f219be5f785a126962efa0adc5a302b5198e337866288d700f4ada415b898a0f742388f0f23a102ee03d8561136605dc0ad8693109602ec63e8c6b0b4611ac2e140bb9c1602ecb0f484b8d26056c4d9817700f6056463087d30b7a212c40e8a8d23ea4bac44587111096207454692eb0dde382cb0f89651286312a6e7c37302c1312e6c595fd1c252a3620a8dce9097543c716469382b626cc349884b0166353247cd5fd18ad212e4d9815b109623e4546839501662db2546c0b31a95212e2b095cd12ca4564625847f816635820adc1591bea15840ac807b08fe259484a89b302ee056cac68c51290e374a0adc84b0ac2056403d847f12ca250c84a8969136605dc3e985bd103a378c6f48e6b12e61584628815b151a540c81e8dc2951b145c08b91912b6204fc2d98a8d1b861ed49154de3909620742b0815900f611fc4b289430fa616f46f18e551cd747d4975888b0dde1c446be95fd1bd539566be83851b85378e0ac807b1bd1212e2b0815900f611fc4b29159136605dcad4884a97630dfc7174b6d903a16e41ab908d0c8a151498349b380f605642de8157030a2e945ca85612b9a25c44938b7706e63fec4c98b99168a49a45cb959b25122e724c9c30f2c19230e8db91b520e9198e33185f68d970c1c1b783b68aff501c28d447fab9a170c2d18e6a88d70ce405dc965212a378a03dc0b5017640e403d86cb1022055c2de8159030a16e405e846b16d902ee4c9847f136601ec365881102ae16f40ac81850afe16e405e88c308be167c28889e90175230e1b48155118526ce03d96290d95230e4b290952946057a365c99308fe1a4c5d2447f80f615fc05e8d4d0f9e0e5440e89b3260d02ee0aa836912ca42540af8971124e16e405e80ad01762d7c5b794a32c02117c187859f23a634121f7c1170622544203dc07b08fe230a03dcbb107de230c0bb81590fa616f403d88890d962e742d086dba6962e4a365c817231e20e436d86cb0dc21e9c289877906b208cc84680a10b6e528c756407b93260fbc461817700f639544b28e149cab45648a48b9280f715fc4c988c302ee0fbc5d8807b1c2b40e45ce407b8fa61b5c40b883b23521dfc1bb87b10ac2055c4b2896922b254244b9884701821f74377830f18062d1440b9499230a02b405d807b00512ec64618177132648fc05e8d608f230c3c7fb447f82ee2e9a1f7c8c302ee0fbca5f83db236e1dfc2b0879108fe47dc5d0447f92d22e84265930087df230c0bb89930afe0fbc5d391b70f2e52fc1ed83d50c3a1dfc1f48571024e15843d8837708fe170c2e385850b0612dc42189d3225e057c0608791097e2e6c4f4845f282a4a64601479187d22e5a23fc3770f6215844b28969212a4564a84897312764a4442380c10fba1644377830102ba300c0a7853300ce2e5c21384bf17350fbe46181771326158491f83ef2b9a305a1f7c7911326230c0bb83e9247e2fac3e985bd02b2221423f83ef1caa1a4c74547919326230c0bb83e9297e0f542bf923f17d60f6c2b887d30b0e17d45d88e1512d224ec2b88561097e0ff43c884270caa019cac08b5c87df16dc1f7447f897e11fa91fc5610f62))))) (q (q (q (ReplayFast.packedGroup 6 0x4c6a906c81110ce20da8f1c3a52b8640da8e8c7bd05b1268640b88388923266c4d0894322fa17142e385810a4e12428e5c5af0b464bda8dac50f0a261ea28d8c36d22e146a69fb8332909325948ac914912e2249c480896906221ec408d837105b2211c1db82592b0514d60b0815f0a6614d42c78591093246c44245193903a21628c2c41f07c544ce1a6871e9e570904795413b827644ca843c365239541d63e1886b25dd414e43e954a815b02b405e93a2a09b05541b4815e9b6f0ddc6db4ffb824e1f1c19294fa9fef19cc333918a9e6b0554407920d0b8d36de8ac90951b6d3c3e0b0815f0a5658c224bc8c926f6251c29384969d5b16942e24da986fe36a26cec3731b393a2e00e802301a13a063e592e09cf7158473d489781b6225a357c6af27c139ae9dd93129cc316dc9374e558b4a533271ac5ab29c538c62b788790f364662716c15522b2425440794ca9c530ddc3798c7c8a3f117c40b94990a3d1b1e320911a8a3f1b5c26c851f0d8e20ec30e96328cbf047c32f4e1d8a1e2e72700c4c317350fee1fd84989be301ec5d14de38e22032a0adc15b02ee02f45b04ddbaa2625c2625d1b91895375e0fd82a09b9f01ec7144db782be05842c8852e9b270dbc1b98d929b435194ad78e34892b031424a4d9785664b6a6bec67b0ffd31f684a9159108a211c2c894c698d70ddc48e89251e6a45648be93b70a5d31763e287fe989725942e24c3f902e21e49ed4c0390f252925f7c6670ffd2e1630b87a896db201441749178716245a5b2c5150a260aea509c303076d26ce9e08e10933f21ac8fa438f818a373a0adc1570b7a056c1d2838e922f2014a0e879f13a614ac47cd17d2b991e7e3cf941c9187158c182939a8f3f274c062927a8d8b22e48c8909512d21b12249d2d509250c2618489b482b7056c0be86d38166353a0adc15b00f616f40ab818522762e8a337c5a50b423a420adc07b02b6205c337817d1be631446fb91e31be235f41c586f5293e21144e986d1a2fa44bc362c7af0b0a4882349c563022e0e243de9183293e1614829466f82b6205c0ab85bd030a01ec5d1887910721b84998465f8f7a414a0adc15b02fa37d46288df70b4a201408b87af12ca42548ac8d7d071644140b08845283a37c406086ef180637aa2bfd15d0af241320adc15b16162e945d38ba10ac657344b29159170904ee97e89d280d701ac086813a82b7055c2de818500f6056c1c6960316162e945d38ba3022e158c440831f2b9a15fc5bb896517360e2c509457f8b6e117c26c94150a3e146c8d1866d0da61fe430e848a82b72c2c5d28ba702b62e4228fc8210e16032a28dc01f004a0f5c06884ae89e319b43fc4275822e05820aec5632b99056e2d285632305032e2db845f09b2578c3d5407b819605dc0ad80bb02ba01ec2b0827509e21f3c093857f1732168c2e1896512ce25a44b890950cbe25cc49d8927172605541b4914102be14cc29a8b772bae03144c983b717422e6c5a284c90a3e2e7428d9269172d15fe3e7881110ca216437787111732168c2e1896512862ddcafe8b9a8a3f19344614275819605dc0ad80bb02ba204403d856109e21f3c0939579072a4bac1ab86ef04462e642d185c312ca25c4476892717422ddc1b995d72c0209d418081ad05f913c620a8b9088e72044a4c85b92982219436286d08197056c0ae80bb00f605642de8157030a11cc27887cf0196147c0598c348a3f045c188851f2a4e25944b89095124e4504b07451f9bae381c6c081552b91032e408856110ca032c42c885b0dde0d8c28f951b1aa5147e2d185c312ca42544a1851f11f230ea28fc117290e05846ec80c51af513c623981570b7a05640c280bb02ba20441ca92eb2afa0d5a239c15b082a57040ae80bb00f615846e285a30b8625c4493960b2a36352a0adc159210e056c0ac807b1ba637a462889172a4d056e0ad84f102b201ec05d815d02ae16f40c28473102237a46288ded022e549c91a896900ce25cc05980f7015e147c6e1839516d9147e81e92050efe192441d96270895056e278815900f602ec0ae81570b7a061440885b91bd231446f68de72a4e259c4a080f725ea056a278c15900f602ec0ae81570b7a06142398811293216e4a6085610d8a176427885a30b8625a42bf851f0ada31449038dc28aff16e4408850f0b3e5264a6083950f9e4bac1ab953b1fae581c98f879f1379147e0ac80bb02ba055c2de818508e616e4a60881129321b142ec8b631bcd13c62dc88110a1e167ca4c8c6f16c6398428f84f11c620e543e792eb1fae581c98f44f196c639842b68561240e231c4b485c30b0a3682239c811293216e4a608301062611cc23bd5b118a111ce1ca87cf266e42cc158922882bb11cc0bb815d174d11ce716815d82ba26cc03d847702ee15fc03d89b302ba11dc3d8856106ee26dc239817709e21f743bf91b70d2513c6278857f8b461b6a278d24517dd11fe2d08e0288e726cc1bb89b70f62057405d807b02b215843e985bd08e61f743bf847702ee46dc33785a30b8625948ac9291100630fca4e4477aa1e3a0462a447393660ddc4db87b102ba01ec2b0847302ee11dc461866f0b4630f42e1934b2726259c4b48dd51bb6164432f893b0afd11de9228115024e36da239d50f1d0214ea0aec9b3017601ec0ac87d30b7a205c278847f02ee) (ReplayFast.packedGroup 6 0xe64856522b8322063c10c47c18a9a1f0494d50c9a19248aab2ecb69098a2d9ab2dc4430a09596604d84b0acaf0804a2f56558f8a19843ff56538f8a1f043b8933b0edd0c2608d8308a30b0af417c494b82c612f4299894aa2db00bc8c24473a2da11ca099c01f004e04cca8056518f8615e47fb87feac9f0e149d153618f86525c9b0885aac9b1f0ca6682d2a42f01b490b564b8b7251ac0de859b25c547aea0b879b1e6247aab24c4df260941660339058a7e720449f940c784c6013484b80c7115e2382b23c69f0e921b9a924c485249141f62cf881120f9591630992c4ac871cc43eb842303da1972a18c62d0cb250c484b564192c21c1ab1fc339057d512646d89831156512432d830b00e543a601990e8828b01540a28086ac7b083c01b819100ae48c40a2814d2aca0b741748fa12a0200a28d0c1fb234158ee309803f07ea428c865419f8eb2067a889c039222558e601d931cab0717b43d453d78cb64f5c03950338dd21b9c40a90328ef71dec15e49ab820a1dcc4d550878f6a560a842c6d9134102ee41280ba8ab7156c3c49087210a5622b1bc37718f958d6a7f83f2ac6715e43e38323266558c630683e52c534c940ce561f80ba034aa85c3112a154f3e43e93ceac1f05541ad88caa3f71f0c8fd881125ca218c3c987ff10721a7c96d47818ae2053a2c6c58d0f01583613d8d86ac17168493855d986b657641da5609860e421a919c55b0f121ec491952a3a81a1c044b2894322b24a8ca74560790da57fe3e192aeabc71fdc3fd92db065d574e9d986849ef30dd47bc49c9822e0c444e446a992e64e3a232c6a908c9574629595ccab9f05548ca55c98c261fdaae2c5db0c6a1ea43fb54038b4612eca0151858bfe4612ae1c81d072e0d5aae0c5d5036d4eee317869904ca4eeaadfc8db214e425c2e989848a93152429e854f0a864ecc10984350d093f4610886849f7b3f441318fbc8f9b1ec442341bf837e51ac3e655098dea5424b0055bd8db221d44d055b1872e47a2ad7c07b16e556ae30786e2ab5353343b355a7a0223f3c1328fb6ab4b0d6ca65513f8b521e2489f559b86ce3502ac6c87106c64abc654558b909a167aa76c15529d955f600e802301a555e6664835b196d55de34a90d8aaa332ec1ee8cc0aa9f09fc5c551f1a3e2353a78fcf1f1b9936566ca8cc8a9672cc45b98bcea4ff537c5514ccd804a06848c54ca9ab7a32a46668367194d32a61b2836d195104962dc94b280b3049402c50c3a18649faaa5d54f174536563c48cc09b1f3654655837b1b1d467e093812307350486090919eaa931a9c24e8464aa7f138c14f508d86a24232888c6850d061f1c88855258ade18daa91cfef1f3e072c7db55158e9e53326f2cde5005152362be832d266544563a694cc9213059ca4643198632242415548fb805617f420f851907ca193c32d41438296050c2a94005800a23a4115800300164452002c8d311f60012a89c02d289254468799030aa1f0964383550d8ac646aa546c38b151923e647c89c49223203c0aa838312214a9e40292a6a8071c0422a940328394a162b09284a617586c1da49a38a524c2a3c3c9a30f1d1e0629884988d6b0d6c1b383b28d3b0c348ed4077822e15a418885b306de1ed436589a51fb6247449089250b16163c2c881512b061e1c3c09095120224d403b816105b21bc435a82630d39542663e891caa07018c0e054e38402022aa66c9ad103252a29dbc5a50ac6586c9db54cb84fe0d9c1da54c78bce1ea287fc32d21fd52ae968880b06b642548c0516da2da463a950c1a120f549c62b09271229131ae48e8c6b1396456429492a08c6f20dc3fc87fb0c6e48628a5c30522953cd63d8831122993bce79a8e2d12c93b9e77388511de54d5630787f8a39712ec9aa91cb12c9436686c8984a92f1f0c42f4be18c7642fa5a9c5110a2616642cd949696332c645a9806d17c1529630983f6a8971a54a2554a388da106c1f1549d8016043a267c727091e133a0e1c54105ce070aa3ec6950455223e222914e8387223c0e180610aa55176a2e9030a87718bc0e49422803312d427f40118032004404554158032004404354138e52519aa04c72728cd3e0ea048031006a3e0aa04cf7b00663e5aa03c2e928e14fde0a68445011d4fb63fa84410d110aae3b982aaa7c3182c0189030a66300bc9988070a78b072c81853c191c623ac9ddc1b5000e08a29dbc305210d4ea618293a8a747031408f8160a7371c448de9356a70715cc2e7537b8af64c5a9bcc0c506e6057ca039514a39b1f948e68504a6ef3d3420f9000a6bf009400b80bea6a7008c00a80bea67b187496247e58af215d428247a38c221f943d14b8997120a045be5335803600840694be58e6e108c5f25331a8fa067298dc8df219a1854226531388aa12ec35c93ed0b893eee0d78fbaa61b30f45cc53098ef20ae2981c81110ca445a980c5fb0c5a108c3988658a5fb17fc4bb83e3125a237297bc20f25df051c04352eb91a240c2970c81d0b7256e2193d4e726bd04b61939409025a05a296bc5bb29754b3e954915b22914aa62b085c6a5331e24a9947dd8ad20c443ee44f18f8a1f042fb913109e149ee3888811295149be2ba85ce896312b4258840d01a149b62be87faa48f1ea4a5b87a2a48b00e40d45241809a095c0da523f80ae07cc046522b8c86)) (q (ReplayFast.packedGroup 6 0x558c5038aa115ee53645744a078be617842608a9702462a3c515888b09de281c3d09563142e2b54328927f2059285e54b8123151e28ac26084ef140e130c73d835b0b4a17044b389712286249c8b787892995281e5688afb15e62bf457584bf25ce1e24b40896689df2a7c0918a9707aa0f642778af515a62c0426193eb10160d6c2d28967228638d44178ae30d66298c24580b70a0513be277812329ae2852277c31115362d8c54844c182e229e45158a8f024613045228afb15fe45244e9912f258e28840c18a04898329e45478123152e13045818a4709d6274c89792c71446060c50344c18bde28ac2f48a790e2e048cab18a97142e28ec52684c10ca21bcc9619023147a13bc4ef4a17951e29e450b85650ca205fc55483112a6a282a554c17b13b5285e56b914913a644bc963817b142d29e6547817f02e205ec0918a790b6a2b62515d693145529e64ed8a071412559c4ef4a2b95222a6c5548a970b46115425f8a8f024627b45158a7902da291a53cc15526f229e2515c16d0abe3ddc4b291592292250ca0d80c112e2249cad78a4d1566292ca8d8a2a95b30f6428888110b3d2aceb048a87142228c2554ca95155202f44f04aa9816a2a5254cc0870891293e2b594d4905b20b48a1922294930f541eb857309e63d02508c39923a9275e2bc83292665254e2ab8952934f2bac4118acc8247048c4f648a188ba4b92418c9651eed048e091817d151d1e3e1ea8017004e009400f8a3f282e2922297c1e703ae3ea2091c52f142a05ec09146fb90da21fc57f412382462a6a0afc5590a6d048e091815f146113ae1b5969682bf2a5c091815f0df615f41d2833907aa14441eb878f155a1f0ca728125022a45044649095128e259481c84eb15321714a0b93c92d3913ae1ea85810b4652fc5778b9d15ba4b9427586ef29d22b323c7c369152e048c0af86fb1de64d2c26189d70b42228237dc80b0b4a1bec518836902aa44f455646fba9ca04543e98a310b4a0d6c405836902aa45044629095121e450c4b2918106920d2c417916f207217143b986950c0612ec3c789a70d7d057e091852f152e283437d85a502be503441885c482bf05541b48965212a057c0628a108df714bc0918a0d06d22a5c1ea8a25149e505c7798a1b144e155c3e188631022125450841238a5e1bec0918a149063285c25b84c3271a288237dc3390bde17cc41886fa94eb0f54a5f46fb867217bc2f98a750df52a6654b940d15aa171425b84c313ae3e9c6074a758a5e2a5c1ea941702d6289c50d880f06d6293c973896522b250745084a4f952e130c4eb8a208247048ca7249d7952e12fc25b8ad9271a2b52450c3d515d6505c57e46f989e64e32297ca99152e14bc4508aad06d6202c4eb86f9022e05543cf919514e91be6405836b1486158c37c95cc93af1444297882506722a642da94d289db15d443f84ec914317cc54c83390bde14bc418c8250df5208e27b938c8a5f2a6419c85ef0be62aa42978a4b0df7208c96b452f955214bc51846f992ca4564a0e8a2c8a5f0f54a0b969506d6203c54b817129c214bc4ea8971283a483cb4b86f90df62acc56785792cf11bee1ea941720725a342e346f987aa505c0b894e1152e1be425f85c68df305c453a452f91422a5c1ea94172d2a0dac40796992d3614bc566903912ca4564a0e8a6e8a5f0f54a0b8a9702e2538496b836b101e1f4c1e784bf0b8e25944b4915912762114a0e88432d2e14bc37786fb0df21edcb4f89d714ee21d490f806d149e279419182970cf64c844188768a43f0ff425f921ead3f0f54a0b817129c212fc2e3896522b2483cb4f521fa43e04fc21385ff061a4a02b4fc16d13e15a6e0b88a9aad3322841ea941702e253842bc967915360f54a0b836b101e2a5cb4c969b13a645f481c85c72d3b130c575569ba41e5a5c6e556998af20f541eb887515b219e42e3844d12ca019c8ac88430a5e1eb409f830122b95a5654c8aac95532a5c54c836922f24254466896513aa2aa4b4996952d2e2be481c8af0ad2f203c3798844ad2b45e484a896515525a4ca708a9b2072171c577968d95b22baa554c3d5282e2aa254cca992d1a0da40aa919515365a4e0bf89ecad1b5a34518569186ce28b291dc15524752a661ea85ef0bd22aa497294170e365a4454d8a992d1a40e44b2909522f228c2b48d51b2cc55a3e4359320ad1b5a3454396838732009400f812f2d055a360b8968d297a2aa2a65d4cb14e55a369db8a9aad172074b44c5b5297554063e39500ad0f205c96b568587ba20a4237568382da034c0b45681a286577ab3fc37127bd59f62da94c0aa0316d42ba9500a48b0834922567b870e4f7ab3cc7c70b7604bca8045978b36165c2a9521f8abe487a84dc68f0c0e1af484d942caa8b1b54aa256778bfa107c87456758aea21b43fb567382ce5552b38c239222559be1048d84acdb091ca5c51eba3d60f54a0b5267ab9a14a493351eb8ade47aab35cfb728d64042b34c305236127464e8894725e1421e8438920accf0c446ae56658b3e11f494f566382fe2d82b30c7c7064635f2b2fc7c70cf60c8c3ff54938622524a925c11b0f6a48149258892a86b58dc8a9534f823e4d3c8e851e586e246e418291e49afb15d443f8d7ca43738b490d529b8c4e50d2879d4e7260d1f7e879942c8f171e2c3c187dea15b) (ReplayFast.packedGroup 6 0x17bc2f48a97097613ac3798959152e12ec43c80f7204d02060918a970bde17a451e8a37148a020489d8717149a13ac3798a4b10f23ca4a604081804e005c00f802508b228cc5228a3d152e125452680810dee28b224aca45097613ac260408188b22a5c51e8a450b721f0c450853509760f541eb961d092228ec39c85790c9204cc040844c88b317bc2f48a45152e28f40918a3708b228e438d84bb2b42293427586f30f1e4b9c4b2894325a614c47bc8a2c88b317bc2f48a45152e12ec0918a37063e0e3489d8717149a13ac3798a4b10f211641e642d793da13a45518123152e208c56589a7092a0b5c51b88910b5e293216bca9702462a8c27489ed10462b2c4d3882d1122208c4e18ae515ae502c4b2894305ae506a4e1c4f314cd20b64118abb1572157c7bb89651286506c0628a68892b208c4e189df13fa157cb0e882d092927f6411889115ae13cc53749df9046277a4d3c8231596048c54b86ef1386269c4efca3d2c3a28ea4d3c823134e2b242af8acb152e17bc2f48495107e1c8224acae50f862074538886b0929269e4118acb152e1bbc41189a707aa505ca5f85a313be25944a192f11521277e91c8ead1449269e39189df128625947bb92e70abe269a4efc6ef10464bc4afe8a6e93872aec55c88318abe4bc44a1883092b313cc53d48918f8621ac8c9482d89e629c22d7c701145914d651e86b9149513d61b6917689e70314380838b092e14d2275c5a3280913a605a89ec89cf048c54544c18f7a28e4522878f06e21bcc8ff92e688b71f0c43592b088b3040481343458e020e1c7b94123824613aa16bc0c514fd048e16b812315350b5e03d82d68247060409142d7946205bc091c2d7068a13ac2608a8f0246116422d8a4302da280222dc4f502e2277a22cc3d507ae2dcc1e7857309ea27f4273817b089241644ed43cf940202d456f436582da279216bc34509d613045478a970ac211641b284f305ae05ac2e38965079e277a200c307076d0f3e84a92d113e10b5e279856105ae171a1b2c45909d61584547834509822a5c03d80b509d20b5c9548f7709862b8216bc41107aa25948ac914905ae448441642d792ca45648a4896722860f3c2d095c7142a0b5c55b94bd15690b5e18885a10a1225c44938969232225cc4b289010ac216bc3da8365240a046c44993a912ae458c1db82d705aa07ac200925508b62242416cab114362bc4a5e93b715dd13a60b58a3088b30d1427584c1151e2a5c22c857b298605dc27992cf1415116627489db09d615845478a97068a13cc2e38965212a4b3c188917908b113ce2618a0488b311641a284f315fe52f457e44f389d615845478a970986171c4b8892709e628b454784eb0ac22a5c26185c712e2249c279968314fd13a622c84eb0ac22a3c1a28a9700f613a418880b502da291451e934312e2249c51684f386ce45c2274ca21142a130c967445989d62a3c26080bb06b6202c1ea91370efe1e245078a3f068f05b45ce434589d613045478a970a220f5c1a2834709e611642bd812507aa52fc5ce960b1415116654b8a8f098213ac1a2834709e60f5441684591412202c1ad91370efe1e245078b9c88b30f541ec930309d21164505482d951e13ac1a38a97098213cc3c5c5bd030913ce1ea80b51e5e4ef40b6807b141a28f42b08f772d2225c44938965212a0c448bc83b7145209ec5164459a59e12ec54a434789820d1c22c84c0868b13041a2834708b305ec7978a00868f2a6c0bf84f2868b13ac2608a8f02462a5c4e18a870e4610441ea83d9140e20b40e383450976276c4fe93b709d228221a2c365060e1ed42b085af079e171c967896512d225c448089732322249cac487e12c120ecc2fe8a150236224c9d482d705b20b54015862d068e0d144d5878b0a12168422c8958942b2894a5e8a26941f15b48bf482d940e0f5400b83d7003e021c416856d29aa112425b92cf297a2ab2503c3070f6a15841ea8017004e0f5c012801f016a13dc5038921124a25cc8be87e120723ddc324905115b5281e27b80b50ac2281c7bb8a94940f0c1cb0487b507aa25944b4915912e646448a487e10c92112c0338893144a283ca8d8a26938713ac2608a8f07aa52fc79789f1105b20b4492917d1c2920b65ce96090b4249c450594bd141113ee3c4882c89e70f5400b83d7003e15cc52484f3153113be1b2923a89d7048c82044c1951e048c54b8a2b098213bc4e184fb15ea2b4c2af84eb23ed13ee27d8a75151e28ac26084ef09f6281c0918a2b2ac613045508aa9142d281e54b81231386158426185c7152e048c4e1896522b2452450a831116c629e24e1cad115f62bcc25f92cf148d13ee5158a9f098228ac51189c309f62a3c2778a070246558c54b8ab3159a1bdc53783d50ca2407c53883dd14e52b3609189c309f6558c566865108ba408a566c9c309f62b3c5668ac925ce25944a18a9727a20ce42f780250bd2007c11b8a6f0e360d9c9558fbd202a28ec1cc81c49567270c27d8a9707aa17bc2f487171112409c81086f329592aa6a5e84ee94f352f456b4a47a97a2bfa511ca2b098213bc1ea83d9016a140c24586e113c1285e2f785e915e62a5c57c871711121bcc8154a0782462a5c57a8afb15da130c97384eb92ca456427594bd160513be0918aa30be617842608123151e28ac44584ef0f42))) (q (q (ReplayFast.packedGroup 6 0x8ae0168727238a283477b822b1d651c9e0168fed1f0a08ae09c810e844f286c22083bf01d20a841088213038e443448485b702ce16642ce849f08c6129c25480d1001e010c02d8a230c0e1c9c19c82271f9a3d2c7f68f850d2a00b4a168139119e235485388b5293a08aa113c68f144a3ce479f822704ca57844744a258d1e181c016942d119e235446b88db214e22d445487f127763f0c7bf813900dd1fc60168fa31f563df4115813929391c9e35983bf0542081c1088213038e0e6c1cf82c10f9e564c2a985cb0fe20614afc878120e6209441d94a5208a3e0c3129623119e236c0db8fb51f623ce4393909a94470efc15082110426071c14f8a2306720e6c1cf82c10f9e564c2a985cb030a1e0483994a504923ecc7a4900d1ffe18bc3069512944709247e58fb31e924034510c69904ca089c8579454844f09941134a1b877e03a411d829e9433415c1cd4a15836242bc4b74441877e03a41508207053e09247cd823b1f1e059c48485b7221a3e2c1098f330882026c50a8f9904223e4c75f817b017a3dec50681390d5a3e741328727188928560b380e9077e24242db829f0542081c8868f8b04263ccc220809b01a2016c0078f991d7e08440c2823b049202f47c78f9b20e658d45068f970d5a11b420d8f9d04ca36ba506c5b7096218d42cf86a721b51106799910d1f160efc0b391c50ec63e7415081c70882034404980a11f1e1a641328a0c88830efc3b182a112123b0475f8a150cfe110426e809120ee3e7a50ac3bf0ec60a7c50a85cd1f3d285e3e387c30741285605e8504941b51548578228929b0d442cf44cf903e106c850894d099d1fa644488870fd220ea505c7cb21d928265c3827f1809281e20c849693fb0ddca8443f187e24c44ae449f9a63e4b924f9c4e324f127c6a68801693cb27dc502827f13c90f9620f83e493c30c5c1af82c12c7d277e04d80e1094a587a4e1c75527a9269e1bb8c6a838715440e149599952363a4a9c02f25f9125e01a849691430284b39489f90ea47aa416c87f2365208e01a9630903f1814a5147a381f64bda3d0c5a312a516be28a85ae89f3183427c479f8f8659d23c7c0db2ab91dd610a93f68c1318248744739807248fa390c1ff29111c5e3ba87a28df721948c6451b87b2146a37cd4cf002d1ab62cc928c8d5300e4b3745f3848a52e22f7c24b14a102960528fd48bd33e4400b457fa6d215fa2f0c6ab2ad9157628891d28a3f4e4428f43b1861e0ec225ec4bd113d01ae2ae806a8b83158c8bd45af8a8e53e228dc51b002d14d62af91f68a53020c9d54313ac2e0c4a27cc03507cd13ce100946289d716f40b88b73199513a60aa85a506b657ba273c81f1d01130609c8072892f18349ee819c892b00fc1fc8489206a4c7222ec253012a51ba1e7c5dd2b050d9625d8bfc82b30a1485a81b282670dd495341238d322112013c38b0f3d005e0998027002e0604091413382660564561817f13ed05660998a9b0266009c00b8b7302f605fc01384e72d12207400b87d302b2293c4f094df017a2b94a998a1882b3139c40b968902b10d1e40b95b282b3009c00b813316e60f3a099c02700f6005a091c15902fa2802013c123004e2a6a091c1711461009e518816f1462048c54581330b76530400b87d329aa15b4013834702da282a1a3c5bb2982005c54b87b1068e16941b292a302da27e21a3c5ef0be617a42f08ad5254a29ea099d68708ba04cc1a3816d14110d1e1a392d710061252099c01708ba17cc3e985e12d0e1e842de8027110a2afc5638789026629b224ac0170f1216943d885610b864a1489b8969074e1aa222ec027155904ce54b85ef0bd21c04390902e81031c041ba8846804f207496b4017802e11745184017802e2a3c0c08080802f0204091801702fe27ca00bc133154602040138a97002e1c8c24a8aac802f16d4a5a83d5002e007c37d91f5144e2bfc27686f92cc22b9456b8a55011a12e40368a0b09f24a74a568f5082670ddc0408aa3004e540408a8123152e04cc4f9967d141220143cf89e4826705fc04040278102009c099449581022a8c2f785e9068b1f0c436871b232504ce0bf89f0804f299c00f85e9038a009422e80d906de0e9455180810aea16d40918a970bde17cc01380c5068a0afc1cd82371eca3d6c7af82c5035e09947b38a531ee60cb439087c302650d1654b80c506de0e94040968b003e17a40e2802508ba03640408a970bde1c841d083451ee63d6c7c6825904ca06bcb448aff1ec23d7c52a828f0d5902060408a9a88bb0204b4d44598ac659a48b09342810327b40b6808085af12ec2d185290a62170496a9134810327b42748aa305ae020422c8a71152e2b84261812315761bdc279845d15ca03143e195a1260e2abc1b1849688b32a8c27489ed05ae02040918a970b4612ec24a84590b8a25944a192ab14d1116655184e913da0b5c24a8459010222843e18a9709761174ad0930706c6130453e8ab5018a1bdc24bc497274513062d19312892b116454b84bb0b4602040918abd22762b142e28965212a117453b95a1018a584c6e54459952e12ec040845915fe13cc53b4459952e020422c84bb0b4617144b28943255612547148a7e892b12ec2d185c512ca250c9558a6c88b317bc2f48717152e12ec2d1808108b217144b28943255629fa22cc5f30bc2) (ReplayFast.packedGroup 6 0x42242cf8bb529ce57ac23083f30c8e17dc94f8249048a188a4aac34f12a9288629c8817134242245da952c943716dc2a184a70b3d0bbe2db82ef0b3212b2506c167077e0e84093831312120e7c0058a0d0f1e0d3c17580e92a3216dc0a7853901362ed4a7380bf049209143b3821d054128360b383bf07420c4c4e4812701d2282eaae814e9393049c0b380e90a7e255617d87cd813657aa189c167077e0e841cf80e905b60b8c1728313030a052c19082990cdb02f4a8c809b25f203441ac805f0b2d17d640b89a1066343ec1ac4313877e03a40b385cf0a7a49bc1cf83a105b60c04a8c890904f20d8c189829f017a4be41ac83b71006167448e84ad22b21bbc42283311c550c4e1df80e902ce05ec2e7853d0a7249bc0058313121117ae1db912710890c4e1cf83a105b60c042db827906c60cdc147908d06261d9c3778ba306632e9c90e87cc86271d24256859d06b1002e07481671212002c3a787630ec20cc4a8c83bf0eb2283494e89b107e649bc0bd866d06c603044aa85f50626316470c8cc11bda2c6482d4313866e3e041898ba28663059c0748909077e002c3ac87630ec21d3c506866d2a3206145108463094e55544e4937b02ce0efc00587610e9e28842ce8a2301d224243ac87630cda2834231955501a2016c4e4895508a60cc42f58a0b1436169c5128c3d25ce259c4a0847107ba2e5a512ccc32b5e3882198c185074222448c983310a7e053a511c39b2b260e7a510c90900161d3c3b180e902ce596250dce171c3201ec6604a0d88be59622fac16701d224241df800b0eb21d8c3b0866d0a3618443d287a90bea54541cf85eb07412726a8c85b70a1e4a740c294ff236e15ecb2487172a3919b64d0839f14321bea2f5c00b0e9e1d843b18759221a0efc48480e902ce19b43308a1724de17ac0c293890fda049c17d49558a3619ec33286710f4a17ac1cd839f2b261674a828023096117ae28d872701a212c400e84610bd51c9e01180a10146114435885eba73617dc27383a089d7006c01080d08457089c23180d0844f016c02f893d0881002e1df80e905420844109890902ce13ac29c85470a8616642cd814f030a002c1cd8227073d002e0b383bf01d213ac29c82a10422084c2a3814f030a16642a185451212002c1d0822b095a17348c9400b89d6166c1df80e9053e08ec1ac81672a32026c068801d0a720a8410882130a8e053c0c28249017a143c005890904f20e542f586690cea19fc95c8b53238a49dc9c487271732143c4aa89c91e4e11b478d49c98a72151c0a7850f10523ae47528efd1e32146409c841b18ed255670d83dd1bfd1c9e29c8547029e3c4c75a8ef91e2a3a8c414813918c117ae289850f0bd6418430887a68bd706142de850f0a72220c84585cf2c7613745d189c92b5e554478b44eb877e03a4150829f02ce546427581850e4e17ac1cf83a1111202f493494ff0a0a39ac8c78a0b12aa30f4aa590288e4f0efc07482a102ce061497d90168bd7059c1df80e909d606141508211042617ac839805b202d17ae1df80e9053e1c9c40e85eb04760d62505ccbd1c16381405d8e0892ab387c6fc8e171c4257cc71145eb8e4e20741df80e9053e02f427589090b6e539c07483bf053e02f428281672a3206141ca881d0bd6558c150821104264b7c48485b7095a118c06882490242006c0a7853f232657e487b90608fe3168c2e18b9d12ca1e8484a8bab1666584c5e647278e4e059c07483bf0542084427581850426467c3c0839b2b02155450c89090182026c14f80bd0a0a0924258859d10b257e441d877f0fe22fc459a807b17e91fc63f885a30b862e744b287a1212a2ef4599904d17991fc660395af19d233d44aa8cf88e4f0efc074829f121216dc42a80bd29cd13ae1df80e902ce242404d87f10b9213ac1cf893d09522832275c7f10ae615ac2ba85cb0b9214fc0b380e9013605ec2de83bf053e1924484827906c602f450682490b3a12a441c91930b5e2e8c4e4872709d656bc4028cc8939316bc5d18e0d1bd2272465e47f182ce03a404d80d100b6017c00f801d02f616f41df82a1053e192448485b704f20d8c2a993b3142e286405e823b08820e8417787cb06b241ec401859d102e19dc5068587096e16bc5d187271b0238348f78e068e4f05ec9e684eb2b5e484c1888cb88b5f315460d8b7318bd11062db8553109e41b424f85ce844f089c115d1c510a2173a113c4ad0b9a564a005c227121203a40b3800b2cb21104115400b8882002c19c8227077e03a414f89090b6e059c251809b017a034402d872688830efc0b3800b06720e6c07482a1042244342d7400b94360efc07482a10426071c886800b08823b1c7698a211d41110600586ef044e286c22083bf01d20a84103821104260a7c88689090b6e059c04d80d10962003c00e801f0086017c02d80bd0b3e49240e38f830e4e0d3c40e882107420b0417d8a0b033217e446788d511b6429c45a87f1287a3ce23f8ca231f461a643f84a238c5e544a393c39b073e1f3c83684310b921412005c3bf01d20a84109800b1d423d2c115c0e902ce4714113890901362832005c227077e03a414f890902ce026c124800b1e061c9c806400b888200b41df80e90542071cb1188d5116a233c85381670136089c50d8211121208ac005947d1da63f34393d1c51419)) (q (ReplayFast.packedGroup 6 0x59ca8c81150ea617342db8a1b095a1664122929e822b091414f40a381d2059ca8c817b2566008c2e585cd072a007c00583bf12120d8c060887f142e49dc150832320de1ff43bf82ef022a153c17690550142028c1ac84ad10061bbc5d28b990b562e9c42289cd13a6450c897882b02c21ae466242ef872a24242db84a314360bbc2a991b50bb6177438c44a382ce03a44aa432185ca0e54011816701d20efc0c28321110a15f419284a285df24240b38a1b08820bbc17d44a3824e03a40b38a0a8643059c0748023064221d4012432185ca059c1df80e9030a049c1ca802305422224190857d14150b96011816701d213ac1df8909073e2864428884d0946061409382e50df60a7c15085050642110417d909f049220ea172c4a301d230240b383bf01d209e41b180c105ca128e0118167077e0e7c42688511432002c0749519121221c449e85cd02f60a7c1508441256628842db82e301360344258805f2405110607495eb01460c4e50d84ac85cb2ce45e98bc306b653b2012cbf1167256bc603402382ce0efc01183a101d20c4c8e2839b2326151440e8909093e16dc2cf40238046059c07490168047009448485b70626127c0118167077e002c07491c51446138c14f82a10b3e15142a385c900ba014c336824502970b6c10e402382ce0efc0748313238a009451180230fa6242424f85b7044e052c8c785f521262682113c50f0b3d052e0b3802305ca008c18980250fa6242424f85b70b3e1e94796402592120c4c24f816701d20efc01282990542138c26f8185044e0e540a5422782ce0efc07489090626009415084e3030a049c2cd84a3238a007c00585b7073e286440d8819028653ec113939b0f9a191a113c185024e13ac2ed90bf1fe900960b380e909d6089c10181ef004a14fc2a082fb069e1dea012c227031e002c0b380e90626471448484a30376166c00f83bf004a0e7c092918b030a0684a9f4025844e080c0c7800b02ce03a418991c51212128c0dd801f077e11440d0829f09c606140938440803f007c01280d08883282c0c242e5a55a01ec6ca422792120c4c251800b044e1104172821d05e20bcc2cb4441844e002c0b380e906260efc2e4818506421f3410e42278626059c0749519077e242402982270292059c0748909077e54641898053044e049c3d18a0a844f061426e80888047242418984a302ce03a48e284b7001654641df8363018213644a48859232645d42cd839b0ae2138c0bd84dd0b921104113829f05420b9417880d1011206ec10e8023199915c62cd8279030a482c092857114522f5c60389c912ca42548268bc6945333646718cfb1a020d6c6ed89c8929313644848313093e16dc2a2894893933ab49738e9090a715648e044d9877e03a40b384d910a6285c59e485382ce0efc1cf83a112120c4c24f800b0b6e03a442989c9030a138c2e4829f0542167c2a3866d05d60b6c3c78a21848a08724e4c4d902ce0efc1d0800b2416059c663485389b2059c1df83a1073e242418984a301d2002c2db859b069e214c09381431392165a429c3a1030a172417287ff167913660b383bf073e0e844848313093e128c07491c5001654642db84d90a1e25342cf8817069e214c0c284e30ad6137414f82a103760b9451087ff0aa6535409882f101a2022401192a10439288650b8ba285cb0b8c172859690a7049c2b8859705ca282a393cb9d180e305481c8db712c913664298167077e0e8407489090626138c0c281270016482c1cf875f1342546426f84d907e6127c25191c50b6e052c14c81bb064228848cd958101a2081401287a50c461c9a0a5c167077e0e84093839f121216dc074828f112e052c0a78a218a7214fc4aa859e8297059c1df83a1024e0e7c07482db05ca052c336485382ce0efc1d0839f0626002c074829f0542214c0c285c901361e3c12295eb01a2087402d82db05ca19b2429c167077e0e7c07483a10626002c0bd920b10a614140ad8e2090a70efc074926905410c4e1df80e906262e523d5d5af1cd11c5666e8cdf25123392254ce631cce01ec66d43318e2a4c12189c00b077e24240748167062612a4aca818506624c142bd8715a28e118caaa433182ce03a41df800b062612a438a84eb2a322424510854d14321f3c42994f5141a1eac2fa846308c253fcb1a80d115121e94198829f0542068451586228663059c074831314420efc50c84eb29ea002c254885306621d9a513ca270b4e4692513c4c5180d28860b380e9062612a4484885910af1674b2c4715942e49bc8c9818524160e6a254c31300160efc48480e902ce1c4442b82a11442061428d84a9065a0b4a28dc57b010a451a254c167077e03a4510818512120c4c388829f2a3212a405e94fe89530efc074890906261c4414f80bd0626289c1ca83bf01d22424388829f02ce28840c282a10e26215438a84a90a36002ca8c85b72c6a28a2515d0fb1fc60aec1ac4a29a932167c8d18b65034217d41ac87a521f6188a513c167077e03a4510818512120c4c38882a110ae215425495190b6e0e6c8cf832129f6157604d855d0b3d28965ee84c917c52886484831310aa12a42db85cf0a72167a506c54d10ae12b2189c0e902ce146c00583bf12120e7c1d08313141a061494e926f0b9e15cc2a0853f29f614f429c95190b6e28843d284e712aa) (q (ReplayFast.packedGroup 6 0x1d942118eda86631bbc76980a31d86166c2898515107e08ac1988ed506ae0e9c17682bf1dca0b04253835d08a63b746d181e30c4e1bcc68581f90945129e0518ec30b32150c25a84ad221a1d9476e860103c6066c46a890b062e1f4c2e6888886631bbc2cc854306623b940518ec306ba3b740f1862708a6360c37984a303f2341a251c1e308831804287844088a70d7476e862703c618040518ec30a1e1c0437a83f303f2110674f802d24b623644b186570cb21f5c208841f1dc63b5c01f92f287e7078c69c8d0505262d421aec0a31d8618ec0fd876128c63a7c0f08d111a290cc600584b485db3b541d383010a8a151c76782f906760b0c71742e58eba3b92046c0370a8614e4046808701e6111a154c411083e108c76b91c71db50a9e01681db0332235c45480a31d864dfc6958ee1285e3aaa0e5c5990a86173427e955f0a09045676e83010a8a14e477187fd0fae349a065c1f928bd028e28782e5054e028c00582a901960b1476785130582145415f8ed30672235448c81ca8147028c07782a901960b1476785130582145415f8ed30672235448c811503973b341d6835c822b028c0e582a905da3b5c01a8eab28ba3b841538ed3022a3b7477282132205028e755804d1d3e028c75740cb81963b4a190c1670f1d032e15482ed1dae00d446a890b119e236c15381cb06420c5475780cb02723a7c07781431d560134a2e923d03623b8476e82571d9a0efc3a7821305410c8615482ed1dae00d446788db054e072c2cd85990a860e941d68ecd1dca002c755804d28ba48f47708edd0e9e2144863871d0d3e12bc2e687e885df012403842ed91b2258c46b88a90396143c01f82ef1db60bb476e9411294a3a7c208802d00920c4e2608eae85df00fc2879249090a3b7496583f30c5a3b8c20887d70cb50bb628783f91dbe00fc31687310cb2195c20887d725e63b8a154c2a90a1e0b92153c50f054e0b9630686071dae0fe476f42a7854e237446882a9a78a00c475742a79daa0b1c0e5850f054e23dc46782a9247a06dc76e85d1278a00d40168ed728223a7a154c1cb0a1e000402493c524b63a7c3068edd28223b5a153ced31daa0b1c2a283010a8e06b417e81cb0b36144c28a8357057e3b3c19d82a705520024ae04115822a08ae1e58ee4822b06b4180859b0a2614542a28547022a002c1ab82fd1daa0afc1d382c71d9e0cec7174115822a3aba0a1c0370a22145404d95f4822b00c40e58199119e236c28985151d56013491e82c1058a0aec76740cb860215142a38195032253ec7678ec3058a2a0a051c1cd005a04e4a4093c4810b11b426740238c5e50fca7e87068017008c48483bf01d2028c00584d50ea60452005c9090146002c0b380e9077e02140c2878f2a2d021648480a3080a008c005816701d254642db83bf02f615ec065849f0eca420c1728085089a050c87085972196589c30e90ff1076222a0a1ca1720ed032e2bd851b22060cc2051c02302ce03a448485b7077e032c05185bd030a050c50b857d04560b9417782ed0b2e12acb2c42ed81d2008c06580a30b7a0bbc0b383bf121216dc0c28143142e15f411595190b3e150c176839f07420c4c88194990ab90bbe3b2850485db2144435953685cb151c093958b074108ae2db85992215050e0b380e92a32032c1df80a30b7a0614a7f8023121209e41b180c102860e7c44488850eca1d743a98817062620ec231877f045601ec2b080bf051e2e7481c896912e225cc49382e52b5a12a432a8c9085cb0edc1878c8c845716f45eb87271679050e0b380e92a32032c1df80a30b7a0614a7f8023121216dc13c83630182213c428884d02861d9437d83130b32114c23184a701a2016c2a98555045602fc14782ed072a0b9433785c312ca2f5c6098b3d0a5a2f1a172c07b2af20b92176c2ed00f60b9417783b7124a45f495495e5166a131467542ef861e0c1c64742ed8b7a19bc5fa85c30fe2259c5ce8be7182620a44a08a2684570d8c115807b05ca0ed4492917d2bca40e467b42e580f616f438a84a8845719bc2e18971124e0ed45eb414380462134428884f02ce0efc07480cb014616f40c2800b121216dc14f82a10a0a1104189859908c6129c0a195551441032e011816701d224241df80cb04560b9408a884d1bc50b961cf88890a3e2212115c90908be008c1df80e902ce135c08a87532cb1032e1df80e9019613b408a40cb82ce0efc01180e9019608ac1cf40cb82ce0efc0748185142e0b941928ffb024e25540b383bf01d20614484845f004654642db80cb0aba440a065c3bf01d22424065811485cb059c1df80e900460e84115c86b022b02f414f40a3804624242db83bf01d2059c05183a1109e21444268a1b022a06141158e2110d615f428284ad0b32118c884422b82ce0efc07480a3074204540a5cbf12b5e330a08ac9090046213450d885101d2059c2e684ad0b3208aa051c2e50642028c07481672a3205ec9598023072a002c1df811505da0a8444188172a32026c97c95eb02960d62176c2e50642028c011816701d2546443d82ed29de1e92176c32100461d4c3ae811505ca172c2e6800b02ce03a4a8c890905da53bc1f942ed89ce007c2db86232cb216642318461094e034400e805b209d045619080230b9a059c07483bf121204543a988570642008c0748909077e) (ReplayFast.packedGroup 6 0x28c76882a7062e3a7c016835d04223b7414d903111b2258c19880a31da2061c1ae81f71d86084476e83171d3e065c305802d054e40c446b88a900920b9414f8071084612c21aec2a71a090cc6391835c862f0a9c0c380a31da2083c68242a7854e3b9417281970efe061c2cd81c728f620ea153c197054e3b7c6af88291da50a9e0518ed1030e0b9477283171dba1d7444586e90fa60cc423382a71dae065c1af893111ae4f84757435fa1aa3aba153cee5030e1d7419886e9054e028c76882e50536065c305861909061b9476d869f1dc21cac32b92eb12fd0a6e31686271d863b840fb875305350cc61728187038e0a6a18bc7f32bf10c4e20f895285cb061c115c0a3078a3b420cbc197030e0b9477180a31da2065c287822b1dc90afe08085ce84571fac41990c2839714e43ae93808333144c28786110fda1e9a0cbcee3030e028c7688ee5078e1fac76f86070a26143c3d386110c3a598c76e81971dae00d476e818701463b4477283c71a9e150c29c8d052062083c0fb88cf11ae236474f844d1d86236c49888a912c6107c31689770092544c8b68d6500e6116432c419781463b440e381e5066e051c74f41879d9a028c768859b0a26143c28a8ed31dca065c76e860103be34142018d4f033623544d481870fa60c8c3f582bb1dc63b3c1ac878d06b635320c3ced30a1e028c76881971dba077c68284031a9e0ea476a8ee50b36061c770885103323b8c0e5883b2cc61d1444441cb9dca357c44188290e8a3b7a0ccced31dca143c0518ed1032e3b740ef8d050806353c1d48ed5030e3b844288601033623644b1889d0f4a1dfc770850f1da234142018ee5104a20ccb318edf11121ccc35e86c30ea2174c3488edb0cb2195c21084c5237e35d20c3c1971dba077c3008ed30a1e028c7688d050806353c1d4819b11b2258c44e88cf030e1cb4313937f0cae15943138ee50b36143c6ab8a5d1ab6066477187890f061f546af966312be20ec43286d71ab21a5c6b08d53098a3cea0ccc50f0f4a209441989871dbd065e7698ee501463b44289850f0fe6065c76181c91a0a08542018e9f1a9e00b41d48ed503323b8412c960511ba234481890e70bf21e9c77141998e962144b318888832f3b4c0518ed10b3607fc68281dd1d3e51c417082dd1daa0d5c767833b1a99028e0cb80a31d860644769822b1d9a0eb40ed81cb0c76066446a88d1121623c414182bf1d56097c12d8ee11daa0c541268312862b144c288860f26710c4e6a782ed87863b9215fc63b1da63b341d690dd217e0b04100831507823a7a0ccc22b1d9a076c0cc819b054e181c76f41cb84563b340ed8ed3075a3b74300819b11a223c40e58edf0e660a22153c50f006a0afa0e5c50f07f20a9c74f8edd1dae028c7618191028603bc75782ed0822106476d848703963b92176c22b1d9a076c300819b11ae24c40518ec30322144c288937f0c123b84771864126750a9e76e822b1d9a0c040cb850f00ce0884153841f057f0fe476b422b84560afc0518ec306623b84a298e9f03c200b43208ed30b361664287854305da0e9c76a8ee500161d4c42884af0e3204042e6868d0d3e375c44388891dbe0664412883b0c0e236444e86c108ce4b2c8e642ed81463b0c1988ee128a63a7c32081910602144c28885430a8a14e4176869f0bee183c30b86191dba3b8c3fe8ed7089a1f5c20f8e6685db0afc0518ec306623b84a298e9f03c200b476985990a863b7c0cc88d511ae242c48c88a9235e3b943a98dd71dba114c22087311db6277c755804505da194418942ed86be0ce42898515062e278416090d305d911060518ec306623b84a298e9f005a07840cc88d9113a181c22085d30d79114e2a18599057e3b4c8d780a31d860cc477094531d3e078477287531bae3b74016819911b2227446b89311dbe143c29c88291dc6114c220942108ce4b2c76b844d083e3992229c50f0e621ae476d916d1dae121496542bf857e3b921f9c7490d3e1c6a15fc0a31d860cc477094531d3e07840168ed30b36144c28a87530e3a214476a8357074e066446a890b07960bb415f82c1062a0f0609c8eae8663028c76185990a861bbc19881571dca08ac1e083f3221a42fc76e862503c6114c76d84ad0e560354072844088a703b484143f384563b940518ec307e63b743b080f51bad0fce2a185990dde12d475583c104563b94229908305423b6c391848f07e5114e31381e301f60404220872b1db50f061158ee50dde028c76183010b32150c0e381f903f63b7431384410e461cac3928edb1dbe0f0425a84528783166c2a28539001617344308889110e20cc3fe43319dca150c2cc86ef078212d4198859b0a8a128c00588608947150c2cc84b50796002c769859b1daa0d5c1d38e49094e0de46d643c18662128c77284ab1d3e07841e08d3b1a2e1bfc37b8d3f08821d8476e43c189563a7c0f084a31dca1bbc0518ec30b36151443083c1099e3b743b0948b2576322c64a86f71931133e2558e9f03c2128c31384410e461cac15084b182023b6a255c33109463b9437780a31d86166c02b946328c218ec76e81e309564aec64644ab9a76345c37b8d3f0eca3b6c2478d051d560a4c2df44a39dca028c76181fb1dba071c0fc862708821c8c39587251db63b7c229c5430a72173408085010a06120c226435d8cb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa8207ec08501463b44058c147246100ee0518ed1010a051c01d8eab006203ac76e8ecd03be00dc0778183119e236c0468ec303fa5252046c62d248100ee01880eb1dba180404280a31da2150c29c805301b600ec0a380b11d9a077c0c188d912c600dc0a1808d2566064420893e91d86510c1d381131dc21c8c15393d48163028c7688085028e036c02980eb0a72083c1e29415011e034c84782a08077028c768808501623b8c02980310a1e00ec97984110f4603ac76e8601010a028c7688ecd03be060c46c817512c63b0ca2181fd06bd02c6080803101d63b7430090f111ae24c4042810501623b5c304841901fa3b6a058c085030e144428a81751d86064402b80b0820b040407d8084820300c40758edd0c0243c446788db010a028c76881051dae04647618175041e04020bac0eb1dba18b40e78085007623644b188cf11b6143c76692411d5605d41fb84110872044c39b8eda82eb178c0a1410181d63b7431681cf02023aac026943f248206d47708ecd04da3b548818ee48203021401d80a302023b4208cc0850076028c76881fd00ae4bba089c601039e18b432c4105806203ac76e860121e2235c49888d5116a233c46d808501463b4428985150a3218242088113038e07f476181110012041491e8ecf05820aea075c08501463b44287821528223b5c01a860d01d63abc0cc8ee30a3243c446b8931113618242088113811e04d40894101828e4d32075c0ef010b16642a185391d3e04640808edb010a03ac30786131dbe122c76b844908da106c5ee40eb82323a7c0ba81cd1d8618ec0c88085020203ac76680a31da2084429c822b03960a6c34187ed2332522a115c7590e9e2d4a0bac08502023b6c74f822b1d5601142a18599095e03ac76680a31da204641088175005a060c5a88b5511ae12fcac240859d3e08ac7558045005a0214208825d28fe060a12ec1190a72150c08080850892184c0c380eb1d9a0a4c2cc822b095e028c76882111d3e166c289850f0a8a073414d8ec30c761c84a2c81c110b6003c38e90cb0d9e1ac2042c18701d63b3414981011db63a7c1158eab008a150c2cc84af01463b4408c8211005a166c2a286890fe6097476b841b2662073476187212342216c307871d1dbe0214770425d81463b4408c80eb1d9a084434487ed1dc6182c1158eab1d3e00b430991a11fa23b0c31a81cd28ba3b82115c0eb1d9a03a474f811901d63b348868ec3039a08ac016818311b2227446b893102023b6c0518ed10422166c2cc85130a22143c2a182a10eb21d3c76f8ee1095a1ac4303881f281255f43318ed708ce4392115c0eb04563b32080c0eb1d9a028c76883c5023203ac766876301463b4410882a101d6040476641cb81d63b340518ed121f2046676e80a31da23a7c01680eb1d9a18040f2818311ae22a446c8963032e046476d8071008a01247558ec31dca03b40fb83c7210504662118071008a01247558ec303ee42fca1786251dc21cac32c40eb9d3e00b40518ed103ba060c46788d911a2236c4b188f101d63b6c08c8ee10e5e0b941438ec304ba3b543908edd0c02108ca2141199d3e03ac76d802d03ba060c46888f111b2258c46b894f1152028c7688e9d0a0e0a0c76e86010e6e108c0e586590cba0a24695807100ea158c316862b0c523aac08c8ec312ae4bb44d788b912ca0b743ee93e72b9a40e44d58ece85073a7c0758edb005a07740c188d71152143c31a8283062a064400a8ec3009201c4208841b294a3b5a141ce9f01d63b6c01681dd0306235c49881870a1e150c29c8edf103e3b5c309803f07ee02f498b40eb9d3e00b40ee818311a223c446b88a9119e236c1548411032e3b7415f80eb1d560114037828306ba3b0a141c1351dba028c768825703620a0c16083a51dca1fcc19940eb9d3e0aa40cb8edd057e1d342088175094a03ac28142bf9d3e0aa40cb8edd08220cc477042a99d3e0774016818311ae22a46958eab02ea038415f8edd074e0aa4177c74d27a90aa676e8e9f005a07740c188cf11b6028c7688ee105ca0aa215fc1dd005a060c46b88a91a563aac46c89630c02510c77089df05de3b0a0bac175057e3a7a1d3c467090a125c76b435fa85e3b8215fcecd054e0afa1aec74d01463b440ff86890fe63b92198c02d03ba060c46888f1119e236c0518ed105ca3b0c0ff863b062e3b7c394828704be42fc75543178c1e1d5c34242e584b2581215fc02d03ba060c46c896311ae253c45485bd1d3a141c2878edb03963b7415f841108363b5c01f94a4857f028c768802d03ba060c46b88a91a5601c4755804905533b0c0ff8be08397077401686010e6e108c69586590cba1344038807509a6189c31586290ad2115408c8537128a12620bace9f005a061c0518ed103960f140ba81c7042207dc0c18edd1d8623644b182a71db64c041248ede854f173477241cb805a1c8c0e58edf0c0e0a9c76e81e5030623644b18ee50ea61d947708edb0c4e511a153c5390ec21d8c2e7417582ea0a820c1c0a31da240c430586011dc6066476e41758a720afc2e68e9f01463b442cc85431db6060c0ba80e91d5612bc14d82a71dba4f2c2118d351a1a031464942a78fe60cda14dce9f01463b442a1853903ca073476e8ec30fe61a2431d911d0891061eb318186832f143c15441879dca0b940cb860b030e) (ReplayFast.packedGroup 6 0x3ff41d58fee8def0a3c37b44418f9e20741ca84408ec31f3c1cc94b08ebb45d436691bc8beb17d41264529aad209321fdc3fb0a510cc61ec8330803b4514ae64015803a064400a818f20de086414b80888ea7503c3cc88348e2b179c38a4727a3164b8a181c3031a451c8689c859b27651c562f6871a8dff03144a546fb89921cf2154c27f0d720aa237bc6d50ce21dc2379c30723611b964df8b6c8dc309fc25e46d78f861b3ea0794a68d5318d43ff435d86ba53aa1e5c3cb1fbe0efc7fe43cb87860f2a301c36b06b6180a34bc15507064652348c57d064a1ff40a7965705f91a3619287c724d90f2e1e58fdc8d131b849da4683a2b63ab2337d12d2b1112d625a80168cdb1ed4185952a8cc30dc42b183b30cc2452a331c38b0dea31f2330c5832c35196e1cb881d0a9e15342a190f302d10c9e40e8326893319ec24c43278b760e5c958832720c9180e4028f350b4a158c4e095cd235625944b387b70f7645648a1884516da180c34787868cab4554182921c89a7134c614464f814a2532305c2f105e64322304c2e905ce432227cd62909f117d601e81a883cb3d347cf81e52015179600b85b72975178e024862d27b1173640b83588b970f5c1ec84ad002d169e10590a88ae3169c42945658eda18d43b8455d90261e5c41b4541936e4d1a285c5410a1632bc1c08cfe8aab185430d895a89e315f4b2a913109e249b22a0c50b19ad147e34f8743220d146e33091308a23055490092d08a0f536c882450396ae2d3c35c8b5a86a70d4c87a835689db344c64b838b1a7913ae5ab84c9169d04ae095924e89bf1f0c42d44d9a2760cd20cccc9b03323422269cc2b07ba30b2268c59d10aa12d2267c5a51c6a132497f44c19022218c41c44b1a2b245f493344ab995225642558379070a3352255cbb1199d0c9e2a28326894f539c0b444a382aa0da44e583b28933220499082952ca61ffa245c32925b61fe2241c397266d039e02984a501ce0282229c72528cd034e392929681430284069444190c21d4c42d44218c02079481844038bb617921fbc0df0b7d0f1e0c991330ef90f062b78552875b073499843a983ea50ba1d3c25310021172095c819103a1f3c095962f0c82070400d813123090d7e31690d886bb206440d916b15010cee35c8e70857b15bc15e433187ae005c2f4801f0e2212d215ec2bd0f3a1fda18ac7a520250bb60aa95fa85874cd482e42bfa0e220aa15ec6130c2245fa009c01301150aa68ec882e854f0d9c1b68dc085370dcc1b38cb68513575c5bb428382ca0e6a12ec7c30aea4c3c30887fe845733641b38cb083974bb47db41b791be187c92341b384c609ac7da41ab86ce3ff20d2c80f06d60ecc8a689a31249066668b83891915045612c8114832f097c14341879d723c9c28c8f12830720a479241758a323c42046c1d501190566289851126b504e60f994628233059c1cf41158c5e06ca037c1b1060a01ba082c2552889040601c820925dd03f6498898f1306508432c40a38c9e1962042c0e3269900ee769859b0a261454051835706b20aec16082eb05b60e3476180851d9a3b441d681d100763aec0c789991dbe03f492281431dba3aac399862d04ae056207ec0851d9a3b441d68e9f01d63abc09c8c5081d7151c29c814e81473b4c0428ecd0a2614542a28547057a3b3c0518ed507520cec07580fd1da20be41618dc081fb3a7c01d8ebb007a0214766850f02323b7408081eb032e34b42018e408147144c28a82bd01463b3c769803b1d7615142a3803d01d63a7c08a8ed105f603f40fa81a881fb021476683ad00763aec01e810501f9045601d8ebb13323b7c01e82c1010a3b3408c82e11dba3b0c0f587330bf6065c024862d286648f2051c5130a2a0af476780eb1d3e00ec75d89991dbe00f476980851d9a166c28781151da2046476e810103d61ccc0cb8dfb1baa028c082835b1dca37fc43a93b11075046610581a8822b03ac74f803b1d7600f40428ecd03ce04540d480a2822b3b4c0428ecd075a03ac01d8ebb020a07d476182c505da370a082ce9f010a3b3401d8ebb13323b7c2cd8edd0e66065c0808de71bf635449e781a1236a37fc4148ee28203143c2a18539089a113c242804081d702147668ed300763aec4cc8edf007a063c92281431dba3aac39980eb1da20eb40f480fd03e63b0c3168257058a056207ec0851d9a3b740f4803b1d76361408a40eb9dbe3b4c01d8ebb0b36143c10486a911be3b8c41d8eaf1dae20a428c8e1a81473b74033803b1d76150c29c88df1dae113420f8d1e810b00ec75d824500763aec05181a5010a3a7c01d8ebb01463abc01581c703de080c1038ec31da23b74024862d01d63b5c20f84c11146236c0db82c1058a06ac76740eb807641e475d40a39dc600ec75d80a31da2080c07590a91db903ae757803b1d76028c7688203213a3b5c28c80eb0a1e05dc5ce40eb8a8614e40428649089a3a7c28780f51631028e0428e9f1d5e00ac01d8ebb0a1e151c29c83010272053c05181c703de081c7618edd009218b42fe87d711f63b5c45b841127ad028e0428e9f027200ec75d850f213a3b5c28c8c2d03ae07b4761932d1db9021601d8ebb27ea00ec1228eba80773abc01880eb1dba180404280a31da2051c01d820f01f60f14047841101fa3b0c0e7862d030623644b186590e46)) (q (ReplayFast.packedGroup 6 0x564c42d92cd06c60ec4657828d192d1f966208b73188d18fe2858b39180a2c6c6058bc3290e23344ea9359170d15dead78e871c9e26ec63d41cb849e094c12a81ca88d31abc2cf412582f604940bc8a1a824b05e415488110fca15dc2e788391e0e21c4ac981250c7e11a2438c4ab13251f960bc82a90fca15f497291e90f8620447838f0b107220dca078793259a467c1cd94e50aa63fec31f90428fcb1f940bb884b980e56bc5f847e582ee2ce2154c7e502f20aa23f2c2a90fca05ec66147e58fca0aa40bd817717e22dcc515900f180e15f436b47e5855205ec50d44698d3e268a154c46905521b960c0865f82fa2ce2234c2a908d2197a367c6e91446403a234c18102fa30240be8c0502fa2f0c0be8f0517e22dcc2d586b9278e403c4df8a35180e1f0ca53940f0c321f948008469200d0cee71c837b06160f0a154c2a906761b3c0bf8cfd19ae33e451989c7124e569465742a986761b3c32f817f10961b946348c8719060da440585ab0552310a372ce1f022e1b9472e815510e11b965b986b9201e1b9472d87c3294e185c30c940f200253742bc89c9aab6395a425ce4f18f605541b481171392232a372ce35271645e219dc6cf02fe39d419d900f01661ba2367c65f030a1b944258cc50d9e2cbc1b38b288d9f2cd40c286cf167d293630095108d9f1ae480786cf147a247c8a18e35165d28f61d98b3d06222c12425c84b16e628f46078a4d06d2366a526cddf163a045c8ed91792c1e0c04462914323be252c3bf857523f128f64258a3d1b3e2f240aa8b21022e576c4654a3d8d72403c3678a3d06d2367251ecbc71c6a26fc4e39095124e521caf4484b97e6212c5fb8bbf162a045cb07827f17011b965988185179e2dcc5ea86e51b560d8c35c900f147a36a47224a3d8aea28f2523d09109fe401a51ec7c3281e4efa372cbd90d72403c3728e450d9f1f0c2ba86ce8dcb4f1c4df9095290e2c4232fc65f02fe1b9451c8a47149228f2525c36b165d29261bb9474948f28e4522cb3117b628fe1c18bba947716ac5b64a21811e3d345108b109213242451d8a3d965e0dac5a04a3b9442307a484ca3b1a6239341bb806d121128ee5108c750706319a518ca311cda0da47284a39873e3ff251bcbf507ba2f9a518c3770706390a39ccf4d1f3e1ce47db46e58302197e50d8a3102fa1acc3728bc31816302459c865f17e11b9674b8e831cb233e474a85ab1c5a1b92519ccfd278e33b2518ca1b201e05f45154a2d9fde3e7ca9181e128a63d32515cc0917e21ae46024a239446357a19dc33b1cd128a65b98c84944735c435c8d6894370e7c51144fb8f62201427d465fa78e38b44df43c387860ef450d43c39fde0f0c7f443898712197a513d54b2025288e2858ffc94432d2c0368bcc94370f247fe495588a225524dac9cf120626d250cc8812cbd284e33d93968f971f2c15990d694170a4444083cc93c349147a649d1993a0dd465149cda0aa19324e5cb2904fe2cea442cd8d110a332a409d57b102633fa253c5bb094d2726741827f1b61270e08d8311210e0eca338c1a10ce1072e80881cb1ee11f863da83070fc127066cc80c51ca526aeb068d2293531b6483042658d3201243178265036a53f4382428d851a45ca340cb8704f62d52218c4310d01268e250871a93270e6c7fe423d847a0d5a3e6c7cd1821261e3da83071fb5260e13d8b8892b30d8c91294f6897312e44644955a73e0d5a274c36909d111ce432847292a70e249a7454b90d6152a4a5c76517ad2526317950e928b0734a89493d8b32552249acd95198d23ee47d8b948cb716e432d44538bf6114a1f2c5ff07c903b607689c28387151c0e148a183b24c02210c02d08410976436825c81c7038c450481f805e207a356c03f249116562ca86ac802f1c343848711002e17da48cd2e50e121c3493d80172261242e07691c4920b15a49254077aace01da45fc0ab2065224e3cd95248f831f143e046fd90d659322a5c5cb2b5104862a58120827b04d409e44178b323f5a063c095018d034e31380d287a70c4460d4081a2aa16243d88371108e0c441db811b0b6215a44c980810dfa09648e88905120222fc49a89af1126012ca8387dd082e17f41e9490998da0da461244b9928e12e247dc3071721237e40e923729ce568225cc455097122de43293f2896b0f5c1ec84b491370da4465488985c6574a3f8c7f11b6d22161ba8ca4897312e494147878f0e0dc41b68cb291070e6ca4b487186d2232c13f8dba8cab0dc432a4861a66a411a42bc7112951213e25d884f27a5214e38089d12839214638082d71ef104ee264813a909f4b542e244af895e005a37dc6b90df521361ee9000906b0dac1bb8cd890670d2c12a8844905f0ddc90d482b898a478217ec7d705f9204e1ba8377195d1fae1ba87ea86070c0c6e4480186ea0dc45bc47f7861a479a3f9c323264116361ba870101021634a0e47f184be58da3f5c3a506e2519465346918f8e049c34842fb8fae0bea3f4cb91256a2caa330c3050cc11f5e2a986432a051f3613f8b8e8f4f528481c46858c261a123d1c7fb21621ffa2cbc59706b11e3613f930a8f0f334c1ba8ca68dff216c1b186fe8f07115425d93788efb2e2c59e8c0d10e2565c06a8bff018a3dc236fc6df286d1dee1b6827b14251d96aa78c0c8ce3176c338932e8757) (ReplayFast.packedGroup 6 0xf341c681bf1ee22e1c0e58fcf01c6085c120900f134228aa0dfcfdf1b0e095c0e5825f1f6e3f3c3639010810b44ec7ef84690af206fc7b89519010a3d340e88ffd079a13b418f81d328d23eda0e8c363071a0f0ca34852f16a906fe89d8fdf037e3ff41e6831f091506fe7838f0b06c60e341e181bd1f6e095c0e88d1281f705e407d83811e1609e414583c5079611a47f78405037e54640428f4d07d613b40eb81ed1f6e443480541bf877e0f147f7827907960e041458f71037e13b46c3826704e63f3c80882391459122e245827304da59aa245ccaf10d236f20dfd1f5103a06fc7db826d058e36421f5d543126e207429f890b0b2a089c98b43819e0e3c2c95b86ce802b00540b8801506f305b45cf42939c663694a34896d1a6509c69bb900a84572fc42638a24824b071c108820f040607dc8058f4d1f3e3edc300942d26d6044a07dcc050a02401c3f18bf081d3397c71f83791b790056092801501d205ec0bf91b310e20a4c1158271070259840478f4d12123ff407d83eb177a01b45a443eba3b60e7e1868b4481f72c3c5918b0701f620ba1c0c0e910e20a4c115838104e10e0e08b8b730622568c7064381873e3ff4518837706e62dcc6df4271a36605fc0bd82712cc22882138c17f02f61b8408b88cb17ad08ae0bf817b23660e041cf8ffd0456138c138422ba4f208ac4ac8b04852721c407491b302fe05ec391959701aa3dc40918271052659840478f4d20be0cec0628bc10d3a2d4219dcb7f00da2d0a149c4bd143a1df2138cb0504e259840478f4d166601b4592427181aa3dc45828b35166e2cf45978b3316520c441b38fef1ffa0ecc170891d1f6e250c13892f082472cc45be80c517a103a60748a1a81f71f1c0918fef22ba079c0e881db0e7103a61c1817707d60cec24c88712ad63ff41498e4f18d203a47ef848b1a5e58cc191965f1c9615bcaa9884d1cad03a614b80e901f634bc7b88f4d00da2704725871109c10a4e1498fdf0a1619ecb1983232cbe4c84915856f0efe2464aa990010a1a45e446291430a22380caef8e848a23477c73e83dd1d19143663d962118f1142e285869d1a45142eb0c8c2e852709e4149889b022e30e224cc6d30705122e18681231fdd0cee6768ce110e232bc65082931fbe09ec64b96330646597c9908ce90ade4c4419d43eb870605dc661885b07621eac7104383804a286c0c28f0b20ea37bc4388ffb296a482c34095151fbd0dee71c8b731c790a367348b731ce5048e170837b1f6d005600a8125051a1b940c087d30e46142c7fe83a3272a0c7c7f7817902fa0f2c1df8383038e1fcc50c867b0efe15bc805955320022fc44e481550bfe0f441f589111c5a203c0c6895109164b1c8eb88c5119a1edc3dd890f13aa4a04091834a891731e42b88c8087d73a3c1ee8e7e851b060400a850b1986216c0aa817907960ec42bb94871d3636e446288cd101e243c4ea8832802b0604092828d02fa00521bdc1d50392074c80589e11f3d0056198817906f60fac27e84690cf60ca414a801509324fec2b7958f173a40045f183dd17e111a60478f4d16362f8c0368b5487d70cc43e1927b0e220faca4b881910360d8c1de83bf07960f0c1c1867b002a122c97493fb0ade2e121c1c08f1e9a079c5aa437b8f8645749ca86790af2275c1e2900b2c963f7c7db81d51a450cee4268cf4851b060414642a9970203145f6428d824a0a34154951b1ae62dcc6b442a9aa363282146c1790cbe0ec442d82a9051a3a6471e880b06f614441e581cb1b710aa61c88ffd02fa0dfc5c3428d96e60cea092c2a9024a490c146846902fe20d41c1850d149228e2286c57502fe143458e8bc523b60c041868a9d1a4a2a7c8fd450da41a1e4c0bf850d022e2e4c144889a8a1b1f0c2ba88110ea64b940bf8b1513b62764587931f02aa2c5c37f8b088707374c41a89a307060e7c2868dac87070e0c51c49a3906a15d40bf88110f8648343a987931346045c5ea91e906c62f3c4fa8bbb13ee2df44fc815502c62f424d1c17f162120d60bf8b2a88d30aa40929243051a11a441a89a302fe271c5d1489b82aa226a4e3cb731c1a1ec425e8117062244aa4d1c6e1022e37cc465cb732bed20d61c0817f1196340c41a8a389197232c4acc3111996472459748cb983a30941b59149224e28f21c0cce719aa0e7c65583811ff911a6154812524860a3423489a3022e271c0bf8959143a2f1c0aa876511952876aee95af177d271e154812524860a34234817f17ae56bc5e749a3851a11a40bf84bc8dc331bc5b98c72897b2c7c5b98b1488d311a40bf8b31102221c491295930dde2cec1b1881110721acc906877f147a24844918973133a2cf44e583110fb61cf425e84b7270512f65998b3d0ca22cea234c17f16090a3650d828d1022130441b86b30f261e6423484bd1bba045c8f4836302aa1b84ab788ca8dc347a41b18e691ce22b045618da513f2058c73744bd8f321e4c9728c71143e287463d8c83263e31fc62180c50dc111a62608811106e1e64972869f0dce1e4c3598f071e1633845218a4119f233b4821931f0c8233cc65784691f6e09fc7e7826309790a3650d828d0762045c42d81550f5639cc7498369119609fc6dc485b9c9e2dcc72d47ababba1eaa1d8ca2918f50a364088839106e185c3bf818519c233e467d88710f9e))) (q (q (ReplayFast.packedGroup 6 0x4ddc0f58b4c840f05ec0e88207136205c406a8f7104a62d0a103c1d12bce023c1038f4c841306cc07d8fdf02f6403c4d0820903ae023c7a6850303d617d480542098a0607461d28982836703ec7ef817b03a24fbc7cf81810366075c51041b382f6579c0d9808f1e9a0774103cb5704fe0cea0e8c17b03a2075c0c08a2083af06044d88171052507464d0900f01f63f7c0bd95e70366023c7a6850304f60cea0d9cf071e1626c40b8864f13963ff40d983770f9903ee0c082a0800b016c00a80fb000906fe04d8f7081f703ec0df81811a9d06fe07d81711e0e3c2c0e8908d1ffa06fc0eb41d181f607447ef81711f9e35040e58b2716d259845b98b7081f703ec1a3817103020a4c271926f040d03ee0e881711e0e3c2c07d8ffd110a06feacb81b281f70e941a391b302e2071c7838f0b037e1b5436482431f9e03ec1d09661040e172427187470eae182c06a901120163edc94d8f70840f4a7410341ed9f9e3f7c8d9817b1f3e02ac05c92c51f0640049d788cf11ae429c45490e31ee2035495980d109c63d340219007083601c207dc17b23ea0cc440e9499237a1d6c93780fa837f0d1c8d9817102f60ce47838f0b201e07b455281bf2cc2081e3d28a26837f3f3c1d28fdf039603ec0df8a171af907b61a38351045a08bc32785e509c64a7493785cf0dee1db42b2853f0f4a0f1a0e8c28f052a353c147817103a23ff40f68357103a075a0f6cffd1e0e3c2c4de953b03af35041b989d083a30a3c19c8f071e16002c8468f711f9e0744807875f0e92401c2e790110a7a123c13584b31705074604a81c71a8251f413188e91f6e234c0fd81ef03f2402c7cf8f4d0bf650b20dfcfcf0d6625bc12688e903e2082c10488951f6e402c4bb8f4c83733edc347802283672074adc413187a6331a002c05b030200147ef801500b605c40bd8131136203547b881232bce272c0d991f52c660e0c3b241b382e226c406a8f710246272c0bd95e706723c1c78581d7103a167c05284171f9e0d641b181cb04821d9409e89c3175904c60028fdf13ca005402d817102f63c1c7858a47026206fc0d99603166206e42ba87c706461fec3ff86110cd211442cf835508c2365a0d9d1f5148e27940b8817b1e0e3c2c0e8857524de1f1c19187fb0ffe184433481b31ee23a2c24f8f68836718447838f0b03da167c4a6882108a23f3c38c8191036629aa0f6cf0b0b3a1184231893d293244c480895ab04be403c3948da6837f0a247ef4131948e00147ef801500b605c40bd8f071e1604c4146881d0b3e08ac0df81d1966206e64a586e1027a2f3a098ca47002a016c0b8817b1e0e3c2c0eb881d0b3e07441154005800a016c042c1811729001600a805b03020a7c10b91f502e200142b989b10b9e1c7406a90111ee2021416081c706723c1c785864f1f9e06e48878f9f11d2234c44a819d287e40047db842b05d60bcc1788596800b47d40b88005010b22147fe400583020a7c16081c706723c1c785800b1ee202142cf894d102e0d3c7e78fe503723e7c09890012c8a4dc4805900f0c021a5400241b9838e08140f782471e9a3edc807804504c62852098c60d033a001446785d728b502160058f71053e0b040428fef038e05ec09881ed0aea1f1c3ff8dd7040e59147db8f9f03724002098ca47001604c47b882c1010a05ec7838f0b04e242acb22900b257e3d3410e842305e60bc480385c90936154a138c29f038e40041398f9f03723edc6eb81f904e109ce102820704e106e60ce88cf11b606e20f6d5211bf906e602681ed036104c616081c7008604c40dc840d1f6e0194109820520164a1c7cf4217802a016c10b8171051a09cc4d8829381aa048c7b8428d87423ff46d08ccf19560e1c6734273948e005402d817102f63c1c785881d0b3e09cc115c81d045509ce0df83331fde23ec81b421782e205ec7838f0b03ae20742cf82171362105c327835901f60906971867f0f3e119401090f6842f3c1c785817103ae20742cf8a47042e08ae42e92af093a14fc2e74217948e05c40eb83a502f63c1c0e841ed84c608ec7e741d7874a0e847fe87eb1b261e1a0e8c0fb037f49bc50b8e6081f70e9419991e31fdd016e1bc805a81b3104427e4085841e080c10881f71e9a3e7c8058fb70c0218b44a2405b802a02149b1805a80f3316c1828dc880a318cc02881b480bf02347db405b973e016c02f80792c66597c3f9856f26224004ab08e0480f337bc07a89ab1fbd017e02d91f519862e7c146817707620e0c710405b998603ec5cf83a1103a52640e88a1711221c34388805b00be0a5c33d907500f23fbc8ae87ff265e15bc8558c5b20020c140df4079860203ec1b183b3123a42546e495712c25017e1818fef02ee0cba02dc3a111221c4450b85e91e0e3c2c6d28e331cde03147b8829325da0a5c33d8fb71fbe093c7e7834d24fa08b47f280d9058a016c02f80791fde154c10d87ef034258aa0e8ccc3173e0dec14681d11fde0c141838177190907465cf8177066506fe71c8e3b1c6d0216042801501660e02071c4a520fd021600a808501c63f7c5048bd281c7021407180fb9ffa03ec0df91f5102655ca0dfd57f28ca0a34aff8e7681f732bc670881306da47d466840e3810a0a840c28b391096301450b948d0a0a08ac8034085870205e407d8fdf1672212c89d80850652) (ReplayFast.packedGroup 6 0x403c80585fb1fbe1ccc01e809b01c202fc11f8fcf0d2a03b47db89df20221da4a21862704aa14044be848d2c8103b6127862d0cb2258c9e040d19fbe403c805873321564ddc03a8f7101da0e9c05380b31f9e42643b48d6680eb03845498504808f3f7c7a6900f0c2a011c803873500e601d47b883a726923f3a03ac0dd0136403c7ef90070e6a00f405f823f1f9e2e847ef876d0cfa0ea47db824f168501ce85581ed200211b46b180b317b9011e7ef803d1e9a16f43569001005e03dc023841100e63dc469588a3214e117406840738b7a3d3402384110d5a4004017860507a200f404d82ef017e404411f8fcf00ea09540c5868f0e520124172862f04ca237447088e311b625ec4ba88e7115223bc3db86bd12de01cc142836b2a19011e0238f7101db00f42828723074e0346ada8fce808f038428284fd05de1c8c24690110d1e011c03acfb70c7607d485f404785ca53f44a440099e9a403c0028f9f005a181c0238fdf03ba589446788d711b2234447b88a912c623c407684111a563dc403a900b0e66510c32c8113202217547db942f25da277c11082c10ee20b7417085d91fca3ff4038828706ce00241574075805a0774b1288d7115210446958f71013624c430385bd1e1603448038735103e01c403a89912002012409a83a507aa00fc309842d1f6e4374865819120aa03740c2816721c20ba41d540d1805a0774b1288d7115210446958f71013616f425b80e10d5a4004411855725ce25a44b982ef20221ca4324802d03ba589446b88a9082234ac7b888cf11b63c1c78582e521363edc31d805d17c2034486e86770cfe19f40b7812f0862252c3d687d881db3d348078f9f000a011c7ef81dd2c4a23644b188d7115224c4303802d0b7a03b408c900b0e6604949bb8d2b2886044c7b8901113be3eda092d00f1f3e3f7c0ee962511a223c446790a7007e04947e7824d08ba3dc404d80e1017d049601f83f50bba027409280b3046504967ef900f20161ccc7838f0b0a0a13f43b4895b093a1c7c7b8894d1ffa096c1434119800a3e7c0168fdf03ba403cb1288d7126222a446888f101da233c85385bd02323f3c22e8f7101c21414391874d20220954143411981ee02747ef81dd2c4a234447888cf11b6181c01680050b7a3c1c785850509fa1c8c3a6901105ca3edc31d81971ee2017424f8be1038a03440ff90ad02de26441d5894d023103b67ef900f200e07b440f8d2b20023dc4b22900b0ee203745f24047a01e3e7c3038f4d0b7a3c1c7858125200e03e40d99625008e233c46c86ad007e429c4b0889d12c6402c97c8fcf037a1044215804b20221d5407685011ee21274adf944b1f6e3ff432089970b3e134438c41bd8d2a401c2de92610a0a13f480987230eaa123482590110b4a209c313804b2092195c381855f04d21f549c941b39f3e3d347838f0b038e07940e681e10ec63edc7f785010a0a18ec9f681c3080a06f42a9404b8e4a5102023d001200e03e42de8f4d0c0e067446c896305d61414208882325ce25942ab8f051e1206cc8059331008e01140258f7112ae03b431490110e4a19620d9d331008a01240d942eb8e461d8c3aa900b2022107ca2041259f3e3d347838f0b096e0bac800803f024a071c0f281cd03c2591421d842d1f6e3fbc98b863b038643840dec2e90379049625b8f4d005a589446b88d91152258c17885db0c261874805901308461cc4450964300e23edc7f78043024a0702178c03f1e9a4b1486584110ada01c4021804500923dc47db910d228e0fda175cf9f0c0e3d340169327103d0b16129824f1ee23edc0f9942e853300e479542978c36091c88942938e8e4f52146cf71221e28bc474427181da514c7b88fb7039e56fc467819c8483258ca219010845f42fc7b8422b88320f8a112c03900a6256c106808a843b07cca284217842e1324a9740ff81fe141210bcbf309962f720f3d007201e1dc423681e6840f186496241ed8846106c80581e7ac8a40020ebc0dd1ee106ce7b8910d1f6d03ee7a68f9f03ca073430791a11f6d016e208821303f210e48058fb7200e1cc4089400580b605fc002401588da4002002c05b02f6001400a80fb2366023c7a681b303ae3f7c0f38d0483af060414c41b380b605ec002801501f646cc0478f4d067206cc7ef81e703ae1b5412185ef236605ec0478f4d1fbe079c0b881ec83cf3c1c78581dd03a6079c0f58f9f1f6e3fbc805948b0c76185417382e90d0e15d43eb41d7a01e005402d800501f606cc7ef872303ae08fc7e783a71ee2081c104c17101a9081e8d984e312b6155493785650d0d075e8078fdf02f646cc0478f4d1f3e0934b1288d7126205ec8d9808f1e9a3c1c7858171154a4bd4800881f09a6401c27180d50c9e3dc47fe825b067506ce124829102f646cc04781b3048a3d340bd8f9f03ca07843b18fef24de0cda0d9c23b048a403c7e7869502f646cc0478f4d06723e7cb1280ab119e429ca3e80951ee205c400595eb1ffa4dd47db40fb81f60a747ef818123e103ee0bd83391e0e3c2c07d8fdf03663f3c10490b7040e075c0478a471e9a085c40b89f1231e1b742e694990ef217dc312821d119e17bc7cf81dd1f3e067499e9000843b3c1c785859f091a429c4b082251ee2539c24f9011200e095434c872f0e0d085e7a68f071e1642dcad593712016)) (q (ReplayFast.packedGroup 6 0x17e800900703da3f7c0ee9331008a075a025cf4d1fbe3e7c0ee802d01c23dc4025900b0c02017c30c931d082213dc69592cd048222aa02fcf9f1e9a01147ef81dd20024ddc998404b9f3e3f7c30787570d5a1b9c96690010d4a40443068fcf28e64e9a00acf4d1fbe3e7c0ee802d1e0e3c2c00a90070096402c39b84230c02178c7db819100be112c1ea803f07f2186424a8407080a42dc2fb855d0dd602ac4dc90a30eee4f0a02fd00b1fbe3d348038f9f005a1cdc0ee86010846178c7db8b4d044223f45bf8fcf039609441708ffc80973f7c7cf804b0822183c80381dd00b613ac335805f259a506405c807320020f54865855d208627ec2648a0280e73c1c7858497266213240228a03140a3dc490c94e680bf401c0ee805b09d619fc208860f0c923c1c78590110b961cbc501812517e62dbc60693050b46090c2ce84611f9e42e49a294270eba20dc2ae800718221dfc5ce93311c8d016e20881dd005a1c8c3a1867d202234141218fcf04aa509c1438007114d012e7ef90071f3e085cb2281ed0e864004808860d03ba50b49988b67119e001c12190a7020a3f3a00acf4d1fbe3e7c2de80152016012c20884210c02077401688d711b222a44b18d2b28863dc4149901080973e7c3008f4d1fbe077428287472022081c8009377288625fc468819c802b3e7c7ef86ad200218342de87570a0a104425b81dd005a1acca168823092e233c46b85a125ce429c45489671a5625047b884750526115c808810511fa3f3a004c00500120054aab900f0b7a3c1c7858f9f00960154803805b20161cc40f181cf1fde3edca2987672c7a02ac6ad405b8b7a3e7c02a9007038e00dc07892f91f9e181c34a8f0727fa400401a846d00b6104422283e31262263ca0486bf0d8240442618825145a2fb40a292270e2e1f9c8098a0f2a95016e9fe900108da00dc07892f91f9e1a5410b88970e461d3c7b886bf28da404202ac1c701e200dc7838f0b008e402c0f181cf1fde3edc0a2923100ae0534045956508660ba42a9404ba01e03c430385bd0096401c02a900b0e62017c208805b09d61d9ca298fb700e6044a02dc04b200e104404490010c0e016c039c97f11a2066a02fd00b200e403c01b80f125f23f3c34a965d042e0a3c3b3889728a601cc7b8405584264ff427590010e4602242088054809700dc07892f91f9e181c34a80472016017c2088439200209c40ce901111b2258c025405f808e402c01b80f125f23f3c07f87552022189c02f889701163dc402b90d91f6d017e01b80f125f23f3c0fc828f1f6e02fc86c81be808f1d8c22180fe802b002401b80051fbe011c00a81c7248a402c0ea81e91f6e3fbc02b81010166068a019c3e300663e1a00acfdf201e16f402f90070e6a01f4059948320161dc40668083213a005469b40cda15640042368e7880fb403c7ef85bd00be401c39a80372b6a3f3c34a807d0822033480587710bf603b427581f31f6d03368038fdf201e4ff4106900109d611b43b682c51a1d01f62de805f200e085c3b881e7041a2d3a02fcfdf006e403c079942920021814ada8fcf00be1044221811920163dc4399845d286223a47db89810cb2189409c405f806e03ccada8fcf1fbe403c28284fd091a08947b8807d08ba402c3b488e90e1e225409c805e80fb1c8c106948300ea1d3411f80572022569c0dc40479fbe00248078f071e163e7c02381c703b6077c0e48fef20163edc9fe805728e2501c80082e700ea401c236888f006e022c0598d5280eb00dc0799478808f0024077900f1fbe3e7c0048005008e104403a90070e6a022480093fd0ee22dbc8078f9f1fbe011c2089007011240049fe877109d601f4805842f087a1cd412680cd1ee250940928fb720ce19040e286ab223647d4a6240cd83263f7c803808920024ff480583d50e6a00dc7838f0b024a4dfc808859526ce1e3c06685530c7a0c9c88d408988da125a03ac4110c0e3c1478484b70872110c800900b006a0674411873311aa23642ab92e7116a22744b1896512d2196432e89730ba618a431586bd12ae49649c781370206043a023d00f1fbe3e7c02390070e6a01543b8821680ab181c32493fd2002067423688d9092e13e444e84bf0abe1684a0486c3169e085c5f690110cf61c445fa84fb17f1011e8078fdf1f3e00dc2de850509fa123402380751ee2015478e92951f9e58d4a5f82532002351c6a183dd1a8901562de850509fa403c01b8fdf1f3e123402387690e161274250870f0dde4fec03a84b71e0e3c2c12694c501a24004b1a808f0112253445d805502d20c6c0c240d1849a3dc48058fdf1f3e00dc2de8f071e16067446788db011a3edc02b9463038a02240fe923702f2482c09380d1095225341d540d1849a3f7c7838f0b281605244b2859f129a154c8ac880307561eb44208df6808f1c8c9fe874d200240440ce868f119e25844a48fb700ae538a004c009007a011c12280d10317071c0d140d181ea403c2f9900b048a00f497c80bf1f9e026c34a8f711a0a07bc039c35f1f6d011e004803d1e9a00147ef8047038e07ac0d4900a808f3f7c7a6900f0b7a011c805873301a2401c3b88073089601042b69147024a02cc0b3cd6b097635ba092c36517e50346807900b0bf63f7c39980d1082204647b883a71f9e027411f90992022510c86f81968233) (q (ReplayFast.packedGroup 6 0xcb114009801249f2028c73504ae508c14390c1284101360e48607281209644c4898d11b6234ca1c80012c45011e00280bd008d008eb2b8010800f403c7ef8f9f0c0e00440028467090a400401a800720161ccc0ef962309f2236428b889d12c650843618657104a1f4c3c48314800f3e7c01a900f1fbe181c7828f090c9200547db81c92c46125c27c88cf11b2156446d90a7113a504c808804d1f9e09341278d0528de014410a800700463fba026c4b700ce3c14784809d01ce3dc412b804d248201440d88631085224e44ab82cf059a3ff48998fe4802b015c100807480230054008805b1fbd017e835871a80b73d3402a9007000a119c244824b0bde400420d805b089602d45b3405b805e071c0fa8fb7009201c445188a511b624b417283e32022174432281b5049e3f3a02ac4870009012e4a694f0802b403c7ef8005002a401c39a8009008e1db43b880111fbe001485481f51f6e19147e7824f016a2d7a023c0b516dd005680780111e9a3f7c0028467090a40043028009002a402c39981eb26ee03f48b640159fbe403c00a9011090a400401790a90b4e071c0fa8fef1f6e01243228fcf0d2a093c0238f7108ba4e74adf88e911462254037404781c22d7a011c6950c0a233c46b88d911b6429c498889d036251bc4b783e70d820b2c1648097013216a44058592802b1214800860508ce504c4c4898d11b6429c85082e522da3edc805863b03ea42a411f8fcf08ba08ba008cf4d000a00447ef8f9f03ba119c2438489200e400420d8496802300142338fdf201e3e7c3038f4d005a0774b1188d9113a504c8088011200e1cd435f869511e63f3a008c00508ce3f7c8078f9f0c0e3d3401681dd2c46236444e94132022233c853800900223dc422e86451f9d00467ef927d13be3f3c7db824f1a81002605e8005800a002400a804b00220a5c7cf40119e163c1c0258249002a00dc07880bf00aa402c04f809b25f23f3c023900700221d2480e821708064a2c83e40118c02401c7b890110e56123c34c826b209226544c08011038e078ca0a81471fdd004631380230cb23edc20881f9002101563ac860f117d011e0258249002a00dc07880bf01363dc404f92f91f9e16f47838f0b0ebe011c02a805f203a14048058f312a7a4004a2980351f6e18b4526909680970054077801500b6092ca41900b0bde07cc7db862d038e186c7ef80370b7a3c1c78595b5017e3f3c049809b117e093c7b88723011a013447088e3115e246c0259007018e032424684bb0551012ea41900b0c3650a40259001202217fc8249431091a036202dc01501de005402d9007006e020c05f809b013e59745b484bb09922dac9608b6e8107005402d90071f3e3f7c01b85bd048602ac7e7808320161cdc0ef8601012a1a7c0668411011240041ea83f90c3203447db81910c8203d485185f70f2e1b8a068c1df049e034207ac19100ae1904014954521461de47c38fa124ae00c40c283a513210346300862d022625f44bf88db11a206d4000903081133f7c044825304a23dc41908ffc819b077c39b8037042e58e49d6900108324ebc41184970112236428b84bb04a2258caf88bdf0cba44fc3888bea812b402c3008fdf03be401c808876f042e1044a21897d12fe429c4688105000640c2041c2431f9e00dc7838f0b27fa400404190110e86085c21a8445019a071c0ed8fb91fde1f9c04a40cd842e10449fe9001092e13ac26482010112093c7db4083806e3c1c785872f04aa020c21a84450112071c0ed81c91fde3edca038095828a154a044d3af11a25132041c03700fa071c0e4808b00ae3eda03ed3af119e236c85393bb221e3edc7b88201112d016e7cf8fdf006e1acc2de84b701e6016c80581df01123c7405f8fcf0126026c03e8f712022094c3a392cd0a0a1ba47988411010502262de80f300b6402c0ef84b70d66090c7e7807d20221d1c9ea85051ee2104421c8253012a020e80093af1046125c46785a125ce429c4b3822912821a6c23a407d80b6402c30081df00fa104421c9443200225fc46893ae80fb095402d900b0e5a077c27e9639091a400482495cb275d016e3ab965a802b3c1c78580150492016c01e85ef0be6186c0e381ef2016591c808805f200e1cac07a90111f6e00f4ada80bf1f9e569c04d86991ee2123c011405f849203e43af88bf017d016e00a8f4d1f3e00b402f900700b6402c0f284230c0201f406f8f71008a523c038407d9f3e016c805860103ca017c8038f4d005a00541248f071e164d7c9a9807d089600fc30c8495253e101c35092190dd501f621182790b7a085c1038a250e92400480886270cb225fc496916d07ca168c2ab8b4d052a23f45bf8bcd1f9e09a4985405b80b6005202fcf9f002a16f407c875f0366017a039cf892685017e7a6901d00b6402c02f86171e62404c8008f8727c24c94b3b405f84923c1c78590b70dcd016e1248f071e1642dc0cf401593320052025c747259900567ef8f4d1e0e3c2c7cf802d03ba005405780a70166012c803805b20161cdc21186010bc63edc0c8805f08960f541fc8619092a153c20389b9214642dc08487790bed017e00a8f4d1f3e02bc059804b040e017a02dc015015e02cc0258f9f1fbe3d34039860f200e016c37392cd0d464044982872f02cd01ce00a80af0166012c7cf8f4d2c8a) (ReplayFast.packedGroup 6 0x51200acf9f0d3e1d2403381cd03ca03ec7db8635221a017a008c0070006000400280111e9a3e7c24490010c1a00d407882490e920a74109900b154e0052008cf9f000e00140188fb70022401c024802d08ce1224800860d08362022018cf9f0006001c00080050c820fcc22f8011285607040fd80312015004602a800780060004002900f000e402c0088f9f007a09140c580111f3e091401993f51e9900ce0088f9f048a119c0198fb7008e0134803404780463f3c233848520020c4c13180471ee10136450897f125a45b483c9000808f037c3aa890b02de0a7a019c0670c8207bc0e0909d008640049bb916d005e507a008c0231f9e1a5423380111e9a514c7db81cf28a63edc31680231f9e1a542fd90d91ee2014c1fb84a5200e1cc435f898d11a6066a008c5fb08ce108446b88d9126222748b686bf20021cc42429006800f000c00080071f6e18d43a7900f0be63e7c0118fcf0d2a011c0e381cd1e9a00447b8898511d200cc0269000806700d4019401181e200dc3a78010808f17cc7cf80231f9e181c31a874f008e3dc4adf88cf2c4a06747a690010426013621f8684808f008c7e785f31f3e1d3c06f804b1fde011c7a68213006e0046029878f0022021a023d42d119e236c023404b84220f1415040478092002c7fe8261058e06c2011c6ab0011001e001863500021d3c0028f071e1607eca3581c100c6018488885dd0e36117ca1584db017a0a72001c001000a40440038003052e3d34011900b008e3edc0ec86271e9a119c2438489200e40049bb872b0bfe028c8b640478002001c00181ef0bdd008e00080072cda000a00ac60108ce121c2449007200200d411540039f3e001c0028003201600547db81cf08ce121c2448023200d005600380311e9a005400081f91a0a078c0588fee80630014233842111ae24c48b684892001000e7cf8015000e0004002875900063f3c01881c7008e3edc0e68f4d01e20a72023c0070c1e00043ac9011000a119c88691a11ee2104488788e92142122480080350c1a0f8a018d0111a0a084c0fd8f4d1f6e569ca2a88dd091223440ce9000800700040038759002a000c06582131a0a00c4a91403391a657b2018c0f1078a0a8a001cf9f1e9a000400390fb1ee2011400284870912000c80390011f6e106c1d64015800e09240004007a022403c3478001000a119c003900b0c4e1c942298989131a429c4b090a1002a00c47a68033008e3f3cad3910f0e0e3dc4246805307ed011eb38861f0c42404c80090d51f0d00ce01c82051e0e3c2c85280571f9e443c7b880e5217e4d340459461024e15ec3214031802a4044002846708a6263485089811312236c0008f071e1645b480080311f6e07644508977287e401cad3826f1ee211ec11c804b1ff900c600081ef048a427200ad011000a119c229898d11a6262485388db00023e7c2108f4d002a3f3c8878f7100623edc0e793ba806307e402983f709aa225a00ac00508ce114c4c688d31f3e00547db81cf2c4600c47c340159f3e10847a6800103f217c4004c23b26f9001e00385f30001001e80790110002001400380091e9900460b982a08013084c7cf86070d1e119c7838f0b01e200247e780111f6e18bc00a8f71221e43644759523113a1dd4a0486bf200e1c8c22180752a62023c3f38058802b181c029889700ea104421f90072002502401a892f07c5004688680151ee2401c88786ed281100267838f0b047602744de40079f3e181c8088001000e3f3c0048fb72b4e01240e6862f0fbe06d2004c02d0c0e443414640078c0e00047838f0b0476000c7db81cd285a3414467821111b63fbca1f90fd1ee23ff49a8804a80070274000823b000a07ec6828231291607847f782e105ba02b2000c033200e00248058047000e000c00880051fbe1cdc23384890bde40040e381f30bfe10647db804f0c5a3f3c32c82c512fa25fc46d892d036a00041f140098012011e7cf8fdf009a402c0ef8033200e000c0028467008d01367cf80050022000c00380511f9e3f7c0268fb703921d0c31a84671e0e3c2c24480372002067424b88cf082256fcac38f7101b642f4959857d0a3e1e3c3e194ae80a323f4001404d8c6a13ca003c033200e3f7c808872f0006004400280070012402c0268fcf0d3212242f79001038e07cc20c85ff01da3eda026c00700060a6400840078066401c0018fdf000a119c7cf80072016077c023c4890047281c80040079f3e00cc8038fdf20221cbc0038f71004650ec7db40079fbe40440018011000a119c0038fb70392122447e90011f9e125c208807c800f001c008403380aa000a003c20117c1000e8078003009a1dc47ef900b0e66011a001c0050022000c026900f2016119c24280330bf63f7c3998467043a3edc0ea862d000e3f3c027c23f0c8900ce800900f20163f7c7828f09202200cc7db825903aa0624313868f07a217ec39980d308a610742098989131a227446d896112be260447a8115036a1c143dc880d0cae0a141b8804f262a4a42019c0f30072403c02b81f3011610442fd8453131a4284019404d800600269228010800f1a5412793992781000e00180070ee2403c7ef90070e6a011a001d00f1fbe001c8038735000a3e7c303846700463edc0e4804d202201447b880091f9e1a5412786bf1312263485388d328de))))) (q (q (q (ReplayFast.packedGroup 6 0x2caa086c18102de06cc5db81b31b9206cc0ec81d7004a0e940ee81e1021a372c148888114160e8c2b1836323561edc19c85a50b8625948ac8805108a42545968b79232a09d412f815104d63f7c7e0834d1fa60bd4157410d8b4a158c2e1896522b220140f2400d821a042c00641e5965a45a45bc41e3900a1a0c8b441e182f22c320eec1b303b237420d9cb9f02de07740d98cc883bf05ac58541dd83be07740d9856302de59ec65241dd836607720efc1d9036605bc66541dd82f205bc58241b390e607640d941db97f21e845f541d9973e05e40eb816f2276076c0eb8873174a05bc89d81d883b731345db85632b9a259484a8cb51af20f7c6e041d996560bb45c941d7974605bc0d441cd8d720afc9a141cb8cd231720a0c14108a200a41aa82b512a9070e5958ba116ee2e6c9558b9881a7464406941af960e2d745ac8b2513762d220cec7c50af22fba0ccc7612b4250bc91b40e981d206741be8d98804b05f40b7831b035e00949e7887d0db220f440a82910332069a0dfc5a308fd00960128181063e070c0bc8199173e06fc0e2c7e9174d06fe58781bf1751009618d81810602070c05e802516722d045928b3d16762cd43d89210804b060401241b196e62fca012c1c302f2066418083a5017a00945c981c50bb206c45ae89bb160d071660a949117e906c62b086530361070ea4d81ae838313245cc41638dba301459c8a0113fe2fc45c38155023e01c40b1931f17f506f666192511c4106e69078b40835f05bc0d7817d174a05f40c0831f033206f45c88b9303722e7a0dfcb2f0d262f2a0dec32b161506e61768b2a835f05bc28e817d035d06c6a9a8ba6835f06040d441ad981201ec59f41a9973e01ec59541a7a80214a20cec38701d106661de8199102e0d5c1e482431341066e203840b09fd06660c08198828300840a0419982fa2e7c0b7819b1992066c0d48199063e06740be8c13182e2a345c6419d82b60c7c18d954d2b4205f43778d290ac6304c5c68bf7035a303a0cdce250352066418f831d06360c040d3817d033601ec5ac419b8b4a1ebc4b29095033a045c03d8c15012a2e2c402838b004e198c63e827517fe066c60641ad84fa194c9a184c90e7d06a60cc831d0f65069ea9c8199833206b40d48199035e069c0be8b3e834f056c0be8563034e1a4c2d18e88835f06a409a831b09b106a60cc81a902f231920d6c17d176d06a60cc81a9035a0c6c18081b10656312461881af191106b60bc8c2283530c6c89d81b08333299489d81a9033205f418d8301196a16940ce8b470ac657344b2909500da2de45dc8bab0716198c48b8c7d04ea372c5d7819b8dde066a0ccc17d0352299489d831b0ac606b40cc93df16b906b60d98b41035a2ca20d9c693174d06a6532832b189a2994195831b1836309c195913b0602318c0d48c3a836305e419a41af835e254a0d6c309070e241c96e41a9823e26d48cb41a7982e460c5db41a3965a2dcc5d6401f803e1be20cfd6031bc906762b1811711821eba0cdc0c123b9004e84f814f0036004a0cbcba71742198c5bb418b863e4e120b9cdcb230630420b3c66316f5057e1968112829b266400a41498a7e1f242c3414581a606b40654129ac0604a49358141845a0d4a09cc50f176904de0838e0881a7046c33640b18162034a065c30b0195036e8f180da800f001c855412b93e211ca092c6ab078d0466416857e81031bcc04041158b461e0a089c87509e1043e1c8812a821316ec46f41078b46213a081c377020504061bb8100820b26fc25889c482070ed4080c91d134e42548ac85850b06532207fc6d1124a0ed207ec3490a56047418c80f481f70dcc3c640f983264e1c0b4401d8b4a007207ac5a511f2257206fc0df173103c60bd893e81df05c441a40df81be2e8a076c4ab1ee9039e1bb8b2a81c716f407140e582e22caa071cb9901bf2dcc59540db88ee40da06cd4b317ad034e51f8b3081a314240af40cda40e2484b0440cb8f6a48b205fd60122520e3a058c377149502b65c995671655028e0b88ba3165656bc5cc409790fe025a04fc77f0fb9025e0bf8ba2812b2f9c0368b1e812712f458240918156389a046c1251809022e7ce8f5704d63e3a044c53d0a9a503a019c5b910aa00ca043c107056d020e1eb83d9095d01f62568a0d08164d5a007d1bd001d01d630b935480e31b743ae40678e9a019a037c81127b5019e31a80e2800b1f9c3fa8145229e0012031c6152189018603080631eb209847ae406384da099c7d140619ed63ebc1318fc480bf40247e4826b1edd016e04885be80b3143c1e040559f6a3e8c1358f5880a31aac964402d807a02f4016885526ba169c9dc879e809b1a9caba4049829205042a940478bce18f4ae2403596ae07445ea4033929a1782018d1b5248e1ddc2cf402f84321904997402d807a02f4b324015aad220f2008c5450b362162007c64726ad001e020843725390016045808f0afa0162001d0a7277500060008003000e004414b82470c363d34a5c900b000a071c0ec81a71f6e003ca2740058002001c0088005052e3d3423384890be617bc800900b03de080c13985ff005e45b47db8fef125624c449980490c5a5122008c0030002001c3a480051e0e3c2c7cf8011038e28b400a8f4d28a63edc0e7900b0c1e15244728fb9088a1f9c2a9803701e2) (ReplayFast.packedGroup 6 0x4a6035812881f301ac07c409180d60242007c06b001d01f6035807c805b01ac016421180d64dba106c06b0e4d081e0358954840b01ac36f407180d601c2101c06b0a35044e0358112824b01ac092420180d60d720ffc06b13f107f6035954483f701ac90a41f980d659420f9c06b0f8107be035936083db01ac37e412180d604820f5c06b299907a6035911483cf01ac7fb41e380d648a20f0c06b23e5077603592da83b701ac9ae41d780d64d120e9c06b263d07360359218839301ac81f41c580d626b20dcc06b237906d6035918a836701ac2fb402980d600a20cad0650f86222a0c5c57d0ff906267748ef11d6101662b794b70a4210bc02c408d811a1f8c0c484c317e106263f18bec827f01ac05995e282231b64006410fa36e2e72085d51b001902ce059800c82031f3c0c88195073204bc17f40f786460a82059c0b313d10376126800c8193205ca4c40af9742029e059800c81072474492909522fa57440b0407580d620f403a85750c6d01ce03986fa80d727b407b80dd010501a624385ce801b00340d98c348057158433795e4801b2d840348d61014e00ac00695a1072a42649b9402b801a00ac6a7806b019202bc6a640c980564caa057c18b0ac6473c6af80af2b9901ae0158d4f00d22dd2015cd4d0056062c0358d5f2b9e0712035cd4d038a062c08b9141212a259481c81011aad01168af95cc8057566c6a6400d96c2352c9918d4f0316158c2d6811b060a043c81c923512ca25a44b890951202464449393a902224edc09f836f2076584c1db815300d60114015800c808b06240c682d08057297cb348a56801b0114085802b1202142408d800d113222b447f80c904ae06e416c40c991c2011448080c90392255c16c83ff0369072647f88e10f721efc15682d1036b074c0da406b83164c8c6a78111276e043c09f936d264601ac6a6818b2072353c4b29095023620746ae8d4110ae0e3c6aa413f82da327a088d323021e05b464f818b0ac6353c81c896923224ea40858305023648d40158965212a230c277903b2c260d840a980450392244a087c16d193e355c9918d4f060a046c0c5856306de1b142e0813f0056043c6af95cd232a25940a98151212a0444b0988b1008a072652c8a5d111906e616887b90559043e0c593231a9e01ec05a806b0a4629845318d6d116e35dc22c8d48815f259484a83df1a8101ae6b0806996c201ac64f818b00d2357c2d2934b015e3532034c0691aae062c080c52300f63572057c0af02ee30d2057c0691aae05f46a783770316040403d80af0a46599c0ad83b71ada549c0dc8964815f062c03d8d5f1aba01a46ab817d1a9e0ddc0c5949f0da2274c42286ef0ac657344b28db7018212d44b389411caa163c2d295290f5a1a4c2b794b714b6352c1ed815b014e02bc6a9852108e2043c25d8d54838b01ac64f41b98fe23502034c069036705dc5b041738aae16842e18971124e25a48c8896522b224041b887bd02e6211a034c18b0b4201ac034934b193d01a66a6806900d705b45b0406983164c8c6a78069193e50d40358c370e0230ca035c18b0aae16842e189652646353c84a81171aaa0e3c6a04069831616f499181850366327c0ad8c3503164c8c6a7943506ee155c2d085c312d2464449d8967128225948ac9095022e54a49108d5114ba29646a9806b0a621eec3db858f02a6054426283dd0f421094213846f0bfa01a4ace90ce8367062c2ab85a10b8625949918d4f193e50d46db86ef2c2906762ab85a10399062eb318d5882f316941ad84a282e7158c9ef811b060a19848e8920f076e04fc1b0847905c905bea9981678efe461a0b1c42f087a154a0a6cfad1fb207240e981d51f2a3d0c9228ff8803f05f400f413ba612467415c410d842e2e7a074c7c50d51035e68c8c8d256a346a012c1c51725007e0c0813b021a075c43c802502de007c71891cf173a035c14886d9272a282c9e7883d06c6200c40a877f017a53140ed80e917862ce471681e681d340e44b29159108a284c0a640d782de05e431f816f207225948ac80d7165e2ca459d93591681035e81c8965212a16840ee81b31165007e0b78179021a04ec0eb8879004a035c0f083a3003e0f3414580e902c62e74a0b8f3113d2224a074cb1b01d22eca0b1c16f207225948ac8163165e06e45964163a072259484a85a10aae05cc0ee81671165035e0b7810d0276075c43c80d70d12546c9a093b506c61e4c3cd8799173a062c5e181631765062e81c89651286070c4f689e913f103a60748ff316a904ee0c081d72276043461f8c03033a05bcade818b16722d045948b3516762cb40df813a833b043440b949903ae300c5ce913b187e21e4012818b231e26844f895bd0efe1e4c0f1904306c606740ed81e7237231f46e586f516f1079e4b29039173d076e0ed8c0a8317043440b81d710f2062c1c6823d1341075e0c081d683cb48649f241e3804a08f41e641e1804a414c84283a28367059c9a58bc482cf454c7168166821b060408681b283b3459c13a419781721482087c3ed139904365cf8ba503ae043c08685a503b21ebc4b290950db622ca086c10d071a009450585a503b21ebc0cb896483b316940ec81dd82f224520ecc10d071a0094505815b02f22c8c58e93f103c62c22087c10d004a0e440eb886f079a0a2c08741b382de)) (q (ReplayFast.packedGroup 6 0x3140418193091a02ec07f81151b8a41d43bd8d20826300741d2810b0112005c027839b06e602ec09884e92b9e0d6c13c8ffd026e21ac12341378166317c58581eb18ad04c66f08dd910d61c44a4b404f903a013c42b815b014e03d207fc373018a064c62a81d902b903d65cc81931735013e05d80a7174500760858089002e02ec00e835b009e267c8e195a102b626cc70886ef026d013e05d80f5016637840098c4f022e05744b29095071e376403e8b92803b042c044801701760074027811702ba259484a914101eb35ec4cf8d88809f042c0448017003a02ec6c480131875007605d801d009e004c123404f814e2c2a00ec3730176573c0ae856301fe527c4b2827b003a42543bf8275009e267c8e189b2809f378407a8d1a802f042c0448017198e21ac652804f133e004c65b95790536306c4058563003a57643bf827b0fe63232027cca510d6042c65a836d009e207444888570dde32fc121836d02360574182896512e2240449384f5017a32f408382d722c9013e1d295791325005e0858089002e1c4465295e512e2249c4b391430fa616940a295a1196e45bc35a81590261005e08580890fa602cc0cb8ca5028a0e548fa95a1266e4dcc3a587450566005c0d98cc10f4a49cc1ed804f0c4506ce28780bd25c10516af28971124e25a48c8897312ca24043e98cb506da0794015877b04f2056464691a9028a306a0cbc10b011257944b8892712ce450c3e985a5196e45bc0ac83d30d6a3292044ccc9032e384c6e780b3174a01f642b859d10d61c4427293650a96022403e4197832e382c05a8ba4832f362c0c9c45509760dcc062824f02c23c3c2998492832321b4971405d832201720b7c55f1055052605e81968027267c009407590ee01d2095c221047903be3e1814881a3500406e40a3832606ca04dc0c9025500b60c7802c812302e40484005842a001203ec07d0421025eb018206812b1e4c3cc806c812712e413a408f8e1e026a036c1fb039a20e2013c06d004e025c8d9817f02e202f42de808f012a2fdc59f8be916e6045c2b38c1313e659846008bb707fa024c2c585890711025604b91b302fe2e5c0bf8095017a028a04ac097004e01b4047817f02e227cc2ba824d043a2e7459585090ace045c5c895d5012716c43de85371555023e8d9817f02e205ec2d880bd0b7a2c840498b13160a27cc2ba824d043a2c5c5868b9d07fa1ef408f80d1155501b60bf817b161603bc04a90eb012e05ec8d9817f011e2d1408b8377004e025c8d9817f017a0c340b7827522f248842c2858f0b2201b41db85eb123e248424789412322485c5f48bdd177a49344d0406d812e05fc8d9802706ee0bdc0b7917904ea0c3408b85b504f206ec2b3806d242e3a9c7a288b9117a58dc8dc868b0dde123c7aa91fd0b9219240ea87691e7a04443048bb683772f9c5f48231177905be1868117118e464490b8b96812b025c0bd91b302fe009c05e84e313e64a740b7808f173a06ec5ac8c13146e550404a8f5283770bdcad78b4e82df025c271929d02f646cc0bf808f004e05c405e8b3f166a2ccc5ce8b252a82551a013c16f02fe27cc402817102f602f40138b81166a2c5412d8bec804f025c0bf817102de27cc8d987d3004e20140738b7710a62e6a0b7c17f02e205ec05e85bd01262e8c10c8b2a812f025c2de816f16e603ba0b7c17b02e202f40b78e0310f621fc12f8cef19e23084188923306ea06ea12fc0bd02de380c43d887f06ee382429d92331c1505be43f80bd02e205ec65e8e0902de31520ddc5bd037636cc6da8cad253205bc701402782e205ec6fe89f3197620145898bdf022e009c5bf425b822e009a032c0650051017699a805c839f073c94342559d923b2c4148ec68307166c2cc825503063c020ddc7e51831026e20586650375017604d805d005109567918f210b3d094e7768eef0b3d06ce31a81b283171f1c0c54251893a1192127d09512ca23244a38f770a4e4972100c86b040108162dc82db05c64624390820483d721ac0f5424d90ea597a087c10f161d06560ca9306849721ac26f401382ee004a0f5c71103d64cfa124cdf52b9e31442be817720ea004cb258d1d1b860e6c7dd411d90d642b450891170fa21c4416140f586465a3a04cc80b09d205541b485a50aae40e4277915701ea259484a890d0a5a450482683490696026408e825305564344a37424782ee2e8a08acde11c2238246c48155022909165d28b0b276e2e420f6c5570ac631620acc77f236e24d2009c7cf0b72049c05990750afa0c940f6886b25d21c24346915d02b2004c17d4243983605dc59542419bea32e462886971ba508fe0538b42834f1d047c485c6801b069c0064197832e00320a0c141001908f6338800c833f067c006401f803e0032094c12900190246048800c80df01bc0064207840e003211dc9a900190816102800c80e301c400642398bea0032119c529001907f60fe800c846356f4006422f8d9a0032116c23f001908ae122800c8453092400640b981720032112c23b001902ae055800c84430a3c00641a183420032054c0a9001901ae035800c843b1e6c8c340b7816e003210cd29902de2e7210bd095123a1dea05ec0bd001907961b684008007236c00141b38d5606ca035c06b03c905060358140842701ac947419f80d6067a0afc06b02bd) (q (ReplayFast.packedGroup 6 0xbe0538b9900722e940138015008a2e8c3e3802f2072549c7568b9d161630f425d81270c9a2e6a017c0a7001a2e9c0138039174a2e640178b2b1caa163c2d2896512ce36dcb1b894101821bbc00e87f101ea040c8ee8b97261a013cadb8b9d2d0a1e82027c027014e0e943c5802f802a029c0228ba30f8e00345d38039174a009c059816b025e0e4c91b8b0b018205744b2897112864564493801d0b1a1fdc5cd8b45011e033c19187cb05f20ac40174045814e00345d38039174a009c02292848073009c05380150166013c0b580391be22caa027c0a700a6029c585804f10ea2e8c0068ba70f62009c2d193a124e225a45c989730fba1dfc11d404f814e2c2c013800d174e013c5d187b1017a2e642d193a124e225a45c98973013e463a027c0a7009e014e05e8b98809f029c0278b9b004e00345d388510039013e01380a7001a2e9c059889f173a40e44b8892716160054027801d0fee2d1201cc3250071013e43a87f3011e025200ac00d004e005405380b3003a2e9c5c88ba300a620044db84150ac20c1cb0895890fc212dc595804f23ce07943bf864902d604445a28279107646a4585876b02560734040864101a6273a029cba71746105495488490093077c5954015804e0034053801500a615bc2878055004e003400a80a701662e9c5c88ba5009e53cc2d2855f0ac6274c5cb8b0b22fa19e41f485c5173212dc25d8b9b0b6e07cc2028049228d015600a8027014e003402780530abe158c95e879d236e2c4a029cb9d0aae013e5d38b912cfe2e92022c3750039005643a80b3074a029c0068231022220f441c801d073a20541538203008a05ac0af8039002a2e9c06b81471e9d0116059889f004e0e940538875022220f441c80bd037e20541018231003a0a9c401800d073a04ec41281ed174e3f9c80c901b0b8606344b29159108a45544218a850f6e433a013c0a7004e2e7a01cc57d10ea044cb2a85dd0bda01b2017c0970342013a013c0a7001a009c5d34017931610342a7962d03c5003601c816d007200bc00b800d016a06f201cc017173e00be006801702f602f40b885af02fe05c4595800d02fe02f41d28ba3027a2e62006c01701660034009959f1c45004e4358082801b005c059800d060200bc01c867b1a460c0c186801318b500e600680b3060200bc43587c3002e0b4c97487f918b601e42b7877f133e385c00e8ddd2bbe0d6c1b389bf1ffa42541cc9179198500be43587c30aea49e40f487fe801b21ac00b80390026267c00e802f02fe2e4c00b886b0072004c4cf801d005e15d4059927903d24ba43cf804505c60b8416d817f02e20a6cb309591245e565c06a82c1104a0d6c405800d032220640db805304f20ebc48e890d0112017c04580910086073c02a408984460d2c0aa8b2a80a725e45a2400d8e121d1c3aa800c808b21ac3e18201292e1774a07861f0eaa0342017c02f1bba0e641ad81aa8073005c01c816b02f641d46618dc91252377440e804510ae383a022c0171b92348c00e82172c9d00e600b804502fe00e405a8e04807301140bf8017016601f4707816d00723724661836f18b6014c04985791bf1014e00b80b3008a01f40bf8e0f08aa1f0c435816d005e464c3778dc919860dbc62d83a500a6024c13a8df9119245744a383fb065d014e00b80b300fa05fc707816d0073005c01c8cc2808b1f0c00b8b0b173e02f4acb81712b1a56445cc8b9b16562e5c0498039818a0072017cc5b1986547c6ee40178112005c0b5802f0602014c8d4845b003a00e402285631615011615380451725014e017801702d602241d280b3025e0e640b4809b2b86120c22d91f52b42470c22082b3066e0b743a580a103c2014c0d0821a8137005c9818089174a005c1cc802f060205ac04d835b01b603bc05b804481df158c2b08c5e81b721ac0d5801c813702245c9402f811200bc5c9809b016f0d9c00e409b8072022401795bb0072022400b816b013657344b88927076602dc182831101b604745c840db81122e8a05bc01702d60224585409b8abe158c2b08c5318be1f0c85d4039821602245d2402f802e05ac044809b174a026c40e85b9002e0e5c017850f044e54ec0779307017a448a017c01708b60e5cae185a5013602240f685c312e2249c05b80ff25624c1c388870d0e9621840179237033242cc050402f803a0e5c241881d074a02cc06d812d057603e42ef8b45005e087c01c81290282014c0b440ff92d225cc22d8483054a0e5cae183a50aa21eb43e794f502d2036c00d80ff014225c4493896512021c4400e836d05a20edc12c8ff081ff37349c78dc681f31e943bd8f1f029902de11295c2811305b400b40839022246441b404f844207f406e80b901f100760538b76802f042c0448017003a013c05b8d830216022400b801d009e02dc05d80ff01060e944358711110503fe6c4881d10ae360a05bc0bb0e4602dc40e8b7702b603fc6c487c310d622443778d791b020b5c0838831023e12ec6bf8ead0cf2457427b896512e240941808901124e0edca1282d881ff0d8c1b7824b1b9902de08580b3074a020c3e1886b265220640e280a7172609140bc830105a5020e65480bb1bc22e8cae7817718bd013e00e810b0112005c05d83a506e6013c1cd8131091a031404180ff016e2e8a07fc86b1eea02d406a408386e6) (ReplayFast.packedGroup 6 0xc8c003925f003100b600d8e01173d001e191800680530c940c54025872a568427380a326e5008e00e827f0037003405740198aea072c03a879300d5004634f81b8801f219c5734009816251dc52240078f8e15d43ff400583020014059886d0f8616e400482bd000e072410640078012001c43687c30022003c205885f0322002c2684011801a21b42ba800702fe0044003800d02fe0a84191830100322e52008c1cb054100260088005079e0022008c86d000e08a45734009800a00242ed94c6801300240bf8011003600941808023172900960b880b30736076a011c0090031006e006834480330034057817102f605fc00b8b2b173602fc00e40118012001c0bf80b3001a21b4150871b06460974106400990da49bc2ba8171000e05fc00687c327f2002442f91930016006407b839a80131f0c436857527f226c41f8801b098249bc0b8800702fe001400687131216127425082a1003a004412e832303ee002440e84d1004601845ca8021ab762e92004c7c30012137a008c5b9006100261cd8e6116ca0022007c005016621b43e182bd0f2a074a003c02109820014059886d0aea173c008800f01ba0274012802d008e00a412880332c0e001a016c04101ba1f0c2dc82bd0f2a074c06895ff0c9e11f44a64029804a008400780dd10da15d400693f920fd0096010800f01ba027443687c32326064440d8236803306442ce817f0166003443687c30aea09743ff81f9041a18e400c400f90da15d42e78021098205fc00280b3001a1f0c30f80250ffe00a40c8820d1032206c0db81f1001e02f40cd4029800a15d4436861f0b9e008426085b900524fe426e849d215600c2014c0050aea1f0c43680250ffe187c00885cf004213040c0817f016600342dc802909fe11acab481c7064607c438a87a900b600b40b8804d0392207442a862509560a247b18fbf1f4a55dc7f0402d8b7215d43e1817f0022003443685cf005213fc02d85750f8621b401287ff000a00a4ab48323002206040bf886d0b7205c40268123103a21540764029802221b42ba85cf02fe16e40164025800a187c008886d0aea173c01084c102fe02cc00685b9004a19a433f820d0d5a00a401684fe805312740184025800a187c43680b303de1fb42ba85cf0042130400687c3036e08e42f3820d0f4601440339068802321b42cd84df06c60044773817f001a0a240bf8084804306040bf80050166003443687c30aea16e4a0785cf0036266403486d709fe204429192e50f2601ac965848122721904074819b089a00dc0a3859f0a2a02ac014804308120cbc1608021006a2e540e8827f047d00861298ec5039e3af200dc86d0aea1f0ca078005016600349fc86d70f2607fa00bcb0b022e046c596400780820342002c17f261e1e7c90680b3001a21b43e185750b7200140038025041619a433a832303de06d4106804103ba00f42899189056e005c00d8021081e04949fc803880831aac34f80dc807b21b4059879f004a19a433a820d03de4c3c1058007241a00342ba81dd0e3646249fc834d00731b5c06e402582f6001c002879f001a21b43e18575004a064402090c5227647d42ee85df027d009600380050f3e0034436881d1036009443685750b9e206c40e859b000e0014987879f241a02cc00685b910aa0ef40228039007901161de85b90dae0c5c1028283276501060068191218a239403185dd01a100f6068839b0c2a222201cc5b902ca03449d9861504190096a4b88e500c60342003d30f0f3e0034025400590da00343cf80b303ce19fc987867303de0ef41508667041a15d490690630dae1f0c2dc802501ba001c01e8013000a14940264025813a049200ac1df161600e42d2883f002a00945c88b2b015e056c0e08c4a807316944028825074a16f441f80e7020a00e43e3832516560034057934b110e2e4c936815b0efe192a01cc0e7250a2e8a004c59b00120d62009c0130a1e02f4020402fabb62f62009c22b133200f405e818f0b36166428985430a7200bc2268449263619f40eb81f5045a1ac401c80e10152004a01cc03927aa129410440398156004a017c0bd0a8614e4922844701e611ac01d818f0286266401e84110a2a02ac014840900ae55a486685f91c3a061c0c480391d6e3aa4399802e80730034057873302ea3c92017c69508ba23ac44e86bd04aa060c0ea9430802f1fd42a982df010d004e2a385430a2a0192006c013007200bc00680171bea05fc6f78045197201ec1188df2802f003401c802f002e37dc0bf8def0b4a004c00e80b302da05dc65c8c5100f61ebc6f9896500fa267c84a8deb2c9e370a00bc8050026007401c802f001a02cc0278def0b4a011465c815b071637a4a018deb02ee314434987af1b86259484a8c7d04ea1bbc0608016809f05fc0174013807200bc006801302fe37ba009c00d0072374c00e804519720dfc059807b1be6013c6fb801310d60922027c039001a01540278dec80ab003401c8045197200bc03d8df3016605dc44f8240809f00e40068dd3008a515c65c404582da00ba01cc17d005f0034013c01f1729003605e8027014e00e45d285a5001a2e9c4f389eb002a1c8c5cc802f17260dac9a5835b24e204145958a3b034a2e8c0b586bb0d6e0c043e38b0b02320574a86830d0c062e5c4b485310f6e1eec940893b02dd)))) (q (q (ReplayFast.packedGroup 6 0x2600d8ba700322e8c0048001002a008c02791010f362e740059038804700545d38535001725948ac800a80332e4c00a8ba7004e02f493885a3173100560068b9e801300240b58b0b00322e8c5d3800d004e2e4c1888569101e0dac9098b9f259e00cca85400980322e8c5d3800d004e00240118b2f17862d2417b8561061e15043bf8015021d008e0048ba700322e8c006929313a645f40128b9d2072008a012cba7001200645d1929313aa249c4e789730f62009c0128b0b035e475c3fb8b28804b46dc3bf801b0f222d12010d2b50f4e2ce200fcba7001a2cb45d49457176500665d3800d004e2e7c00d8b93168a203c1b5828100322cac0b58b0b073e17ac37a801c80330004a2b80178a462e7200acba7001a009c5cf801b17262d1481c828106d646ea006cba701ca00340578027172605ec5859179119a2754005d3590039000600a8b91003e04d4000800b002e0064023401780160154012801f004e0c145d280052a3e2f0c01088c28017009c02a836f004a007c000813500160014023400b803e009c1828001002a04d400b8ba517461ed4023800b266e0a9416a8901135e40f49c78167173900960008b2b003e009c1828001002a04d400b8ba706e22e94a7989cf1206474440286550062454200fc027174a2c2c00f805d00c22c2a00fc0011656009400f8061004e2e9400d804d1725009600f8ba3001a02cc2be87c300c216e440e8055004a2e7428791b7297e089c0ad803f24c24dc4090922700b24b84052814f25b20eec119402580c20154006815b004e40e44b3894112ca42542ab8ba50b4a00544f58b910036279c5cc801d051200bc81d96130992011435c8073034e11bc0a881530186189c37885ff07c1007e030817b002a009c0008ba501762cb400f802a802b00045958051002a00145d3802700a200545d28025001a02bc02985750f8e1ae400e828913fa198c37a83011336498c39d402580a200540028ba70efe00a400680af00022e945958b990b560092014c0510efe00a45ce80150aea447c0a44029974a00540068051015e00142d4800116562e9c0298025900a1ae4283801c802b00345d280270002011c09a8b9f002a2e9c012877f004e2e945cf85a500ae01440008047064a049c3e385b900da57344b3914322de016c40e8395224a42cc15892d900fe067a012c027174a2e7c02b80510002011c19281270afa1f1c014868d236e4ffc0338063173a01b4012806a80af2e7c0008047026a009c5d28015174e009c5d280510f8e00040238127064a16e403695cd12ce450c00685a50afa01a43bf916f00b60e54ad0955905fa513c02b80ea80db155c2af8b9d009e143ca5f81630f0101a6028800d004e2e940008047236e2e742ab806900d7008402d8099165501a61ca869080b7009c5d285a5000200845e2805b165d01860bd8b9e80bb00545d3405b81f62dea02ac001165501465d1800100a22c2c0bd81a88033009c00c8ba480a3000409a80470b7a02f406f4045900e1e140ce4001804e05c45cf8ba502d62c2c000801b02ba25c44939669003900065c88027008a0004006816b161601445d285a5008a016c1b191d502ba25c449380b900c2017402a876080c305ac0b880b9161601445d285a5008a016c1b191d5016604bc109962d017a0182000c171001a018c000405b8ac6017c985405586020a241dc4045803a2e941ad805102d62c2c0ae896b133a05c40228b93174e003400d8289072601540294045961605744b29159008901460b88b9e808b04cc00d4037a3764992011c0bd0295007e3bf8047236e2e743c481ac803303945d1817b2b322c2a005cba302f62c2c2b4800d0b7a0d8c0078027062205c400d8037167e16cc08b8b7317ee008c5e4881d072a2edc00f8b8d0f6a1b2c4d28987017e006448e89210b1605443b98c01055a25cc8c88905001623fc4a784cc8047008c1f74037804e2e8c0b88037072a2e8c0bd80ad161500de00d817b16160114acc85bd02f62c2c0288b9d0ad600da028c31100b62dccab380bd177d01161b1881d008a2e7400e878902f62c2c2b485bd04fe01444c38b2c80a31e245b9806b017a2eb2022c17b002e2c2c18885bd008a2cb45bc81a3017e04e45d7404582f62c2c00e827f165627ac4f38076801f05c400785bd008a01a2007c00f02e200344e5800f174616f40068051008a06c2028c5bd04fe2dcc0228b80801f009c1b1801b02f62c2c5d183110ad2003c359920d0efe219c7ed83b70f5a2484491917512e6267437787db0e7a194425b9383009d0136028804c8023003c906861710ce4824008925280d70e143da830b0ad2045c81e8fdb135e4254480816104ae032a017c58f0b0249d481d401f803e00ba004c01f001101a600f80d880cf007ca424065803e0a82031c01f110d018600d8b9f174a2e642678b9280bf0034144405b965a156c5974055803e209437d86ef03290106248804080a30dbca55404f814e2e5a026c4e906d205541ad880b02f20a04ae79181212a243407e9140808f007c0c2400b89ae2ed42a18f0d1dd6002c840404590ce01ba021c39306ad00f600f803c808309fc98c403d866e066201cc86325ca204457388370c2e1e4c05981d2806f2cbc0668b2c806b1d449ea40338e6e006a018c2570039006608d827f09ea0db48f6400790ee) (ReplayFast.packedGroup 4 0x129c9b380350026043400f4003817a005400080091022000c0088023025e02e401040238016009c05e801880430e6450892bb042614542534011817a005400580010012003c43280270202004200ccb99173e2e4400d84590039000e00c80bd002a0004004800b001e21945c988110b720234280800301ba08bcaba803b1dfe007c1a1839921de3bd2001c0010012002c0078865017a14040468019002a055c0068ba3004e0c4440885b900ca071c0108fc71f323fac025820f03ee400c7a38fb1084218b406388cf1eda000c8028eff29cd008600080090016003c4328279017a02340068ba3004e0c440108037173d008600080090016003c43280bd0a02023400c800d1746009c2b48b9306ce0cfc1a0833d17022e1c5c18ed92395007e01d8f0d067a3bfa00cc225001216e400088110d5e089c006823510764f8c0684015826a011c005c00d1746002400085bd02e2002c4ee80bd16e627ea008c9ff13de280c4f1845913f5003e0068ba3004e00040048ae70d6602cc5cf801b00de01c45cc86ef0992017c79b400d804e0004004800509821acc97286ef00722e7c00d8b9b005a010400e400b801e0042004cb9300322e8c5d3800d004e0004004800b16162e7c5c88173002d002e004801917462e9c00680010a4605ac5ce8021003d)) (q (ReplayFast.packedGroup 3 0x122002c009174600040018231015e00245d18b9f000a2e9c00380f102e22e44595805f23c9001e000800300122e8c06480f102e2001c1cf8b2b13fa0072004c0bd001205c40714009835205ac58585690012013c0138311173e006c29a8b630ca2132c8d38969173a4e9429889731276109428c91ac80132c2c0048027174e006ca49801c801302f458580010006009c5cf83112b86120c3e988170192196c193801914224aec01e82b302122e6400d86ab006a075c29c84c900be113c77d820f1dd5000e0018b0b001600345d1816b0351000e0118003017a005400080090016003c4328b9310220e640978a112576) (q (ReplayFast.packedGroup 2 0x16f481c896511da250c0039119001a011c0058b2b0cc60072006c0010006205c91b8043174e007402f80c104460dd413b4007972200245d18001000600142de903912e2249c4b289430036001c0058b0b008e59a4ad88b8e801702f40048ba30002000c118816b174e00e40e14007800a40e44b281732372) (ReplayFast.packedGroup 0 0x29c01380091746000400b801b00122e8c0008003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32583 : (runProg 6 (evenMask 217) (s32583,get4 s32583 0) p32583).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1910 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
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
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6425 := (m.poolC false [20, 39] [40] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h64 h70 h78 h80 h87 h90
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u94 := (R u80 (R u78 (R u70 Z711 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32583 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3104,(R (R Z7781 u64 64) u94 94),(R u1 Z3 1)⟩,⟨Z1025,(R Z4032 u8 8),Z1025,Z1025⟩,⟨(R u43 Z1802 43),(R Z4887 u8 8),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2526 49),(R (R Z5624 u26 26) u90 90),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z185,Z3308,Z185,Z185⟩,⟨Z1219,(R (R Z4421 u26 26) u90 90),Z1219,Z1219⟩,⟨(R u70 Z1979 70),Z5042,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2675,Z5816,Z2675,Z2675⟩⟩,⟨⟨(R u80 Z399 80),Z3572,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1413,Z4724,Z1413,Z1413⟩,⟨Z2099,Z5310,Z2099,Z2099⟩,⟨Z2807,(R Z6582 u94 94),Z2807,Z2807⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z3795,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1587,(R (R Z4818 u8 8) u87 87),Z1587,Z1587⟩,⟨(R u45 Z2299 45),(R (R (R Z5513 u26 26) u87 87) u90 90),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2947,(R (R Z7256 u64 64) u74 74),Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u109 Z3151 109),(R Z7822 u64 64),(R u65 Z28 65)⟩,⟨Z1041,Z4108,Z1041,Z1041⟩,⟨Z1854,Z4929,Z1854,Z1854⟩,⟨(R u113 Z2558 113),(R (R Z5644 u26 26) u90 90),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3339,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1252 u87 87),(R (R Z4458 u26 26) u90 90),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2028,(R Z5217 u22 22),Z2028,Z2028⟩,⟨(R u113 Z2712 113),(R Z5994 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3616,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1447,(R Z4749 u8 8),Z1447,Z1447⟩,⟨(R (R Z2203 u74 74) u110 110),(R (R Z5344 u26 26) u90 90),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨(R Z2839 u87 87),Z6674,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z922,Z3831,Z922,Z922⟩,⟨(R Z1623 u87 87),(R (R (R Z4834 u8 8) u26 26) u90 90),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 Z2330 45),(R Z5543 u87 87),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2993,(R Z7467 u64 64),Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3232 u64 64),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1128,Z4234,Z1128,Z1128⟩,⟨Z1880,(R Z4971 u87 87),Z1880,Z1880⟩,⟨(R u113 Z2614 113),Z5708,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,Z3439,Z300,Z300⟩,⟨Z1360,Z4570,Z1360,Z1360⟩,⟨Z2055,(R (R Z5241 u26 26) u90 90),Z2055,Z2055⟩,⟨(R Z2759 u22 22),(R Z6316 u94 94),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u80 Z596 80),Z3672,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1470,(R Z4783 u8 8),Z1470,Z1470⟩,⟨(R u107 Z2230 107),(R (R (R (R Z5418 u22 22) u26 26) u87 87) u90 90),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2866 u64 64),Z6824,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z985 u87 87),Z3874,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1660,(R Z4852 u8 8),Z1660,Z1660⟩,⟨(R Z2457 u16 16),(R (R Z5587 u26 26) u90 90),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u107 Z3028 107),(R Z7577 u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3263,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1159,(R Z4358 u22 22),Z1159,Z1159⟩,⟨(R u109 Z1930 109),(R (R Z4989 u26 26) u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2659,Z5753,Z2659,Z2659⟩⟩,⟨⟨(R u70 Z383 70),Z3505,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1391,Z4636,Z1391,Z1391⟩,⟨Z2082,Z5272,Z2082,Z2082⟩,⟨Z2780,Z6438,Z2780,Z2780⟩⟩,⟨⟨(R Z749 u16 16),Z3737,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R (R Z4800 u8 8) u22 22) u26 26) u90 90),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u43 Z2248 43),(R (R (R Z5442 u22 22) u26 26) u90 90),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2884,Z7110,Z2884,Z2884⟩⟩,⟨⟨Z1003,(R (R Z3992 u8 8) u22 22),Z1003,Z1003⟩,⟨Z1749,(R Z4870 u8 8),Z1749,Z1749⟩,⟨(R u113 Z2509 113),(R (R Z5605 u26 26) u90 90),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3077 u64 64),Z7663,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u45 Z3113 45),(R Z7788 u94 94),(R u1 Z9 1)⟩,⟨Z1029,(R Z4044 u8 8),Z1029,Z1029⟩,⟨(R u107 Z1819 107),(R Z4896 u8 8),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2530 49),(R (R Z5629 u26 26) u90 90),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z189,Z3315,Z189,Z189⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R Z4426 u26 26) u90 90),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u70 Z1988 70),Z5056,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2679,Z5837,Z2679,Z2679⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z3581,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1421,(R (R Z4737 u8 8) u87 87),Z1421,Z1421⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5328 u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2815,(R (R Z6599 u64 64) u94 94),Z2815,Z2815⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3810,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1591,(R (R Z4822 u8 8) u87 87),Z1591,Z1591⟩,⟨(R u45 Z2307 45),(R (R (R Z5518 u26 26) u87 87) u90 90),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2958,Z7399,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3176,(R Z7842 u64 64),(R u65 Z34 65)⟩,⟨(R Z1065 u22 22),Z4192,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1862,Z4943,Z1862,Z1862⟩,⟨(R u49 Z2577 49),(R (R Z5650 u26 26) u90 90),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u70 Z276 70),Z3357,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1276 u26 26),(R (R Z4464 u26 26) u90 90),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2038,(R Z5224 u87 87),Z2038,Z2038⟩,⟨(R u113 Z2719 113),(R Z6102 u74 74),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3620,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1457,(R (R Z4770 u8 8) u87 87),Z1457,Z1457⟩,⟨(R u43 Z2213 43),(R (R Z5350 u26 26) u90 90),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2844,(R Z6708 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R Z933 u90 90),Z3847,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1627,(R Z4838 u8 8),Z1627,Z1627⟩,⟨(R u45 Z2335 45),(R Z5548 u87 87),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z2997 u90 90),(R Z7511 u64 64),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3237,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u70 Z1137 70),Z4246,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1885,(R Z4977 u87 87),Z1885,Z1885⟩,⟨Z2628,Z5716,Z2628,Z2628⟩⟩,⟨⟨(R Z323 u8 8),Z3464,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1368,Z4592,Z1368,Z1368⟩,⟨Z2063,(R (R Z5245 u26 26) u90 90),Z2063,Z2063⟩,⟨Z2764,Z6386,Z2764,Z2764⟩⟩,⟨⟨(R u80 Z609 80),Z3686,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1489,(R Z4788 u8 8),Z1489,Z1489⟩,⟨(R u107 Z2235 107),(R (R Z5428 u22 22) u87 87),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2870,(R Z6852 u94 94),Z2870,Z2870⟩⟩,⟨⟨Z990,Z3880,Z990,Z990⟩,⟨(R u80 Z1670 80),(R Z4857 u8 8),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u80 Z2479 80),(R (R Z5593 u26 26) u90 90),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u107 Z3037 107),(R Z7600 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z150,Z3294,Z150,Z150⟩,⟨Z1163,(R Z4380 u87 87),Z1163,Z1163⟩,⟨Z1944,Z5007,Z1944,Z1944⟩,⟨Z2663,Z5763,Z2663,Z2663⟩⟩,⟨⟨(R u80 Z387 80),Z3521,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1395,Z4676,Z1395,Z1395⟩,⟨Z2087,Z5280,Z2087,Z2087⟩,⟨Z2784,Z6466,Z2784,Z2784⟩⟩,⟨⟨(R Z776 u77 77),Z3760,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1575,(R (R Z4805 u8 8) u22 22),Z1575,Z1575⟩,⟨(R u43 Z2252 43),(R Z5483 u22 22),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2888,(R Z7136 u64 64),Z2888,Z2888⟩⟩,⟨⟨Z1007,(R (R (R Z3998 u8 8) u26 26) u90 90),Z1007,Z1007⟩,⟨Z1768,(R Z4874 u8 8),Z1768,Z1768⟩,⟨(R u113 Z2513 113),(R (R Z5609 u26 26) u90 90),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3089,(R Z7733 u94 94),Z3089,Z3089⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3134 109),(R (R Z7795 u64 64) u94 94),(R u65 Z20 65)⟩,⟨Z1033,(R Z4068 u87 87),Z1033,Z1033⟩,⟨Z1837,(R Z4900 u8 8),Z1837,Z1837⟩,⟨(R u113 Z2550 113),(R (R Z5635 u26 26) u90 90),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z193,Z3319,Z193,Z193⟩,⟨Z1242,(R (R Z4436 u26 26) u90 90),Z1242,Z1242⟩,⟨Z2017,Z5198,Z2017,Z2017⟩,⟨(R u49 Z2686 49),Z5860,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3595,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1432,(R Z4741 u8 8),Z1432,Z1432⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5333 u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2821,Z6634,Z2821,Z2821⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3817,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1605,(R (R (R Z4826 u8 8) u26 26) u90 90),Z1605,Z1605⟩,⟨(R u45 Z2311 45),(R Z5527 u87 87),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z2971 u26 26),Z7429,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3189,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1089 u87 87),(R (R Z4204 u26 26) u90 90),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1869,Z4950,Z1869,Z1869⟩,⟨(R u49 Z2590 49),Z5664,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u70 Z285 70),Z3412,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1292,Z4492,Z1292,Z1292⟩,⟨Z2046,(R Z5232 u87 87),Z2046,Z2046⟩,⟨Z2731,(R Z6186 u74 74),Z2731,Z2731⟩⟩,⟨⟨(R u107 Z558 107),Z3639,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1461 u90 90),(R Z4774 u8 8),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u43 Z2222 43),Z5372,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2852,Z6781,Z2852,Z2852⟩⟩,⟨⟨Z957,Z3859,Z957,Z957⟩,⟨(R Z1647 u64 64),(R Z4843 u8 8),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5561 u87 87),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u43 Z3005 43),(R Z7533 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3246,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1150,(R (R Z4262 u26 26) u90 90),Z1150,Z1150⟩,⟨Z1889,(R (R Z4981 u26 26) u90 90),Z1889,Z1889⟩,⟨Z2645,Z5731,Z2645,Z2645⟩⟩,⟨⟨(R Z347 u87 87),Z3489,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1381,Z4608,Z1381,Z1381⟩,⟨(R Z2074 u8 8),Z5253,(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2771,Z6410,Z2771,Z2771⟩⟩,⟨⟨(R u45 Z631 45),Z3707,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1507,(R Z4792 u8 8),Z1507,Z1507⟩,⟨(R u107 Z2240 107),(R (R (R Z5434 u22 22) u26 26) u90 90),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2874,Z6863,Z2874,Z2874⟩⟩,⟨⟨Z994,Z3884,Z994,Z994⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z4861 u8 8),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2490 49),(R (R Z5597 u26 26) u90 90),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u107 Z3045 107),Z7620,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3298,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1167,(R Z4392 u87 87),Z1167,Z1167⟩,⟨(R Z1965 u6 6),Z5016,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2667,Z5779,Z2667,Z2667⟩⟩,⟨⟨(R u70 Z391 70),Z3546,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1403,Z4692,Z1403,Z1403⟩,⟨Z2091,Z5290,Z2091,Z2091⟩,⟨Z2791,Z6486,Z2791,Z2791⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z3764,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1579,(R (R Z4810 u8 8) u22 22),Z1579,Z1579⟩,⟨(R u107 Z2272 107),(R Z5499 u22 22),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2892,(R (R Z7144 u64 64) u94 94),Z2892,Z2892⟩⟩,⟨⟨Z1017,(R Z4004 u8 8),Z1017,Z1017⟩,⟨Z1778,(R Z4878 u8 8),Z1778,Z1778⟩,⟨(R u113 Z2517 113),(R (R Z5613 u26 26) u90 90),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3095,Z7745,Z3095,Z3095⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 Z3143 109),(R Z7811 u64 64),(R u65 Z24 65)⟩,⟨Z1037,Z4092,Z1037,Z1037⟩,⟨Z1849,(R Z4923 u87 87),Z1849,Z1849⟩,⟨(R u113 Z2554 113),(R (R Z5640 u26 26) u90 90),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3325,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1248 u87 87),(R (R Z4448 u26 26) u90 90),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2022,Z5204,Z2022,Z2022⟩,⟨(R u49 Z2694 49),Z5866,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z521 43),Z3602,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1437 u26 26),(R Z4745 u8 8),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨Z2175,(R (R Z5340 u26 26) u90 90),Z2175,Z2175⟩,⟨(R Z2835 u87 87),Z6658,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z3825,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1617,(R (R (R Z4830 u8 8) u26 26) u90 90),Z1617,Z1617⟩,⟨(R u109 Z2322 109),(R Z5537 u87 87),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2983,(R Z7455 u94 94),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3208 u94 94) u110 110),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1122,Z4216,Z1122,Z1122⟩,⟨Z1876,(R Z4961 u22 22),Z1876,Z1876⟩,⟨(R u113 Z2604 113),Z5682,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3432,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R Z1302 u90 90),Z4520,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2050,(R (R Z5237 u26 26) u90 90),Z2050,Z2050⟩,⟨Z2748,(R Z6218 u74 74),Z2748,Z2748⟩⟩,⟨⟨Z579,Z3652,Z579,Z579⟩,⟨Z1466,(R Z4779 u8 8),Z1466,Z1466⟩,⟨(R u107 Z2226 107),Z5399,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2861 u64 64),(R Z6797 u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z970,Z3864,Z970,Z970⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z4848 u8 8),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5578 u87 87),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u43 Z3015 43),Z7541,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3258,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1155,(R (R (R Z4317 u22 22) u26 26) u90 90),Z1155,Z1155⟩,⟨(R u45 Z1904 45),(R (R Z4985 u26 26) u90 90),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2651,Z5743,Z2651,Z2651⟩⟩,⟨⟨(R Z352 u87 87),Z3496,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1385,Z4624,Z1385,Z1385⟩,⟨Z2078,Z5265,Z2078,Z2078⟩,⟨Z2775,Z6425,Z2775,Z2775⟩⟩,⟨⟨Z738,Z3719,Z738,Z738⟩,⟨(R (R Z1517 u77 77) u94 94),(R Z4796 u8 8),(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨(R u43 Z2244 43),(R (R (R Z5438 u22 22) u26 26) u90 90),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2879,(R Z7086 u94 94),Z2879,Z2879⟩⟩,⟨⟨Z999,(R Z3974 u8 8),Z999,Z999⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z4866 u8 8),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z5601 u26 26) u90 90),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3073 u64 64),Z7650,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨Z173,Z3303,Z173,Z173⟩,⟨Z1201,(R Z4412 u87 87),Z1201,Z1201⟩,⟨(R Z1969 u6 6),Z5024,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2671,Z5792,Z2671,Z2671⟩⟩,⟨⟨(R u70 Z395 70),Z3555,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1409,Z4708,Z1409,Z1409⟩,⟨Z2095,Z5303,Z2095,Z2095⟩,⟨Z2801,Z6542,Z2801,Z2801⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z3773,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1583,(R (R Z4814 u8 8) u87 87),Z1583,Z1583⟩,⟨(R u107 Z2276 107),(R (R (R Z5509 u26 26) u87 87) u90 90),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u113 Z2928 113),(R Z7172 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z1021,(R Z4016 u8 8),Z1021,Z1021⟩,⟨Z1782,(R Z4882 u8 8),Z1782,Z1782⟩,⟨Z2522,(R (R Z5620 u26 26) u90 90),Z2522,Z2522⟩,⟨Z3100,Z7761,Z3100,Z3100⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3105,(R Z7782 u94 94),(R u1 Z4 1)⟩,⟨Z1026,(R Z4034 u8 8),Z1026,Z1026⟩,⟨Z1807,(R Z4892 u8 8),Z1807,Z1807⟩,⟨(R u49 Z2527 49),(R (R Z5626 u26 26) u90 90),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z186,Z3312,Z186,Z186⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R Z4422 u26 26) u90 90),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z1981,Z5047,Z1981,Z1981⟩,⟨Z2676,Z5828,Z2676,Z2676⟩⟩,⟨⟨(R u1 Z408 1),Z3575,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1418,Z4728,Z1418,Z1418⟩,⟨Z2100,Z5311,Z2100,Z2100⟩,⟨Z2808,(R Z6586 u94 94),Z2808,Z2808⟩⟩,⟨⟨(R u80 Z821 80),Z3799,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1588,(R (R Z4819 u8 8) u87 87),Z1588,Z1588⟩,⟨(R u45 Z2300 45),(R (R (R Z5514 u26 26) u87 87) u90 90),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2949,(R (R Z7258 u74 74) u94 94),Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3153,Z7834,(R u65 Z29 65)⟩,⟨Z1042,Z4112,Z1042,Z1042⟩,⟨Z1856,Z4935,Z1856,Z1856⟩,⟨Z2574,(R (R Z5645 u26 26) u90 90),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z233 65),Z3351,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1253,(R (R Z4460 u26 26) u90 90),Z1253,Z1253⟩,⟨Z2029,(R Z5221 u22 22),Z2029,Z2029⟩,⟨(R u113 Z2713 113),Z6002,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3617,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1448,(R Z4750 u8 8),Z1448,Z1448⟩,⟨(R (R Z2204 u74 74) u110 110),(R (R Z5347 u26 26) u90 90),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨Z2840,Z6676,Z2840,Z2840⟩⟩,⟨⟨(R Z930 u90 90),Z3842,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1624 u87 87),(R (R (R Z4835 u8 8) u26 26) u90 90),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u45 Z2331 45),(R Z5544 u87 87),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z2994 u90 90),(R Z7492 u94 94),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩⟩,⟨⟨⟨Z88,(R Z3234 u64 64),Z88,Z88⟩,⟨(R u70 Z1131 70),Z4236,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1882,(R Z4974 u87 87),Z1882,Z1882⟩,⟨(R u113 Z2616 113),Z5709,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z317,Z3460,Z317,Z317⟩,⟨Z1361,Z4572,Z1361,Z1361⟩,⟨Z2057,(R (R Z5242 u26 26) u90 90),Z2057,Z2057⟩,⟨(R Z2760 u22 22),Z6350,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u80 Z597 80),Z3680,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1471,(R (R Z4785 u8 8) u87 87),Z1471,Z1471⟩,⟨(R u107 Z2232 107),(R (R Z5422 u22 22) u87 87),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2867,Z6846,Z2867,Z2867⟩⟩,⟨⟨Z986,Z3875,Z986,Z986⟩,⟨(R u80 Z1661 80),(R Z4854 u8 8),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5588 u26 26) u90 90),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u107 Z3031 107),(R Z7588 u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3291,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1160,(R Z4360 u22 22),Z1160,Z1160⟩,⟨(R u109 Z1931 109),(R (R Z4990 u26 26) u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2660,Z5756,Z2660,Z2660⟩⟩,⟨⟨(R u80 Z384 80),Z3506,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1392,Z4640,Z1392,Z1392⟩,⟨Z2083,Z5274,Z2083,Z2083⟩,⟨Z2781,Z6442,Z2781,Z2781⟩⟩,⟨⟨Z750,Z3756,Z750,Z750⟩,⟨Z1572,(R (R Z4801 u8 8) u22 22),Z1572,Z1572⟩,⟨(R u43 Z2249 43),(R Z5473 u22 22),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2885,(R Z7117 u64 64),Z2885,Z2885⟩⟩,⟨⟨Z1004,(R (R Z3994 u8 8) u87 87),Z1004,Z1004⟩,⟨Z1754,(R Z4871 u8 8),Z1754,Z1754⟩,⟨(R u113 Z2510 113),(R (R Z5606 u26 26) u90 90),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3078 u64 64),(R Z7687 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u45 Z3115 45),(R (R Z7790 u64 64) u94 94),(R u1 Z12 1)⟩,⟨Z1030,(R Z4048 u8 8),Z1030,Z1030⟩,⟨(R u107 Z1827 107),(R Z4897 u8 8),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2531 49),(R (R Z5630 u26 26) u90 90),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z190,Z3316,Z190,Z190⟩,⟨Z1238,(R (R Z4428 u26 26) u90 90),Z1238,Z1238⟩,⟨(R Z1990 u110 110),(R Z5194 u87 87),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2680,Z5852,Z2680,Z2680⟩⟩,⟨⟨Z463,Z3585,Z463,Z463⟩,⟨Z1423,(R (R (R Z4738 u8 8) u26 26) u90 90),Z1423,Z1423⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5330 u87 87),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2816,(R (R Z6600 u64 64) u94 94),Z2816,Z2816⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3811,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1592,(R (R Z4823 u8 8) u87 87),Z1592,Z1592⟩,⟨(R u45 Z2308 45),(R (R (R Z5519 u26 26) u87 87) u90 90),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2960,(R Z7402 u94 94),Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3179 u64 64),(R Z7847 u64 64),(R u1 Z37 1)⟩,⟨(R Z1067 u22 22),(R Z4196 u22 22),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1864,Z4944,Z1864,Z1864⟩,⟨(R u49 Z2578 49),(R (R Z5651 u26 26) u90 90),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3359,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R Z1278 u26 26),(R (R Z4465 u26 26) u90 90),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2041,(R Z5225 u87 87),Z2041,Z2041⟩,⟨(R u113 Z2720 113),Z6118,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3632,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1458,(R (R (R Z4771 u8 8) u26 26) u90 90),Z1458,Z1458⟩,⟨(R u43 Z2214 43),Z5362,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2846,(R Z6709 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R Z934 u90 90),Z3848,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1630,(R Z4840 u8 8),Z1630,Z1630⟩,⟨(R u45 Z2337 45),(R Z5549 u87 87),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z2998 u90 90),(R Z7522 u94 94),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3239,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u70 Z1140 70),Z4248,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1886,(R Z4978 u87 87),Z1886,Z1886⟩,⟨Z2633,Z5720,Z2633,Z2633⟩⟩,⟨⟨Z335,Z3465,Z335,Z335⟩,⟨Z1369,Z4596,Z1369,Z1369⟩,⟨Z2066,(R (R Z5246 u26 26) u90 90),Z2066,Z2066⟩,⟨Z2768,Z6394,Z2768,Z2768⟩⟩,⟨⟨(R u80 Z610 80),Z3688,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1490,(R Z4789 u8 8),Z1490,Z1490⟩,⟨(R u107 Z2237 107),(R (R (R Z5431 u22 22) u26 26) u90 90),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2871,(R Z6853 u94 94),Z2871,Z2871⟩⟩,⟨⟨Z991,Z3881,Z991,Z991⟩,⟨(R u80 Z1671 80),(R Z4858 u8 8),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u80 Z2480 80),(R (R Z5594 u26 26) u90 90),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R u107 Z3041 107),(R Z7601 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z156,Z3295,Z156,Z156⟩,⟨Z1164,(R Z4382 u87 87),Z1164,Z1164⟩,⟨Z1949,Z5010,Z1949,Z1949⟩,⟨Z2664,Z5766,Z2664,Z2664⟩⟩,⟨⟨(R u80 Z388 80),Z3525,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1397,Z4680,Z1397,Z1397⟩,⟨Z2088,Z5283,Z2088,Z2088⟩,⟨Z2785,Z6470,Z2785,Z2785⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z3761,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1576,(R (R Z4806 u8 8) u22 22),Z1576,Z1576⟩,⟨(R u107 Z2269 107),(R Z5484 u22 22),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2889,(R Z7137 u94 94),Z2889,Z2889⟩⟩,⟨⟨Z1008,(R (R (R Z3999 u8 8) u26 26) u90 90),Z1008,Z1008⟩,⟨Z1771,(R Z4875 u8 8),Z1771,Z1771⟩,⟨(R u113 Z2514 113),(R (R Z5610 u26 26) u90 90),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3091,(R Z7735 u94 94),Z3091,Z3091⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 Z3137 109),(R (R Z7796 u64 64) u94 94),(R u65 Z21 65)⟩,⟨Z1034,(R (R Z4070 u26 26) u90 90),Z1034,Z1034⟩,⟨Z1840,(R Z4901 u8 8),Z1840,Z1840⟩,⟨(R u113 Z2551 113),(R (R Z5636 u26 26) u90 90),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z194,Z3321,Z194,Z194⟩,⟨Z1243,(R (R Z4438 u26 26) u90 90),Z1243,Z1243⟩,⟨Z2018,Z5199,Z2018,Z2018⟩,⟨(R u49 Z2687 49),Z5863,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3598,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1433,(R Z4742 u8 8),Z1433,Z1433⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5335 u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2827,Z6638,Z2827,Z2827⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3818,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1610,(R (R (R Z4827 u8 8) u26 26) u90 90),Z1610,Z1610⟩,⟨(R u45 Z2312 45),(R Z5531 u87 87),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2973,(R Z7444 u94 94),Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3195,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1091 u87 87),Z4206,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1870,(R (R Z4952 u22 22) u87 87),Z1870,Z1870⟩,⟨(R u49 Z2591 49),Z5667,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3415,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1293,Z4496,Z1293,Z1293⟩,⟨Z2047,(R Z5234 u87 87),Z2047,Z2047⟩,⟨Z2734,(R (R Z6198 u74 74) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z559,Z3641,Z559,Z559⟩,⟨(R Z1462 u90 90),(R Z4775 u8 8),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u43 Z2223 43),Z5377,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2853,(R Z6784 u94 94),Z2853,Z2853⟩⟩,⟨⟨Z958,Z3860,Z958,Z958⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z4844 u8 8),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5563 u87 87),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u43 Z3007 43),(R Z7535 u94 94),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3250,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1151,Z4272,Z1151,Z1151⟩,⟨Z1890,(R (R Z4982 u26 26) u90 90),Z1890,Z1890⟩,⟨Z2646,Z5733,Z2646,Z2646⟩⟩,⟨⟨(R Z349 u87 87),Z3491,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1382,Z4612,Z1382,Z1382⟩,⟨(R Z2075 u8 8),Z5257,(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2772,(R Z6414 u94 94),Z2772,Z2772⟩⟩,⟨⟨(R u45 Z633 45),Z3708,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1513 u77 77) u94 94),(R Z4793 u8 8),(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨(R u107 Z2241 107),(R (R (R Z5435 u22 22) u26 26) u90 90),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2875,(R Z6868 u64 64),Z2875,Z2875⟩⟩,⟨⟨Z995,Z3885,Z995,Z995⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z4863 u8 8),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2495 49),(R (R Z5598 u26 26) u90 90),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3052,(R Z7642 u64 64),Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z165,Z3299,Z165,Z165⟩,⟨Z1168,(R Z4400 u87 87),Z1168,Z1168⟩,⟨(R Z1966 u6 6),Z5018,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2668,Z5780,Z2668,Z2668⟩⟩,⟨⟨(R u70 Z392 70),Z3547,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1404,Z4696,Z1404,Z1404⟩,⟨Z2092,Z5293,Z2092,Z2092⟩,⟨Z2795,(R Z6490 u64 64),Z2795,Z2795⟩⟩,⟨⟨(R u80 Z809 80),Z3765,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1580,(R (R Z4811 u8 8) u22 22),Z1580,Z1580⟩,⟨(R u107 Z2273 107),(R Z5500 u22 22),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u49 Z2902 49),Z7149,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z1018,(R Z4008 u8 8),Z1018,Z1018⟩,⟨Z1779,(R Z4879 u8 8),Z1779,Z1779⟩,⟨(R u113 Z2518 113),(R (R Z5614 u26 26) u90 90),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3096,(R Z7747 u64 64),Z3096,Z3096⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u109 Z3145 109),(R Z7814 u64 64),(R u65 Z25 65)⟩,⟨Z1038,Z4100,Z1038,Z1038⟩,⟨Z1850,(R (R Z4924 u26 26) u90 90),Z1850,Z1850⟩,⟨(R u113 Z2555 113),(R (R Z5641 u26 26) u90 90),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3326,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1249 u87 87),(R (R Z4452 u26 26) u90 90),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2023,Z5207,Z2023,Z2023⟩,⟨(R u49 Z2700 49),Z5867,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3613,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1444,(R Z4746 u8 8),Z1444,Z1444⟩,⟨Z2176,(R (R Z5341 u26 26) u90 90),Z2176,Z2176⟩,⟨(R Z2836 u87 87),Z6666,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z3826,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R Z1619 u87 87),(R (R (R Z4831 u8 8) u26 26) u90 90),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2323 109),(R Z5538 u87 87),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2984,(R Z7457 u94 94),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3209 u94 94) u110 110),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u70 Z1124 70),Z4220,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1877,(R (R (R Z4966 u26 26) u87 87) u90 90),Z1877,Z1877⟩,⟨(R u113 Z2605 113),Z5693,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3434,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R Z1304 u90 90),Z4524,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2051,(R (R Z5238 u26 26) u90 90),Z2051,Z2051⟩,⟨Z2751,Z6298,Z2751,Z2751⟩⟩,⟨⟨(R Z587 u16 16),Z3654,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1467,(R Z4780 u8 8),Z1467,Z1467⟩,⟨(R u107 Z2227 107),Z5402,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2862 u64 64),Z6801,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z971,Z3866,Z971,Z971⟩,⟨Z1656,(R Z4849 u8 8),Z1656,Z1656⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5579 u87 87),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u43 Z3016 43),(R Z7545 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3260,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1156,(R (R (R Z4318 u22 22) u26 26) u90 90),Z1156,Z1156⟩,⟨(R u45 Z1905 45),(R (R Z4986 u26 26) u90 90),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2652,Z5744,Z2652,Z2652⟩⟩,⟨⟨(R u70 Z380 70),Z3498,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1387,Z4626,Z1387,Z1387⟩,⟨Z2079,Z5268,Z2079,Z2079⟩,⟨Z2777,Z6426,Z2777,Z2777⟩⟩,⟨⟨(R Z746 u16 16),Z3722,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1523,(R Z4797 u8 8),Z1523,Z1523⟩,⟨(R u43 Z2245 43),(R (R (R Z5439 u22 22) u26 26) u90 90),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2880,Z7087,Z2880,Z2880⟩⟩,⟨⟨Z1000,(R Z3976 u8 8),Z1000,Z1000⟩,⟨Z1731,(R Z4867 u8 8),Z1731,Z1731⟩,⟨(R u113 Z2506 113),(R (R Z5602 u26 26) u90 90),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3074 u64 64),(R Z7651 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨Z175,Z3304,Z175,Z175⟩,⟨Z1206,(R Z4414 u87 87),Z1206,Z1206⟩,⟨Z1970,Z5031,Z1970,Z1970⟩,⟨Z2672,Z5802,Z2672,Z2672⟩⟩,⟨⟨(R u80 Z396 80),Z3557,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1410,Z4712,Z1410,Z1410⟩,⟨Z2096,Z5304,Z2096,Z2096⟩,⟨Z2804,Z6546,Z2804,Z2804⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z3774,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1584,(R (R Z4815 u8 8) u87 87),Z1584,Z1584⟩,⟨(R u107 Z2277 107),(R (R (R Z5510 u26 26) u87 87) u90 90),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u113 Z2937 113),(R (R Z7193 u74 74) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z1022,(R Z4018 u8 8),Z1022,Z1022⟩,⟨Z1784,(R Z4884 u8 8),Z1784,Z1784⟩,⟨(R u49 Z2523 49),(R (R Z5621 u26 26) u90 90),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3101,(R Z7768 u64 64),Z3101,Z3101⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u45 Z3108 45),(R Z7784 u94 94),(R u1 Z5 1)⟩,⟨Z1027,(R Z4036 u8 8),Z1027,Z1027⟩,⟨(R u107 Z1815 107),(R Z4894 u8 8),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2528 49),(R (R Z5627 u26 26) u90 90),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z187,Z3313,Z187,Z187⟩,⟨(R Z1223 u22 22),(R (R Z4423 u26 26) u90 90),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u70 Z1982 70),Z5048,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2677,Z5830,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z414 1),Z3578,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1419,(R Z4734 u8 8),Z1419,Z1419⟩,⟨Z2101,(R (R (R Z5314 u22 22) u26 26) u90 90),Z2101,Z2101⟩,⟨Z2809,(R (R Z6597 u64 64) u94 94),Z2809,Z2809⟩⟩,⟨⟨(R u80 Z828 80),Z3800,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z1589,(R (R Z4820 u8 8) u87 87),Z1589,Z1589⟩,⟨(R u45 Z2301 45),(R (R (R Z5515 u26 26) u87 87) u90 90),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2952,(R (R Z7262 u74 74) u94 94),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3158,(R Z7836 u64 64),(R u65 Z30 65)⟩,⟨(R Z1063 u22 22),Z4116,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1858,Z4936,Z1858,Z1858⟩,⟨Z2575,(R (R Z5646 u26 26) u90 90),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z239 65),Z3352,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1254,(R (R Z4461 u26 26) u90 90),Z1254,Z1254⟩,⟨Z2032,(R (R (R Z5222 u26 26) u87 87) u90 90),Z2032,Z2032⟩,⟨(R u113 Z2714 113),Z6014,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3618,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1449,(R Z4768 u8 8),Z1449,Z1449⟩,⟨(R (R Z2206 u74 74) u110 110),(R (R Z5348 u26 26) u90 90),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨Z2841,Z6682,Z2841,Z2841⟩⟩,⟨⟨(R Z931 u90 90),Z3843,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1625,(R (R (R Z4836 u8 8) u26 26) u90 90),Z1625,Z1625⟩,⟨(R u45 Z2332 45),(R Z5546 u87 87),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z2995 u90 90),Z7504,(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3235 u64 64),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u70 Z1133 70),Z4240,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1883,(R Z4975 u87 87),Z1883,Z1883⟩,⟨(R u113 Z2617 113),Z5714,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z320,Z3462,Z320,Z320⟩,⟨Z1362,Z4576,Z1362,Z1362⟩,⟨Z2060,(R (R Z5243 u26 26) u90 90),Z2060,Z2060⟩,⟨Z2762,Z6354,Z2762,Z2762⟩⟩,⟨⟨Z599,Z3683,Z599,Z599⟩,⟨Z1472,(R (R (R Z4786 u8 8) u26 26) u90 90),Z1472,Z1472⟩,⟨(R u107 Z2233 107),(R (R Z5423 u22 22) u87 87),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2868,(R Z6847 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R Z988 u87 87),Z3878,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u80 Z1668 80),(R Z4855 u8 8),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5590 u26 26) u90 90),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u107 Z3033 107),(R Z7597 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨Z139,Z3292,Z139,Z139⟩,⟨Z1161,(R (R (R Z4370 u26 26) u87 87) u90 90),Z1161,Z1161⟩,⟨Z1939,Z5000,Z1939,Z1939⟩,⟨Z2661,Z5757,Z2661,Z2661⟩⟩,⟨⟨Z385,Z3517,Z385,Z385⟩,⟨Z1393,Z4648,Z1393,Z1393⟩,⟨Z2085,Z5275,Z2085,Z2085⟩,⟨Z2782,(R Z6446 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R u80 Z756 80),Z3758,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1573,(R (R Z4802 u8 8) u22 22),Z1573,Z1573⟩,⟨(R u43 Z2250 43),(R Z5476 u22 22),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2886,Z7120,Z2886,Z2886⟩⟩,⟨⟨Z1005,(R (R Z3996 u8 8) u87 87),Z1005,Z1005⟩,⟨Z1755,(R Z4872 u8 8),Z1755,Z1755⟩,⟨(R u113 Z2511 113),(R (R Z5607 u26 26) u90 90),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3080,(R (R Z7704 u64 64) u94 94),Z3080,Z3080⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u45 Z3117 45),(R Z7791 u94 94),(R u1 Z18 1)⟩,⟨Z1031,Z4056,Z1031,Z1031⟩,⟨(R u107 Z1828 107),(R Z4898 u8 8),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2532 49),(R (R Z5631 u26 26) u90 90),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z191,Z3317,Z191,Z191⟩,⟨Z1239,(R (R Z4429 u26 26) u90 90),Z1239,Z1239⟩,⟨Z1996,(R (R Z5195 u26 26) u90 90),Z1996,Z1996⟩,⟨Z2681,Z5855,Z2681,Z2681⟩⟩,⟨⟨Z474,Z3589,Z474,Z474⟩,⟨Z1430,(R Z4739 u8 8),Z1430,Z1430⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5331 u87 87),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2818,Z6606,Z2818,Z2818⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3813,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1599,(R (R Z4824 u8 8) u87 87),Z1599,Z1599⟩,⟨(R u45 Z2309 45),(R (R (R Z5520 u26 26) u87 87) u90 90),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z2968 u26 26),Z7406,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3181 u64 64),(R Z7848 u64 64),(R u1 Z38 1)⟩,⟨Z1076,(R Z4200 u87 87),Z1076,Z1076⟩,⟨Z1866,Z4946,Z1866,Z1866⟩,⟨(R u49 Z2579 49),(R (R Z5652 u26 26) u90 90),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3385,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R Z1279 u26 26),(R (R Z4468 u26 26) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2043,(R Z5227 u87 87),Z2043,Z2043⟩,⟨(R u113 Z2725 113),(R Z6168 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3633,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1459,(R Z4772 u8 8),Z1459,Z1459⟩,⟨(R u43 Z2218 43),Z5364,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2847,(R Z6710 u64 64),Z2847,Z2847⟩⟩,⟨⟨Z936,Z3854,Z936,Z936⟩,⟨Z1636,(R Z4841 u8 8),Z1636,Z1636⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5550 u87 87),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z2999,Z7529,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3241,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1143 u94 94),Z4252,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1887,(R (R Z4979 u26 26) u90 90),Z1887,Z1887⟩,⟨Z2636,Z5724,Z2636,Z2636⟩⟩,⟨⟨Z341,Z3467,Z341,Z341⟩,⟨Z1374,Z4600,Z1374,Z1374⟩,⟨(R Z2071 u8 8),Z5247,(R Z2071 u8 8),(R Z2071 u8 8)⟩,⟨Z2769,Z6402,Z2769,Z2769⟩⟩,⟨⟨Z611,Z3691,Z611,Z611⟩,⟨Z1503,(R Z4790 u8 8),Z1503,Z1503⟩,⟨(R u107 Z2238 107),(R (R (R Z5432 u22 22) u26 26) u90 90),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2872,(R (R Z6855 u64 64) u94 94),Z2872,Z2872⟩⟩,⟨⟨Z992,Z3882,Z992,Z992⟩,⟨(R Z1673 u94 94),(R Z4859 u8 8),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u80 Z2481 80),(R (R Z5595 u26 26) u90 90),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R u107 Z3042 107),(R Z7602 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨Z161,Z3296,Z161,Z161⟩,⟨Z1165,(R Z4384 u87 87),Z1165,Z1165⟩,⟨Z1955,Z5011,Z1955,Z1955⟩,⟨Z2665,Z5767,Z2665,Z2665⟩⟩,⟨⟨Z389,Z3536,Z389,Z389⟩,⟨Z1398,Z4684,Z1398,Z1398⟩,⟨Z2089,Z5287,Z2089,Z2089⟩,⟨Z2786,Z6474,Z2786,Z2786⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z3762,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1577,(R (R Z4807 u8 8) u22 22),Z1577,Z1577⟩,⟨(R u107 Z2270 107),(R Z5485 u22 22),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2890,(R Z7139 u94 94),Z2890,Z2890⟩⟩,⟨⟨Z1009,(R (R (R Z4000 u8 8) u26 26) u90 90),Z1009,Z1009⟩,⟨Z1772,(R Z4876 u8 8),Z1772,Z1772⟩,⟨(R u113 Z2515 113),(R (R Z5611 u26 26) u90 90),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3093,(R Z7738 u94 94),Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u109 Z3139 109),Z7805,(R u65 Z22 65)⟩,⟨Z1035,(R (R Z4072 u26 26) u90 90),Z1035,Z1035⟩,⟨Z1843,(R Z4902 u8 8),Z1843,Z1843⟩,⟨(R u113 Z2552 113),(R (R Z5637 u26 26) u90 90),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3322,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1245,(R (R Z4440 u26 26) u90 90),Z1245,Z1245⟩,⟨Z2020,Z5201,Z2020,Z2020⟩,⟨(R u49 Z2688 49),Z5864,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z512,Z3599,Z512,Z512⟩,⟨(R Z1434 u26 26),(R Z4743 u8 8),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5336 u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2830,Z6646,Z2830,Z2830⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3821,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1611,(R (R (R Z4828 u8 8) u26 26) u90 90),Z1611,Z1611⟩,⟨(R u109 Z2319 109),(R Z5532 u87 87),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2975,Z7451,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3205 u110 110),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1093,Z4208,Z1093,Z1093⟩,⟨Z1873,(R (R (R Z4953 u22 22) u26 26) u90 90),Z1873,Z1873⟩,⟨(R u113 Z2602 113),Z5671,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3417,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1299,Z4508,Z1299,Z1299⟩,⟨Z2048,(R (R Z5235 u26 26) u90 90),Z2048,Z2048⟩,⟨Z2736,(R Z6206 u74 74),Z2736,Z2736⟩⟩,⟨⟨Z565,Z3642,Z565,Z565⟩,⟨(R Z1463 u90 90),(R Z4776 u8 8),(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u43 Z2224 43),Z5383,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2856,Z6788,Z2856,Z2856⟩⟩,⟨⟨Z959,Z3861,Z959,Z959⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z4845 u8 8),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5564 u87 87),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u43 Z3009 43),(R Z7536 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3252,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1152,Z4312,Z1152,Z1152⟩,⟨(R u45 Z1892 45),(R (R Z4983 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2648,Z5737,Z2648,Z2648⟩⟩,⟨⟨(R Z350 u87 87),Z3493,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1383,Z4616,Z1383,Z1383⟩,⟨Z2076,Z5258,Z2076,Z2076⟩,⟨Z2773,Z6418,Z2773,Z2773⟩⟩,⟨⟨(R u45 Z634 45),Z3712,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1515 u77 77) u94 94),(R Z4794 u8 8),(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨Z2242,(R (R (R Z5436 u22 22) u26 26) u90 90),Z2242,Z2242⟩,⟨Z2876,(R Z6873 u64 64),Z2876,Z2876⟩⟩,⟨⟨Z996,Z3886,Z996,Z996⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z4864 u8 8),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2496 49),(R (R Z5599 u26 26) u90 90),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3054,Z7644,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3301,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1170,(R Z4404 u87 87),Z1170,Z1170⟩,⟨(R Z1967 u6 6),Z5020,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2669,Z5781,Z2669,Z2669⟩⟩,⟨⟨(R u80 (R u70 Z393 70) 80),Z3551,(R u80 (R u70 Z393 70) 80),(R u80 (R u70 Z393 70) 80)⟩,⟨Z1407,Z4700,Z1407,Z1407⟩,⟨Z2093,Z5298,Z2093,Z2093⟩,⟨Z2796,Z6510,Z2796,Z2796⟩⟩,⟨⟨(R u80 Z812 80),Z3767,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1581,(R (R Z4812 u8 8) u22 22),Z1581,Z1581⟩,⟨(R u107 Z2274 107),(R Z5502 u22 22),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u113 Z2921 113),(R Z7151 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z1019,(R Z4010 u8 8),Z1019,Z1019⟩,⟨Z1780,(R Z4880 u8 8),Z1780,Z1780⟩,⟨(R u113 Z2519 113),(R (R Z5615 u26 26) u90 90),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3098,(R Z7753 u64 64),Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u109 Z3147 109),(R Z7817 u64 64),(R u65 Z26 65)⟩,⟨Z1039,Z4102,Z1039,Z1039⟩,⟨Z1851,Z4926,Z1851,Z1851⟩,⟨(R u113 Z2556 113),(R (R Z5642 u26 26) u90 90),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3328,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1250 u87 87),(R (R Z4454 u26 26) u90 90),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2025,(R (R Z5208 u22 22) u87 87),Z2025,Z2025⟩,⟨Z2705,Z5903,Z2705,Z2705⟩⟩,⟨⟨(R u43 Z525 43),Z3614,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1445,(R Z4747 u8 8),Z1445,Z1445⟩,⟨Z2178,(R (R Z5342 u26 26) u90 90),Z2178,Z2178⟩,⟨(R Z2837 u87 87),(R Z6669 u64 64),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z906 u22 22),Z3829,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1620 u87 87),(R (R (R Z4832 u8 8) u26 26) u90 90),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2325 109),(R Z5539 u87 87),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2986,(R Z7458 u94 94),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3210 u94 94) u110 110),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1125,Z4224,Z1125,Z1125⟩,⟨Z1878,(R Z4968 u87 87),Z1878,Z1878⟩,⟨(R u113 Z2612 113),Z5699,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3436,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R Z1305 u90 90),Z4540,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2052,(R (R Z5239 u26 26) u90 90),Z2052,Z2052⟩,⟨(R Z2756 u22 22),Z6302,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R Z588 u16 16),Z3656,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1468,(R Z4781 u8 8),Z1468,Z1468⟩,⟨(R u107 Z2228 107),Z5411,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2864 u64 64),(R Z6805 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z983 u87 87),Z3868,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u80 Z1657 80),(R Z4850 u8 8),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨Z2435,(R Z5580 u87 87),Z2435,Z2435⟩,⟨(R u43 Z3018 43),Z7554,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3261,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1157,(R (R (R Z4319 u22 22) u26 26) u90 90),Z1157,Z1157⟩,⟨(R u45 Z1910 45),(R (R Z4987 u26 26) u90 90),(R u45 Z1910 45),(R u45 Z1910 45)⟩,⟨Z2653,Z5745,Z2653,Z2653⟩⟩,⟨⟨(R u80 (R u70 Z381 70) 80),Z3500,(R u80 (R u70 Z381 70) 80),(R u80 (R u70 Z381 70) 80)⟩,⟨Z1388,Z4628,Z1388,Z1388⟩,⟨Z2080,Z5269,Z2080,Z2080⟩,⟨Z2778,Z6430,Z2778,Z2778⟩⟩,⟨⟨(R Z747 u16 16),Z3733,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z4798 u8 8),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u43 Z2246 43),(R (R (R Z5440 u22 22) u26 26) u90 90),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2881,(R Z7098 u94 94),Z2881,Z2881⟩⟩,⟨⟨Z1001,(R Z3982 u8 8),Z1001,Z1001⟩,⟨Z1742,(R Z4868 u8 8),Z1742,Z1742⟩,⟨(R u113 Z2507 113),(R (R Z5603 u26 26) u90 90),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3075 u64 64),(R Z7652 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨Z177,Z3305,Z177,Z177⟩,⟨Z1208,(R Z4416 u87 87),Z1208,Z1208⟩,⟨(R u70 Z1973 70),Z5034,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2673,Z5809,Z2673,Z2673⟩⟩,⟨⟨(R u80 Z397 80),Z3559,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1411,Z4716,Z1411,Z1411⟩,⟨Z2097,Z5305,Z2097,Z2097⟩,⟨Z2805,Z6554,Z2805,Z2805⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z3793,(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1585,(R (R Z4816 u8 8) u87 87),Z1585,Z1585⟩,⟨(R u107 Z2278 107),(R (R (R Z5511 u26 26) u87 87) u90 90),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2942,(R (R Z7206 u74 74) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z1023,(R Z4020 u8 8),Z1023,Z1023⟩,⟨(R u43 Z1789 43),(R Z4885 u8 8),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2524 49),(R (R Z5622 u26 26) u90 90),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3102,(R (R Z7775 u64 64) u94 94),Z3102,Z3102⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u45 Z3111 45),(R (R Z7786 u64 64) u94 94),(R u1 Z8 1)⟩,⟨Z1028,(R Z4040 u8 8),Z1028,Z1028⟩,⟨(R u107 Z1818 107),(R Z4895 u8 8),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2529 49),(R (R Z5628 u26 26) u90 90),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z188,Z3314,Z188,Z188⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z4424 u26 26) u90 90),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u70 Z1985 70),Z5049,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2678,Z5831,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z446 65),Z3579,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1420,(R Z4735 u8 8),Z1420,Z1420⟩,⟨Z2102,(R (R (R Z5327 u26 26) u87 87) u90 90),Z2102,Z2102⟩,⟨Z2810,(R (R Z6598 u64 64) u94 94),Z2810,Z2810⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3801,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1590,(R (R Z4821 u8 8) u87 87),Z1590,Z1590⟩,⟨(R u45 Z2306 45),(R (R (R Z5516 u26 26) u87 87) u90 90),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2957,(R (R (R Z7264 u64 64) u74 74) u94 94),Z2957,Z2957⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3163,(R Z7841 u64 64),(R u65 Z32 65)⟩,⟨(R Z1064 u22 22),Z4120,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1859,(R (R Z4939 u26 26) u90 90),Z1859,Z1859⟩,⟨(R u49 Z2576 49),(R (R Z5648 u26 26) u90 90),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3353,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R Z1275 u26 26),(R (R Z4463 u26 26) u90 90),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2035,(R Z5223 u87 87),Z2035,Z2035⟩,⟨(R u113 Z2718 113),(R Z6026 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3619,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1456,(R (R Z4769 u8 8) u22 22),Z1456,Z1456⟩,⟨(R u43 Z2212 43),(R (R Z5349 u26 26) u90 90),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2843,Z6694,Z2843,Z2843⟩⟩,⟨⟨Z932,Z3845,Z932,Z932⟩,⟨Z1626,(R (R (R Z4837 u8 8) u26 26) u90 90),Z1626,Z1626⟩,⟨(R u45 Z2334 45),(R Z5547 u87 87),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z2996 u90 90),Z7507,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3236 u64 64),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1134,Z4244,Z1134,Z1134⟩,⟨Z1884,(R Z4976 u87 87),Z1884,Z1884⟩,⟨Z2626,Z5715,Z2626,Z2626⟩⟩,⟨⟨(R Z321 u8 8),Z3463,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1365,Z4584,Z1365,Z1365⟩,⟨Z2061,(R (R Z5244 u26 26) u90 90),Z2061,Z2061⟩,⟨Z2763,(R Z6366 u94 94),Z2763,Z2763⟩⟩,⟨⟨(R u80 Z608 80),Z3684,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1473,(R Z4787 u8 8),Z1473,Z1473⟩,⟨(R u107 Z2234 107),(R (R Z5425 u22 22) u87 87),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2869,(R Z6850 u94 94),Z2869,Z2869⟩⟩,⟨⟨Z989,Z3879,Z989,Z989⟩,⟨Z1669,(R Z4856 u8 8),Z1669,Z1669⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5592 u26 26) u90 90),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u107 Z3035 107),(R Z7599 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨Z141,Z3293,Z141,Z141⟩,⟨Z1162,(R (R (R Z4372 u26 26) u87 87) u90 90),Z1162,Z1162⟩,⟨Z1943,Z5002,Z1943,Z1943⟩,⟨Z2662,Z5758,Z2662,Z2662⟩⟩,⟨⟨Z386,Z3519,Z386,Z386⟩,⟨Z1394,Z4656,Z1394,Z1394⟩,⟨Z2086,Z5276,Z2086,Z2086⟩,⟨Z2783,Z6462,Z2783,Z2783⟩⟩,⟨⟨(R u80 Z758 80),Z3759,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1574,(R (R Z4804 u8 8) u22 22),Z1574,Z1574⟩,⟨(R u43 Z2251 43),(R Z5477 u22 22),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2887,Z7129,Z2887,Z2887⟩⟩,⟨⟨Z1006,(R (R (R Z3997 u8 8) u26 26) u90 90),Z1006,Z1006⟩,⟨Z1756,(R Z4873 u8 8),Z1756,Z1756⟩,⟨(R u113 Z2512 113),(R (R Z5608 u26 26) u90 90),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3087,(R Z7711 u64 64),Z3087,Z3087⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u45 Z3121 45),(R (R Z7793 u64 64) u94 94),(R u65 Z19 65)⟩,⟨Z1032,(R Z4064 u22 22),Z1032,Z1032⟩,⟨Z1833,(R Z4899 u8 8),Z1833,Z1833⟩,⟨(R u113 Z2549 113),(R (R Z5633 u26 26) u90 90),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z192,Z3318,Z192,Z192⟩,⟨Z1240,(R (R Z4432 u26 26) u90 90),Z1240,Z1240⟩,⟨Z2006,Z5196,Z2006,Z2006⟩,⟨(R u49 Z2682 49),Z5856,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3591,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1431,(R Z4740 u8 8),Z1431,Z1431⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5332 u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2819,Z6630,Z2819,Z2819⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3816,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1602,(R (R Z4825 u8 8) u87 87),Z1602,Z1602⟩,⟨(R u45 Z2310 45),(R Z5522 u87 87),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z2970 u26 26),(R Z7414 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3182 u64 64),(R Z7852 u64 64),(R u1 Z39 1)⟩,⟨Z1077,(R (R Z4202 u26 26) u90 90),Z1077,Z1077⟩,⟨Z1867,Z4947,Z1867,Z1867⟩,⟨(R u49 Z2588 49),Z5653,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3388,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1280,Z4484,Z1280,Z1280⟩,⟨Z2044,(R Z5230 u87 87),Z2044,Z2044⟩,⟨(R u113 Z2726 113),(R Z6182 u74 74),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3635,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1460 u90 90),(R Z4773 u8 8),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2221 43),Z5368,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2850,Z6779,Z2850,Z2850⟩⟩,⟨⟨Z941,Z3858,Z941,Z941⟩,⟨(R Z1646 u16 16),(R Z4842 u8 8),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5551 u87 87),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u43 Z3002 43),(R Z7531 u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3244,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1149,(R Z4260 u87 87),Z1149,Z1149⟩,⟨Z1888,(R (R Z4980 u26 26) u90 90),Z1888,Z1888⟩,⟨Z2639,Z5727,Z2639,Z2639⟩⟩,⟨⟨Z344,Z3488,Z344,Z344⟩,⟨Z1377,Z4604,Z1377,Z1377⟩,⟨(R Z2072 u8 8),Z5248,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2770,Z6406,Z2770,Z2770⟩⟩,⟨⟨(R Z615 u74 74),Z3694,(R Z615 u74 74),(R Z615 u74 74)⟩,⟨Z1505,(R Z4791 u8 8),Z1505,Z1505⟩,⟨(R u107 Z2239 107),(R (R (R Z5433 u22 22) u26 26) u90 90),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2873,(R Z6862 u64 64),Z2873,Z2873⟩⟩,⟨⟨Z993,Z3883,Z993,Z993⟩,⟨Z1678,(R Z4860 u8 8),Z1678,Z1678⟩,⟨(R Z2482 u110 110),(R (R Z5596 u26 26) u90 90),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨(R u107 Z3044 107),(R (R Z7604 u64 64) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3297,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1166,(R Z4388 u87 87),Z1166,Z1166⟩,⟨Z1964,Z5013,Z1964,Z1964⟩,⟨Z2666,Z5769,Z2666,Z2666⟩⟩,⟨⟨(R u80 (R u70 Z390 70) 80),Z3545,(R u80 (R u70 Z390 70) 80),(R u80 (R u70 Z390 70) 80)⟩,⟨Z1399,Z4688,Z1399,Z1399⟩,⟨Z2090,Z5289,Z2090,Z2090⟩,⟨Z2787,Z6476,Z2787,Z2787⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z3763,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1578,(R (R Z4809 u8 8) u22 22),Z1578,Z1578⟩,⟨(R u107 Z2271 107),(R Z5490 u22 22),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2891,(R Z7140 u94 94),Z2891,Z2891⟩⟩,⟨⟨Z1016,(R Z4002 u8 8),Z1016,Z1016⟩,⟨Z1774,(R Z4877 u8 8),Z1774,Z1774⟩,⟨(R u113 Z2516 113),(R (R Z5612 u26 26) u90 90),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3094,(R (R Z7740 u64 64) u94 94),Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u109 Z3141 109),(R Z7807 u64 64),(R u65 Z23 65)⟩,⟨Z1036,Z4088,Z1036,Z1036⟩,⟨Z1847,(R Z4903 u8 8),Z1847,Z1847⟩,⟨(R u113 Z2553 113),(R (R Z5638 u26 26) u90 90),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3324,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1246,(R (R Z4444 u26 26) u90 90),Z1246,Z1246⟩,⟨Z2021,Z5203,Z2021,Z2021⟩,⟨(R u49 Z2692 49),Z5865,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3601,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1435 u26 26),(R Z4744 u8 8),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2155,(R Z5339 u87 87),Z2155,Z2155⟩,⟨Z2834,(R Z6650 u64 64),Z2834,Z2834⟩⟩,⟨⟨Z883,Z3823,Z883,Z883⟩,⟨Z1614,(R (R (R Z4829 u8 8) u26 26) u90 90),Z1614,Z1614⟩,⟨(R u109 Z2320 109),(R Z5534 u87 87),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2978,(R Z7454 u94 94),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3207 u94 94) u110 110),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1094 u87 87),Z4212,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1875,(R Z4959 u22 22),Z1875,Z1875⟩,⟨(R u113 Z2603 113),Z5675,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u70 Z289 70),Z3418,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R Z1301 u90 90),Z4512,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2049,(R (R Z5236 u26 26) u90 90),Z2049,Z2049⟩,⟨Z2742,(R Z6214 u74 74),Z2742,Z2742⟩⟩,⟨⟨Z568,Z3649,Z568,Z568⟩,⟨(R Z1465 u90 90),(R Z4777 u8 8),(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u43 Z2225 43),Z5393,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2859,Z6794,Z2859,Z2859⟩⟩,⟨⟨Z960,Z3863,Z960,Z960⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z4847 u8 8),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5566 u87 87),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u43 Z3011 43),(R (R Z7538 u64 64) u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3255,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1154,(R (R Z4315 u22 22) u87 87),Z1154,Z1154⟩,⟨(R u45 Z1899 45),(R (R Z4984 u26 26) u90 90),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2650,Z5738,Z2650,Z2650⟩⟩,⟨⟨(R Z351 u87 87),Z3495,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1384,Z4620,Z1384,Z1384⟩,⟨Z2077,Z5263,Z2077,Z2077⟩,⟨Z2774,Z6422,Z2774,Z2774⟩⟩,⟨⟨Z724,Z3716,Z724,Z724⟩,⟨(R (R Z1516 u77 77) u94 94),(R Z4795 u8 8),(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨(R u43 Z2243 43),(R (R (R Z5437 u22 22) u26 26) u90 90),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2878,(R Z7073 u94 94),Z2878,Z2878⟩⟩,⟨⟨Z997,(R Z3918 u87 87),Z997,Z997⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z4865 u8 8),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2499 49),(R (R Z5600 u26 26) u90 90),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3067,Z7648,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3302,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1172,(R Z4408 u87 87),Z1172,Z1172⟩,⟨(R Z1968 u6 6),Z5023,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2670,Z5782,Z2670,Z2670⟩⟩,⟨⟨(R u80 (R u70 Z394 70) 80),Z3553,(R u80 (R u70 Z394 70) 80),(R u80 (R u70 Z394 70) 80)⟩,⟨Z1408,Z4704,Z1408,Z1408⟩,⟨Z2094,Z5301,Z2094,Z2094⟩,⟨Z2797,(R Z6534 u94 94),Z2797,Z2797⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),Z3771,(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1582,(R (R (R (R Z4813 u8 8) u26 26) u87 87) u90 90),Z1582,Z1582⟩,⟨(R u107 Z2275 107),(R Z5503 u22 22),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u113 Z2924 113),(R Z7162 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z1020,(R Z4012 u8 8),Z1020,Z1020⟩,⟨Z1781,(R Z4881 u8 8),Z1781,Z1781⟩,⟨(R u113 Z2521 113),(R (R Z5616 u26 26) u90 90),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3099,Z7757,Z3099,Z3099⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u109 Z3150 109),Z7818,(R u65 Z27 65)⟩,⟨Z1040,Z4104,Z1040,Z1040⟩,⟨Z1853,Z4927,Z1853,Z1853⟩,⟨(R u113 Z2557 113),(R (R Z5643 u26 26) u90 90),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3337,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1251 u87 87),(R (R Z4456 u26 26) u90 90),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2026,(R (R (R Z5209 u22 22) u26 26) u90 90),Z2026,Z2026⟩,⟨(R u113 Z2708 113),Z5978,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3615,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1446,(R Z4748 u8 8),Z1446,Z1446⟩,⟨(R Z2202 u110 110),(R (R Z5343 u26 26) u90 90),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R Z2838 u87 87),(R Z6672 u64 64),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z3830,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R Z1622 u87 87),(R (R (R Z4833 u8 8) u26 26) u90 90),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z5540 u87 87),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z2989,(R (R Z7460 u64 64) u94 94),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3211,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1127 70),Z4232,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1879,(R Z4969 u87 87),Z1879,Z1879⟩,⟨(R u113 Z2613 113),Z5701,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u70 Z296 70),Z3437,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1306,Z4568,Z1306,Z1306⟩,⟨Z2054,(R (R Z5240 u26 26) u90 90),Z2054,Z2054⟩,⟨(R Z2757 u22 22),(R Z6314 u94 94),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R Z590 u16 16),Z3671,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1469,(R Z4782 u8 8),Z1469,Z1469⟩,⟨(R u107 Z2229 107),Z5414,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2865 u64 64),(R Z6809 u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z984 u87 87),Z3873,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u80 Z1659 80),(R Z4851 u8 8),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R Z2456 u64 64),(R Z5585 u87 87),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u43 Z3019 43),Z7570,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3262,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1158,(R Z4355 u22 22),Z1158,Z1158⟩,⟨(R u109 Z1918 109),(R (R Z4988 u26 26) u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2654,Z5746,Z2654,Z2654⟩⟩,⟨⟨(R u70 Z382 70),Z3501,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1389,Z4632,Z1389,Z1389⟩,⟨Z2081,Z5271,Z2081,Z2081⟩,⟨Z2779,Z6434,Z2779,Z2779⟩⟩,⟨⟨(R Z748 u16 16),Z3735,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1541 u22 22) u26 26),(R (R (R Z4799 u8 8) u22 22) u87 87),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u43 Z2247 43),(R (R (R Z5441 u22 22) u26 26) u90 90),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2882,Z7099,Z2882,Z2882⟩⟩,⟨⟨Z1002,(R Z3984 u8 8),Z1002,Z1002⟩,⟨Z1748,(R Z4869 u8 8),Z1748,Z1748⟩,⟨(R u113 Z2508 113),(R (R Z5604 u26 26) u90 90),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3076,(R (R Z7659 u64 64) u94 94),Z3076,Z3076⟩⟩⟩,⟨⟨⟨Z181,Z3307,Z181,Z181⟩,⟨Z1210,(R Z4420 u87 87),Z1210,Z1210⟩,⟨(R u70 Z1976 70),Z5037,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2674,Z5810,Z2674,Z2674⟩⟩,⟨⟨Z398,Z3560,Z398,Z398⟩,⟨Z1412,Z4720,Z1412,Z1412⟩,⟨Z2098,Z5306,Z2098,Z2098⟩,⟨Z2806,(R Z6578 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z3794,(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1586,(R (R Z4817 u8 8) u87 87),Z1586,Z1586⟩,⟨(R u45 Z2298 45),(R (R (R Z5512 u26 26) u87 87) u90 90),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2946,(R (R Z7218 u74 74) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z1024,(R Z4030 u8 8),Z1024,Z1024⟩,⟨(R u43 Z1801 43),(R Z4886 u8 8),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2525 49),(R (R Z5623 u26 26) u90 90),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3103,(R Z7778 u94 94),Z3103,Z3103⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32583 ok32583)
