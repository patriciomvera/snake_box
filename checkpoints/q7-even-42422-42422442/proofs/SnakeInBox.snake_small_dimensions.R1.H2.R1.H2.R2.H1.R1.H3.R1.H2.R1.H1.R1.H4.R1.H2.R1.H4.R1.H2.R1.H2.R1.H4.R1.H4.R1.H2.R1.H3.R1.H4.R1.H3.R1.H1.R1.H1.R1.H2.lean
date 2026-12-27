import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s15079 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7674611237864660615206) (lf 57349) (lf 57349)) (lf 11511308769138242289688) (lf 70926621024313) (lf 1135043453861691416)) (node (node (lf 1140973577) (lf 1044949469739221052) (lf 1140973577) (lf 1140973577)) (lf 8560226109437932765320) (lf 3211529) (lf 1117005965339246638)) (node (lf 26940786663461) (lf 778319) (lf 3408215) (lf 6272631650169745866760)) (node (lf 130304007577765) (lf 128108608430249) (lf 774698303697960976) (lf 97860561813516))) (node (node (node (lf 9597689991) (lf 8707655929791062081578) (lf 9597689991) (lf 9597689991)) (lf 69823216672815) (lf 8523833403) (lf 376862)) (node (lf 114910844559497) (lf 114363102445710) (lf 3490079) (lf 136351656640566)) (node (lf 57728186064937) (lf 1990885) (lf 3244397) (lf 1062924286098341896)) (node (lf 61026049810447) (lf 1941613) (lf 109960827043856) (lf 1044939574134423564))) (node (node (node (lf 79791760605869320014209028) (lf 1071950177185005610) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 1614019) (lf 140204310388927) (lf 16643981342)) (node (lf 6509813777) (lf 64327672045637) (lf 3359023) (lf 139650862661696)) (node (lf 1044931881915941000) (lf 7315693605) (lf 3441021) (lf 90163711868940)) (node (lf 97318323159184) (lf 139654017663206) (lf 245784) (lf 1044913185855340558))) (node (node (node (lf 1206988890464952324) (lf 9445795912016963928112) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 40136939708425) (lf 70926620958785) (lf 9371954888128416448552)) (node (lf 11611218085) (lf 5973385289) (lf 3195197) (lf 9372081019704308629600)) (node (lf 33538124898317) (lf 16040927463) (lf 1597486) (lf 792726996127137804)) (node (lf 105015642841255) (lf 8523817079) (lf 475160) (lf 8707655926492527198244)))) (node (node (node (node (lf 1597575) (lf 792724797909237798) (lf 1597575) (lf 1597575)) (lf 11585104751533025091626) (lf 113643491687329514818043960) (lf 819747494782369822)) (node (node (lf 1140957193) (lf 1099005860212703292) (lf 1140957193) (lf 1140957193)) (lf 15906513093) (lf 3326217) (lf 1144037459110920238)) (node (lf 31339370061863) (lf 8657838161) (lf 3440987) (lf 8707610875103090622472)) (node (lf 129753983303844) (lf 1117020816129425608) (lf 1134986279256309776) (lf 114354578456588))) (node (node (node (lf 10134610055) (lf 93462515351594) (lf 10134610055) (lf 10134610055)) (lf 12886466742) (lf 114852675792889672121417788) (lf 123151745237022)) (node (lf 2080579607) (lf 53331750412361) (lf 3309861) (lf 13825065018)) (node (lf 92919941079177) (lf 1990887) (lf 3285391) (lf 1071931485487333384)) (node (lf 1450033) (lf 15906726061) (lf 123154966773776) (lf 1062977062656868364))) (node (node (node (lf 109960827576454) (lf 8781505956480817807402) (lf 109960827576454) (lf 109960827576454)) (lf 46734143692805) (lf 1153061708850118846) (lf 94569274638376)) (node (lf 6510092313) (lf 12544308436063486623812) (lf 3309873) (lf 123158724870216)) (node (lf 11544125602) (lf 16443580645) (lf 3408255) (lf 1062939679260966924)) (node (lf 11289920815357227327522) (lf 7852679219) (lf 92362869375000) (lf 747687702123823140))) (node (node (node (lf 43433863553039) (lf 127550328635448) (lf 43433863553039) (lf 43433863553039)) (lf 57729796874249) (lf 141304358969569) (lf 11543101484)) (node (lf 30239724216359) (lf 8120901657) (lf 3195205) (lf 9372081032898448162936)) (node (lf 26941055082509) (lf 16040911015) (lf 13087801408) (lf 855777391849848844)) (node (lf 1107989974220161190) (lf 17114800375) (lf 13422362648) (lf 855774093315080228)))) (node (node (node (node (lf 4630585349) (lf 936839987327369254) (lf 4630585349) (lf 4630585349)) (lf 1564735) (lf 141303956185305) (lf 1134999473395925022)) (node (node (lf 5435957261) (lf 1153055653616320572) (lf 5435957261) (lf 5435957261)) (lf 15839396036) (lf 3293453) (lf 1135043453861691438)) (node (lf 57728185999399) (lf 15101264080) (lf 3490145) (lf 7010528434717234380808)) (node (lf 61026184060971) (lf 1117020815994978472) (lf 9150359758868735950864) (lf 107756703416332))) (node (node (node (lf 7305658333200028598407) (lf 1044928579018096682) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 70922862534705) (lf 17181942004) (lf 13422362654)) (node (lf 12215050374) (lf 14027448465) (lf 3227943) (lf 109964048269376)) (node (lf 128104447402121) (lf 1925315) (lf 3408249) (lf 738668406630367244)) (node (lf 91880723694654925561987088) (lf 16980484269) (lf 136349106503696) (lf 7010501416418004992014))) (node (node (node (lf 1006739467) (lf 96761050234928) (lf 1006739467) (lf 1006739467)) (lf 13893181639) (lf 70927023841377) (lf 11274666024)) (node (lf 1351843) (lf 1777863) (lf 3178809) (lf 138552290541646)) (node (lf 1417261) (lf 15906676933) (lf 3539327) (lf 91263491948556)) (node (lf 16443138213) (lf 68727597867093) (lf 927836086473162776) (lf 765702100364902436))) (node (node (node (lf 9664848006) (lf 1062977062656868408) (lf 9664848006) (lf 9664848006)) (lf 128107132035271) (lf 141304224751809) (lf 109962706092076)) (node (lf 88859811120682653817520134) (lf 136354476007624) (lf 3375433) (lf 74770548883464)) (node (lf 59926672416781) (lf 1908841) (lf 16912769148) (lf 1062942977795899404)) (node (lf 31339772715033) (lf 16577880247) (lf 139646433132568) (lf 1044925280483246116)))) (node (node (node (node (lf 1105927) (lf 1153012772662378534) (lf 1105927) (lf 1105927)) (lf 34638576082975) (lf 1153058410315186392) (lf 11543085086)) (node (lf 44533509398537) (lf 100948774286038799349235726) (lf 3522841) (lf 105565330604086)) (node (lf 31338833158153) (lf 876645) (lf 3228009) (lf 792708305234821128)) (node (lf 34637770743847) (lf 7449960491) (lf 100065222246416) (lf 130849266171916))) (node (node (node (lf 79790579942186610048679940) (lf 882798990016872490) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12953567408) (lf 115457138711704186634616894) (lf 139646433132574)) (node (lf 2080579601) (lf 15101206673) (lf 3162411) (lf 9298167925027583557696)) (node (lf 128104984289417) (lf 7047258181) (lf 3187075) (lf 747687700647411724)) (node (lf 97318390276241) (lf 13503584176538450182190) (lf 9372062961325334003728) (lf 792711603769704462))) (node (node (node (lf 1206973497100812292) (lf 1044931877553012784) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 15503777927) (lf 70927023611969) (lf 1008898681950650408)) (node (lf 1351717) (lf 2023575) (lf 3326265) (lf 138553498501216)) (node (lf 59926672416811) (lf 1892455) (lf 1597464) (lf 1044926379994693644)) (node (lf 1499191) (lf 139104933028069) (lf 376856) (lf 8560054952304818077732))) (node (node (node (lf 9346855575561) (lf 1098982770468175932) (lf 9346855575561) (lf 9346855575561)) (lf 128107668906181) (lf 3252619) (lf 138550008840236)) (node (lf 1035927981128999074) (lf 6510321749) (lf 3424597) (lf 1062924286097981448)) (node (lf 59927477723149) (lf 108807751456828358694338600) (lf 79168729710608) (lf 96761050169356)) (node (lf 66524816023577) (lf 2039929) (lf 1144037459110920216) (lf 8781505953182282924068))))) (node (node (node (node (node (lf 90117) (lf 8560054953404329705510) (lf 90117) (lf 90117)) (lf 34638710399027) (lf 113643749955258445950943320) (lf 1144050653250650136)) (node (node (lf 44531361898505) (lf 1071971067906097212) (lf 44531361898505) (lf 44531361898505)) (lf 8560262138234951729288) (lf 3227913) (lf 15033172014)) (node (lf 31338833174565) (lf 1040479) (lf 3424599) (lf 738665109706276872)) (node (lf 96768634470564) (lf 136904835899561) (lf 79168729759760) (lf 4026990604))) (node (node (node (lf 10134560903) (lf 9445525692740786323498) (lf 10134560903) (lf 10134560903)) (lf 69823216672799) (lf 2072701) (lf 136347495284766)) (node (lf 96766755192968) (lf 130855844044942) (lf 3178789) (lf 138550679928886)) (node (lf 57727649128457) (lf 1876163) (lf 3309933) (lf 855758700152324104)) (node (lf 61027123585063) (lf 1639370194860933164) (lf 113259361976336) (lf 1062953972912341004))) (node (node (node (lf 110510650499207) (lf 1153014971685634090) (lf 110510650499207) (lf 110510650499207)) (lf 1630403) (lf 140754603131118) (lf 16912449566)) (node (lf 6510092319) (lf 102762974726248130400632900) (lf 3457327) (lf 9298276011418640646208)) (node (lf 32438747504683) (lf 7852564549) (lf 3506557) (lf 90163980304396)) (node (lf 105564995944592) (lf 131407344877774) (lf 136347495153688) (lf 1071934784022216718))) (node (node (node (lf 1171471) (lf 104457765879864) (lf 1171471) (lf 1171471)) (lf 57729259986953) (lf 141304359002361) (lf 136350717116456)) (node (lf 15369314469) (lf 8120901717) (lf 3350935) (lf 138555109113976)) (node (lf 59927477723179) (lf 16577798375) (lf 12215148598) (lf 801734195516096524)) (node (lf 105015642742935) (lf 8121147447) (lf 136347495383064) (lf 9445525689442251440164)))) (node (node (node (node (lf 13020446854) (lf 91263492096038) (lf 13020446854) (lf 13020446854)) (lf 68723839311931) (lf 113643749955257345633878072) (lf 92362869375006)) (node (node (lf 26939175837705) (lf 1153049056546455612) (lf 26939175837705) (lf 26939175837705)) (lf 1704132) (lf 3178765) (lf 16643981358)) (node (lf 26940786663433) (lf 106390194929471084095537232) (lf 3318163) (lf 6567806576947399835656)) (node (lf 129754184655012) (lf 1117020816129425576) (lf 92368640737296) (lf 127550328602636))) (node (node (node (lf 11208351879) (lf 855777391849963562) (lf 11208351879) (lf 11208351879)) (lf 17047224511) (lf 141304224719085) (lf 475166)) (node (lf 3691192343) (lf 44535523123217) (lf 3326245) (lf 15033172026)) (node (lf 128104447402149) (lf 1892547) (lf 3482023) (lf 1098953083654209544)) (node (lf 35737416622121) (lf 16980484325) (lf 9150593946049359642640) (lf 1153051255569743884))) (node (node (node (lf 900812294115631238) (lf 9002866885365735079978) (lf 900812294115631238) (lf 900812294115631238)) (lf 11953940559313576148996) (lf 140204243271870) (lf 819747494782418984)) (node (lf 303139) (lf 778329) (lf 3326257) (lf 136352864600136)) (node (lf 128654404575394) (lf 15638241477) (lf 3441023) (lf 1153011673150554124)) (node (lf 16308953267) (lf 16577896691) (lf 11274616856) (lf 7010510435711887654948))) (node (node (node (lf 43433863667727) (lf 129749620326456) (lf 43433863667727) (lf 43433863667727)) (lf 99135754527527676485877828) (lf 141304358969537) (lf 9150404810258172526636)) (node (lf 88858040197222780681601030) (lf 15101272265) (lf 3227973) (lf 738665108095467528)) (node (lf 59926672416805) (lf 16577781927) (lf 15033720928) (lf 882798990016725004)) (node (lf 1107989974220161174) (lf 16712130791) (lf 13825064984) (lf 855774093315112996)))) (node (node (node (node (lf 2483134469) (lf 1044926379994873894) (lf 2483134469) (lf 2483134469)) (lf 34638576148527) (lf 9445854497302812360920) (lf 1144006672784883742)) (node (node (lf 44533509398541) (lf 8707908142365311565886) (lf 44533509398541) (lf 44533509398541)) (lf 1695823) (lf 3326221) (lf 1144050653250650158)) (node (lf 57727112241161) (lf 17181712600) (lf 3514795) (lf 8560054936911655288840)) (node (lf 26941189316623) (lf 1925227) (lf 79168729890832) (lf 114354578489356))) (node (node (node (lf 1122313) (lf 1062942977796014122) (lf 1122313) (lf 1122313)) (lf 8657575993) (lf 17181941996) (lf 13825064990)) (node (lf 3825410057) (lf 123709085573265) (lf 3260711) (lf 12885590080)) (node (lf 97318121808009) (lf 1925283) (lf 3424633) (lf 765690004797243404)) (node (lf 11215841098488869093392) (lf 1135037413930598572) (lf 138548129792016) (lf 6272640660667535507470))) (node (node (node (lf 2885787659) (lf 1062946276330897456) (lf 2885787659) (lf 2885787659)) (lf 13490512007) (lf 70927023841345) (lf 1144006672784932904)) (node (lf 1368227) (lf 2023641) (lf 3211577) (lf 15033172052)) (node (lf 26941055131685) (lf 15906676901) (lf 10939924496) (lf 855775192826560524)) (node (lf 2007219) (lf 139104933028083) (lf 11543085080) (lf 765702100633337892))) (node (node (node (lf 113259362508934) (lf 1044939574134423612) (lf 113259362508934) (lf 113259362508934)) (lf 128106595147913) (lf 141304224555201) (lf 11543412780)) (node (lf 100616656707719) (lf 778333) (lf 3457359) (lf 74770817318920)) (node (lf 33538124849165) (lf 66527500509225) (lf 16913031292) (lf 1071950177184858124)) (node (lf 66524279136297) (lf 17114783975) (lf 15033171992) (lf 1062939679261163556)))) (node (node (node (node (lf 1006706695) (lf 8707908129171172032550) (lf 1006706695) (lf 1006706695)) (lf 69823216705583) (lf 1153058410180968664) (lf 1116987273641295902)) (node (lf 97316511015049) (lf 100949364644900102929432590) (lf 3408159) (lf 109963377180726)) (node (lf 57728185999397) (lf 876647) (lf 3309929) (lf 74770817679368)) (node (lf 25841409253391) (lf 16040960235) (lf 1008885487811117072) (lf 140746078781452))) (node (node (node (lf 79791760605864921497911300) (lf 936842186350624810) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 17181450430) (lf 115457101795695841518534718) (lf 15033171998)) (node (lf 4362330137) (lf 123709085524113) (lf 3244331) (lf 9371954901322555981888)) (node (lf 1044931881915957412) (lf 7047258149) (lf 3219847) (lf 765702099425329164)) (node (lf 106114751766673) (lf 13503516619794991923246) (lf 9372080975723843518480) (lf 78069352562702))) (node (node (node (lf 9887652990688889487364) (lf 1062946276330930224) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 8486430125394151096454) (lf 70926889590881) (lf 1144006672785031208)) (node (lf 10773096719422698307588) (lf 135254427353238) (lf 3359035) (lf 139653010145376)) (node (lf 33538124898341) (lf 7449944167) (lf 1597470) (lf 1062940778772611084)) (node (lf 31339772796967) (lf 16980582645) (lf 136347495284760) (lf 8707628904894762926116))) (node (node (node (lf 1140973581) (lf 1044942872669356092) (lf 1140973581) (lf 1140973581)) (lf 128106595131529) (lf 3350935) (lf 139649520484396)) (node (lf 1035920284480454790) (lf 8389402717) (lf 3490133) (lf 1098953083653816328)) (node (lf 97318390292645) (lf 13282196222757367775272) (lf 9663873040) (lf 1044931877552914444)) (node (lf 66524279021593) (lf 70926621122665) (lf 16643981336) (lf 765703199876530214))))) (node (node (node (node (node (lf 90119) (lf 8707628905994274553894) (lf 90119) (lf 90119)) (lf 34638710399019) (lf 113643749955258445950943288) (lf 1144052852273938456)) (node (node (lf 3288473615) (lf 1153035862406725692) (lf 3288473615) (lf 3288473615)) (lf 8560262142083443769480) (lf 3260681) (lf 1117015860944044078)) (node (lf 22542605918217) (lf 778271) (lf 3490135) (lf 6272640657369000624136)) (node (lf 1062946280693907620) (lf 128108474212521) (lf 9663922192) (lf 104457765847052))) (node (node (node (lf 11208302727) (lf 801734196187250730) (lf 11208302727) (lf 11208302727)) (lf 69823216607263) (lf 114852675792889672658419804) (lf 100059450884126)) (node (lf 114358941237384) (lf 130855776862350) (lf 3195173) (lf 139650191573046)) (node (lf 57728185999369) (lf 1876131) (lf 3342701) (lf 936823494652952584)) (node (lf 61026049777679) (lf 16980484331) (lf 9150512881256066826256) (lf 1071961172301299724))) (node (node (node (lf 110512261177481) (lf 8560145027595900534826) (lf 110512261177481) (lf 110512261177481)) (lf 1613893) (lf 140754603131070) (lf 17046683678)) (node (lf 4362280977) (lf 12544200349672429731908) (lf 3178801) (lf 9372062987713613070400)) (node (lf 90068884478223274941366282) (lf 6778560549) (lf 3359103) (lf 936838887815544844)) (node (lf 105564995911824) (lf 139654017663182) (lf 138546786844696) (lf 1152999578522845198))) (node (node (node (lf 25840603766799) (lf 107756703416376) (lf 25840603766799) (lf 25840603766799)) (lf 57729796874309) (lf 141304359002337) (lf 138549740404776)) (node (lf 15369347237) (lf 8120967257) (lf 3547567) (lf 139654620758136)) (node (lf 59926403964941) (lf 15638257863) (lf 1008911880586788928) (lf 93462246801420)) (node (lf 135802505322663) (lf 8523800631) (lf 139646432919576) (lf 801730897652367396)))) (node (node (node (node (lf 872488965) (lf 855775192826740774) (lf 872488965) (lf 872488965)) (lf 68723570860077) (lf 141303956300009) (lf 1008898681950502942)) (node (node (lf 44531361882121) (lf 1153051255569743932) (lf 44531361882121) (lf 44531361882121)) (lf 1933520) (lf 3195149) (lf 16912449582)) (node (lf 57727649128487) (lf 141302345441489) (lf 3375457) (lf 765686707202113544)) (node (lf 26941189349415) (lf 1049465172316979368) (lf 6715389541134645952528) (lf 129749620293644))) (node (node (node (lf 11208417415) (lf 882798990016839722) (lf 11208417415) (lf 11208417415)) (lf 17047216310) (lf 140754468897004) (lf 139646432919582)) (node (lf 3691241495) (lf 14027448521) (lf 3162407) (lf 1144037459110920250)) (node (lf 97318121824393) (lf 1892515) (lf 3252619) (lf 1152996279987961864)) (node (lf 26941189333009) (lf 139104127590573) (lf 9298167898639304491024) (lf 6272631653468280750094))) (node (node (node (lf 109962438189190) (lf 8707908131370195288106) (lf 109962438189190) (lf 109962438189190)) (lf 125357748953282) (lf 2105473) (lf 92362869424168)) (node (lf 319523) (lf 974937) (lf 3162419) (lf 123159127523406)) (node (lf 128654404575394) (lf 15638241445) (lf 3473791) (lf 765703198936973324)) (node (lf 133053122240674) (lf 135256306770098) (lf 1134999473395925016) (lf 6494019616045590200356))) (node (node (node (lf 81604190059559036492267526) (lf 130849266171960) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 99135754527527676485877768) (lf 141304358772929) (lf 11543199788)) (node (lf 88859811120685952419553314) (lf 16711950553) (lf 3293509) (lf 747672307484426248)) (node (lf 33538393350157) (lf 15503777959) (lf 15033983072) (lf 936842186350477324)) (node (lf 1107986125593821334) (lf 16712130743) (lf 1117005965339246616) (lf 882795691481989156)))) (node (node (node (node (lf 4630618117) (lf 1062940778772791334) (lf 4630618117) (lf 4630618117)) (lf 34638576148511) (lf 1153058410315284712) (lf 819749693805658142)) (node (lf 3288473609) (lf 44535523106831) (lf 3162383) (lf 1144052852273938478)) (node (lf 26940786647049) (lf 17181712592) (lf 3178857) (lf 8707628889501600137224)) (node (lf 61026184060967) (lf 7449976939) (lf 9664053264) (lf 127550328635404))) (node (node (node (lf 22541666230281) (lf 1071950177184972842) (lf 22541666230281) (lf 22541666230281)) (lf 8657575985) (lf 16980541676) (lf 1117005965339246622)) (node (lf 10330573028832560988168) (lf 15101206729) (lf 3309863) (lf 123158187999296)) (node (lf 128104984289445) (lf 8929278100447367282850) (lf 3449251) (lf 78069352218636)) (node (lf 11215908654132547092496) (lf 1957999) (lf 139647641436176) (lf 747675607495917582))) (node (node (node (lf 2885804043) (lf 882802288551755824) (lf 2885804043) (lf 2885804043)) (lf 15503843527) (lf 70927023808609) (lf 8264961092519480180776)) (node (lf 1400995) (lf 1777815) (lf 3277113) (lf 1144037459110920276)) (node (lf 33538393350187) (lf 16443547845) (lf 13087408144) (lf 882796790993436684)) (node (lf 2007205) (lf 16712114419) (lf 1116987273641295896) (lf 7010528450110397169700))) (node (node (node (lf 13825605775) (lf 1062953972912341052) (lf 13825605775) (lf 13825605775)) (lf 128107132035269) (lf 141303956119745) (lf 123156845821996)) (node (lf 127005875298439) (lf 761931) (lf 3375445) (lf 855758700151930888)) (node (lf 59927477723173) (lf 13282196222757368004648) (lf 17047249022) (lf 1153014971685486604)) (node (lf 66524279136281) (lf 17114783927) (lf 1117015860944044056) (lf 1071946878650122276)))) (node (node (node (node (lf 2617319431) (lf 792726996932493354) (lf 2617319431) (lf 2617319431)) (lf 69823216705567) (lf 8523849851) (lf 100059182383134)) (node (lf 114908697059465) (lf 131405666967695) (lf 3440927) (lf 12214501430)) (node (lf 57727112224777) (lf 1892581) (lf 3342697) (lf 855758700152291336)) (node (lf 61026049810471) (lf 15906726059) (lf 9664151568) (lf 882809985133166604))) (node (node (node (lf 79791760605869319544422404) (lf 1044928579018129450) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 17181450416) (lf 141304358953151) (lf 1117015860944044062)) (node (lf 6509813785) (lf 1008921229322158224) (lf 3309867) (lf 136352327729216)) (node (lf 1044928033423917192) (lf 7852630117) (lf 3375485) (lf 792723697592205324)) (node (lf 106114751733905) (lf 140203773485263) (lf 94560953024536) (lf 882783596854083598))) (node (node (node (lf 1206988890464952330) (lf 1071953475719888944) (lf 1206988890464952330) (lf 1206988890464952330)) (lf 1646665) (lf 70926889590849) (lf 105564391079976)) (node (lf 88255274378863047984037892) (lf 1777753) (lf 3391803) (lf 9298276029010826690656)) (node (lf 24741897609229) (lf 7047274535) (lf 1008898686447255592) (lf 1071947978161569804)) (node (lf 34638441930791) (lf 16712114405) (lf 12214255640) (lf 9445498667844487168036))) (node (node (node (lf 26939175854093) (lf 1071964470836232252) (lf 26939175854093) (lf 26939175854093)) (lf 128107668971721) (lf 3547567) (lf 100059450884142)) (node (lf 1035927981061849222) (lf 8389369941) (lf 3539285) (lf 639585917903945736)) (node (lf 130304007577771) (lf 13282196222757233557544) (lf 1116971880478343184) (lf 1062946276330831884)) (node (lf 11511056563710617518104) (lf 70926621122617) (lf 16912449560) (lf 765703200144965670))))) (node (node (node (node (node (lf 1335431) (lf 9002776811174164250662) (lf 1335431) (lf 1335431)) (lf 33539064487979) (lf 113643749955258445950812216) (lf 92362064068638)) (node (node (lf 44533509398543) (lf 1071984262045827132) (lf 44533509398543) (lf 44533509398543)) (lf 8560262142083443753096) (lf 3293449) (lf 1135030259721961518)) (node (lf 57727112241189) (lf 1843297) (lf 3391835) (lf 747672308961034248)) (node (lf 129754184655018) (lf 136904835670185) (lf 1116971880478392336) (lf 107756703383564))) (node (node (node (lf 13355786375) (lf 7010564482205951082538) (lf 13355786375) (lf 13355786375)) (lf 140200686117047) (lf 114852675792889672658288700) (lf 12214255646)) (node (lf 114361021636744) (lf 1712209) (lf 3227941) (lf 13422362682)) (node (lf 97318121824421) (lf 1925351) (lf 3162479) (lf 1044909887320457224)) (node (lf 91277957943850287122169870) (lf 139104127639725) (lf 9664364560) (lf 1098982770468175884))) (node (node (node (lf 92368641532038) (lf 8707718980185845383210) (lf 92368641532038) (lf 92368641532038)) (lf 55531042054213) (lf 140754603065534) (lf 1144052852273938462)) (node (lf 6509764625) (lf 12544308438262711230546) (lf 3211569) (lf 9372081002112122585152)) (node (lf 90068884532267569981440010) (lf 15906709733) (lf 3383707) (lf 1044925280483049484)) (node (lf 864788446778294416) (lf 139654017630414) (lf 92362064068632) (lf 6272640672762163413028))) (node (node (node (lf 43432789811215) (lf 114354578489400) (lf 43432789811215) (lf 43432789811215)) (lf 57729259970569) (lf 141304359002305) (lf 139649252048936)) (node (lf 1026915284316102818) (lf 5973286937) (lf 3178821) (lf 139654889193596)) (node (lf 33538393350181) (lf 15638257831) (lf 12886237248) (lf 93462515236876)) (node (lf 855784546461073558) (lf 16712130803) (lf 12885426200) (lf 90163980468260)))) (node (node (node (node (lf 2483101701) (lf 882796790993616934) (lf 2483101701) (lf 2483101701)) (lf 1423205656265465914) (lf 141303956283625) (lf 11274616862)) (node (node (lf 3288473613) (lf 1153052355081388092) (lf 3288473613) (lf 3288473613)) (lf 1933508) (lf 3244301) (lf 17046683694)) (node (lf 31338833174537) (lf 140752589619408) (lf 3408225) (lf 765686707470549000)) (node (lf 26941189349391) (lf 1117020816129196200) (lf 94567664025616) (lf 104457765879820))) (node (node (node (lf 13356032135) (lf 936842186350592042) (lf 13356032135) (lf 13356032135)) (lf 1581121) (lf 140754468897004) (lf 12885426206)) (node (lf 12282159239) (lf 15101206735) (lf 3211559) (lf 1144052852273938490)) (node (lf 128104984289447) (lf 1990891) (lf 3375481) (lf 8707908112678497615880)) (node (lf 35737416622097) (lf 15906676909) (lf 9371954874934276915216) (lf 738668408241160206))) (node (node (node (lf 109962438246537) (lf 9445795908718429044778) (lf 109962438246537) (lf 109962438246537)) (lf 5302198343) (lf 70927023841401) (lf 1008898681950552104)) (node (lf 352291) (lf 103367511432038938879508502) (lf 3522871) (lf 136353267253326)) (node (lf 15704875170) (lf 16443613413) (lf 3506559) (lf 91263223513100)) (node (lf 1466533) (lf 2007157) (lf 819749693805658136) (lf 6567806592340562624548))) (node (node (node (lf 113809185431687) (lf 140746078781496) (lf 113809185431687) (lf 113809185431687)) (lf 128106595147973) (lf 141304224751841) (lf 105564659515436)) (node (lf 88859811084653856798556166) (lf 16711885001) (lf 3342661) (lf 765686706262343688)) (node (lf 59927477755949) (lf 9076870068535266164902) (lf 16644595832) (lf 1044928579017981964)) (node (lf 1107989974220062870) (lf 17114783987) (lf 688152) (lf 936838887815741476)))) (node (node (node (node (lf 4630814725) (lf 1071947978161750054) (lf 4630814725) (lf 4630814725)) (lf 69823216705591) (lf 1153058410315284696) (lf 94561892663326)) (node (lf 5435957257) (lf 61028197556239) (lf 3375385) (lf 12214288438)) (node (lf 57727649128485) (lf 843877) (lf 3211625) (lf 9002776794681489833992)) (node (lf 61026184060943) (lf 7315742763) (lf 1116971880478523408) (lf 129749620326412))) (node (node (node (lf 40133852274697) (lf 855777391849996330) (lf 40133852274697) (lf 40133852274697)) (lf 141300197744817) (lf 2089087) (lf 688158)) (node (lf 10551960982613777367054) (lf 14027399313) (lf 3326247) (lf 9150593972437638709312)) (node (lf 128104447385737) (lf 7315726437) (lf 3539321) (lf 855761998686830604)) (node (lf 106114751766697) (lf 69826438094895) (lf 9298275985030361579536) (lf 765690006005432334))) (node (node (node (lf 9887652990688889487364) (lf 936845484885508144) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 13893165191) (lf 70927023808577) (lf 9371765736944066543656)) (node (lf 1466531) (lf 2023623) (lf 3309881) (lf 136354475212896)) (node (lf 26941055131661) (lf 15369543845) (lf 1335320) (lf 936839987327189004)) (node (lf 16376021156) (lf 16980549875) (lf 3892690968) (lf 7674611236765148987428))) (node (node (node (lf 1187857) (lf 1071961172301299772) (lf 1187857) (lf 1187857)) (lf 114912455598217) (lf 1157564759124410592) (lf 136350985551916)) (node (lf 819747502366670982) (lf 12765696389844770111562) (lf 3391829) (lf 1044909887320064008)) (node (lf 59926403915789) (lf 13282128667113555558440) (lf 774698303697911824) (lf 96760781733900)) (node (lf 35737953443865) (lf 16577781943) (lf 1135030259721961496) (lf 1153011673150750756)))) (node (node (node (node (lf 2617368583) (lf 8560081977201117233194) (lf 2617368583) (lf 2617368583)) (lf 34638307647519) (lf 8389615675) (lf 3892690974)) (node (lf 114910844559503) (lf 130855844044998) (lf 3473695) (lf 123157516910646)) (node (lf 31339370061833) (lf 1925349) (lf 3178861) (lf 1044909887320424456)) (node (lf 61027123585067) (lf 16040943787) (lf 105562780467216) (lf 936853181466918924))) (node (node (node (lf 79791760605869320014209030) (lf 1062942977796046890) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 565315) (lf 141304358887615) (lf 1135030259721961502)) (node (lf 4362330129) (lf 696403) (lf 3326251) (lf 138551351017536)) (node (lf 1044931881915957384) (lf 7315693637) (lf 3416479) (lf 801730896981164044)) (node (lf 105564995944616) (lf 140203773452495) (lf 3892559896) (lf 936826793187835918))) (node (node (node (lf 1206988890263601156) (lf 1153018270220517424) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 57729259987013) (lf 70926889394241) (lf 123156577386536)) (node (lf 10773348923200854310916) (lf 6510288981) (lf 3506491) (lf 9372063005305799114848)) (node (lf 59926403964965) (lf 7449927719) (lf 1335342) (lf 1098969576328445964)) (node (lf 93696104730989123407757334) (lf 1135043461982863588) (lf 123151745237016) (lf 792723698397610020))) (node (node (node (lf 44531361898509) (lf 1153029265336860732) (lf 44531361898509) (lf 44531361898509)) (lf 128107132035209) (lf 3178761) (lf 12885426222)) (node (lf 1384489) (lf 794719) (lf 3359063) (lf 8559928836122088685576)) (node (lf 130303739125925) (lf 136904835915945) (lf 1134986279256260624) (lf 1153018270220419084)) (node (lf 11511308769138242404392) (lf 66528306077753) (lf 17046683672) (lf 7231889380094826070054))))))
set_option maxRecDepth 524288 in
private def p15079 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc5229bc5b5089e16ca180c30111e514c615c831489ff01ac1f8c3f1016d13f6063858883d30f8c0f44497894e123a23ec0bd0c8d0b2e165815308fa20740b9876082a7054c0b481670ecd11f60ad815d0ef10b2e16487df0e7a05843e642c985921cec0b687d28593055c0aa874284c7098c112821b0c49098e30e821d0cf9098613082170446187a130c21f0426088431640b5857e098427a84fd06f613fc23e8531016a098c2044261857e0b2c1648261016a125c23e84ff0a6e246a130c26104ce13fc297840884fb02b405585c284e309f413882da86cb0d941b182da8bbf0be4163442f8be617d431d4349869210ba286c50d05fd166e31485df0172166a2fac0b90b5115f62fa857c8c7b241c46945f58c7a170c06085f48c7b031c05c863c8afb15f42c380bd0b5515460db818a899f133c2a841e985c60f4417e81e885e70bcc46d89028a8b11ec1d1450d8a8a1432217c347085d12661ce849887e30fc414d44398842086c21c491b84be102248cc2c3070b0914145438187020e1419a491788ce10c247ec46b11f90efe1fa83be922b229c11f4913870e10621dfc22708890ef61df83bd0669096e12d82da84a3094414f4911912e10b21aac3550499243e037800a918f2384458c24d06a20a3244ec02b01f9151e231852987d2110a1f2c3e50a510e0e1c183348a7f009409d41e983d20b1a212c907084914ee010804887e313cc24f428385060f3616b841883970fc40e583cc8a730ca41ef4535869e0eca299c0af001514b61f08529883a10e2252c895094a06d21bec2f908b60f4417f837d058d149e1b480fc8a4b108421c451d839e04ac0f643a187420a32289c4a909220182013c02705b503a61f280e881bb0d1406e450b81a622c21cfc0d50a490c2e06688c6849703541cf414582262272075c0cd01d503be06680ee81db033407640cf819e05120a3c0cf028d08fe11f824a85930afc164429986020a62163c2bf058d0b0e15f82c285ff0bfc1854439860610e205bc305016d10ee181843a85370c0414d40db8196036a282c5130a09120e296848289d314ec27444e18a761382167c535059d142629a85328a0714fc28144db8a8e136a260c5470981138e271851c89df138c27744878a16121a26ac52909a9141e29c8526892b14e424a42f78a120bda281c50705ed0b3e28182ce8a0b141416745018a020b3a486c35d01e3033407842f387c60bca02ac0cf00a922de06988b6872303541c843c786d20a1a188c0d5078d0936120824c81cf034407340fd81a603f20a4c0d5029103ee06980fa81f3034c07c40f781a603da12dc24304b5053e06a814e829b03540a641cd81ae0732175c2eb062123ee11388fa92170fbc1e648cb81a6232a0a5c17b02952426175831291af0fcc46b44dd84a20b6a24dc4dd093509ce13982da920f13ec2a14905869a0e32188c2b5062115162a383030a8a10e2481c4210606085c1f2843892030f6c20a42c5857e0b12136c24f04d923fe06881d691fb0fa420b452b81ce075a27dc51309f5130e1ed8430880f035445840e9844203a20efc46307d21112074c0e903bd0b6629584c283d323d420341e783ce0b640f448fb87ea119c22248f9857e0f4416348f7853a01d247ac37b0a61137629f84dc8a8310742a048db91b614ba479c24f09ff151c27f82ce91e30fbc1f9833491df1534279c52b09e523b6239831291d70d9c1c648e985da0c4a473c3ed082d239615c831087cf0fac1f3833491c7068442e48e185620a2a46fc34707651446289851091bb0d8446cc347071913961ea83dd0669109e20f820b084d133e27284ce89ef236427b447585da11d246dc5470a89150618183e5044610e227cc4f9084e14d42a0447588ea0c4a46cc53f0a9111be176846e91af0d8422148d587a60f6419a44a18a261282237c46f0625234e20e842681bb005c06e44ad807612b429c847e86db0db41b582da91a30ccc193802501f5131e1a3838a894b131c25248cf85de0b6a1cfc39f029923361a38367025e0e2a02ac399034201540a248cb86ce04bc45b48c986c20f02463c055033605120f0c0d703c203e2276c50b09d9037e06580de918b09741bb425384a6002a461c05300bd2306028807d00ad106e00980cb0676037a20ac41505a6106a28cc52d0a3122fe1cd83b2891b14ec24644bb897611e444f48bd865e0f020e4c0cd03b6072224cc353076511f623e8498917700bc16d48b986c20e3245bc02b01f522d624684c78a76131a292c0f9064e053a23dc47b0a4912c629c84ac80b7023c02d447988f212c2262c4ad0a721312459c335001603d419a800b07ee02bc0f7414b824e0344073831f029513360ff84cd0a721342458c39d029522be25c848a915b09041ab824c897314e425c48ab85aa07ba454c5230923142c24848a7891e13ae29684ea914b014c0b2805e914703441ab80e691431484253c52d094d227e067801f033603ba44ec01d06ba03ba287c2690d950e461ce814e871f0e3c31842bb85d60aec188438f8c1e0dcc320427987220c741c7426f84f209bc16d4287873e0f0a140c28705a20a021bec50f06f714fc27b431786fa0c5c1bd489b84a20ab415043c7873e053a1e2c3c7064e0f1244cc3490711225e1d283ab06690bce17481f5080d0b2e15f82cb05e60b1a44ac0cb01b9) (q (ReplayFast.packedGroup 6 0x226601780fa84db02cc13642d985b21fca1eec3dd068e105225dc4bb06151f6e1b388b68e77226435a427184e209e22ddc981130516be1af81010289109e22e84268b5b05fc49e44bf897e115422d85ba897f16bc22785ac82bf057c3ed817902c61cea25bc4b7097e03bc00280ce9313029c021800a8b03031405d8580930f1cb4133887e930b09a42d049838d7a1b5c22c86e49303260436084550d69260622b84610db525fe32f897d8cc6116c3324141828204ec01280fc91f30ce413380010fae08fa288c45b089e1b6a17fc51105fd2396010800a8fe702b410a80b68fc3006c006807900751cf619c80cd047e13a4257417582ea1cf212bc29f0546095c03847498376092a1e4c1170fc9007e00f819301dd05d60ba83c902ce05a43cb43c982ea1df40b983c882eb05d40bb816b0ef11cf63a487e10e7a05e41e447e182de23923a4c7e10e9205b43f9425b86da096a47ac46508611b161fa844a8d87099c11f45df88da08ea176c2ed08d20c4a173c6c508be1b0a003c00700e10b7e16f85de816b0b9c05a45098a120a2a1e6c2d107991ba62cf84590b691a0603380650d011b0e36184590dd123960b8874291331b0422886be8d8b1b1422886c2904717fc22885fc81d307c4074451d87da075c20a8417069a0b5417781ed0a3a23aa353c3b103110e161d583bc85af0584411403185ae00c2162c3850589145e2748516893f0ebc0c58357051d1126156825085b3069c16c849e885b0fd41138448859b23d41664245848a0b12061c977018623942f342b991ae25c444c842c8187030c05d86a704ba22c415c85f2918f0b4415046a98562231a353c0bb12f20aec2f4452d8216247a284c351076513e627c88f889ef0ac41504403864e0eca154c6a705521aa21d0c54b0a12100a1c1c52d09ee13ea1bec37d07060a9c1d0497b88ee08ea472c0bd0d69109e05d80bf0af625e405d82b911ca0b742134979818625aa4bbc2eb057222c6458828a92b30ac414644278bc217bc1e8842692330d1406f4543805601c227dc2fd12b1109e17e84270a8613ec48c425388f2123a0c2c31d0785039607281848487090c1294975891a12024b9c3f5088525c61a38388895b033400e84ac92df09641b7495792ae11fa4b6c0a7053a028a4b5c0bb0be50d961b2838892d3008403842f7859e0bda4b3c47304790d2646b834892cb09fc13c4963839a075a07bc0f701f200b41b6496181a203540c1495f88ce10ca4aec2d305aa07b24adc23d0472089c23b495985c623e24abc4b101d522ae0db823c8533019c14c40478042011a412c2e305d217ba2c5c0b90b151f8e20f841d0d5914fe05c85ac8a4b0b4c4554425884a038429f804888170874292420982860822202c0c10af501062328444807f090c16d4001807e000402042cd880a0b34205438385c60e0a3e7c17710490b2608687e284c7055c3e7415382a60b22130c263086e098217fc2f905fd25561b084c681bb008c05840cb81960372285c17d0a15254e23985308f9b0b7c17e83d108b613e4163455984820a2c3e682b90ab10e0e1e8838292a3053c0c1494f87c214324a6c2b705151d1609980e68ab3156405c85548c3f1d1430f47cd8f9a15b24a5c4710985036606c815f02ea1f6a4a4c1350a55109607081b702810bfe16f82fe87070bf421282c686ff0dfc1c1437d85ca0df24a3c44d04792516106857892871a3c34184550d152506093834d01cd131636b86e308a21b920a2c01f098903360668144927f0d9c07c493d869a04dc07345158a0e145249dc6e708b21b62495c92b01bd24e61cb80ce8da30edc368493786d203e249ac02b01ed24c6498868e92670304310493188a21a0a497c39507451a162278684925b009407d4657804a03da327c0250c130d9c07d421f8c12184c10f86568c13089411086088b8f181c32780bd0b8d036e25380da9257125c02b492981ea07b20f5c1cf03d5247e00e891e924f0da407d492588c2117437049238732033a326c64d0ca608743034921816600e248fc35f01dd24761d483349237115436c45c98c1602f42e4490786d222da06dc01301b523ce177804c91b7005411f88a700b1234e0078894914300bc01582a090eb0e740be814c904b0d043f288a1074518961cd83690c491f9600988948fc7007c1ae84c5832606cc26280ee8faf13bc24447cf80a60634067452d889e14b23c0c27b06960932209c347069e104a1e4c7790fbe05dc42d41c9879207223b6c7e302e61dfa3b1c3ab08651cfe39f876d104a05cc3b1476d82b605743c0473f8f9e1f940b0873e8e8b1d143f7815d0f251d160b0815b0e89187e41d876d02e61f5a0afc8750c3e1d9c0af87428c3f059430f48758f2e1fcc0ae883e8fb721d40b081730fb521d63b8815b0e91211e083810d0fbd1e8e43a88d3108e05843d148d382c605e43b4487590ea20dc0b2878e913b119c11d47cd817a156233ec5cb017a183a323c83702ba1e3a314c35301cd189614e83c28b371e0c200879a861f0abc18745838f36057442145798b3615e406380bd0b050d261a4838a8c3f05dc3e9461d86d22272292c3e10a4917d612782ce8b7f0adc053458989c612aa286c4210a1901be12b806f054115e62df80c10af1146e1d8843286ef0cec25242c386ee00ec243851a84bf097c16142b38566) (ReplayFast.packedGroup 6 0x210a13bc27710fd166639687f70efa04141a385991031272e44789c50f8924360ee890c9393210c0b2879a93830a7414349a782ba1e6a4a8c9a510310cbe088886e86430c8419783b292931e0c49dc7e702ba20a21c2c7f50f320574420429f85620a341c2829e923b117436c47bb849e168a39dc27910b10eee1af83ba8d030cdc497445388a61cea232c4650b9518d600789c087930cec1e44363813e23da142c31d06c5090e12182848c471a0431180690c6903ce436882903421eea057c0af01e607b2368c6d10d19238e22f85b29193036435148998752254216dc2db03d90db6157829e85b70b6c1b68898856b0624147828d056a22b231ec63d058d20761a3859888a724ec22f84530db513061d7891c885305c421443b78eda217a161c443074e23c2154c7b911c6207214dc2a90d55096e13482c28437086c1db8069053507961d8895e834f13040d340e5866a0ebc07241e383c6079412d485386660c941d9483f820e202a3bec72d0fee047444547778f3622340b288428ee324d432b80a2858700741ae82c2832f21040cb87b68edb1db4421816d0ee91db60ab81550f351d863b0876d0eee05bc3c6476d82f205b4429476190a21e0c0b8886a82d3101c219416782d21db40b3816d0e9505a63cd87f702d2217a0acc76102b21dc40ab877c8ee3056441f816d0ee105660b7817102b21d9a45ec1930ff9105e1f384168c9b0e6c4644539863a14e2307c3e9134d172e4a4831281ef252407b458b836e06ec2e5858b0c1d192e19488bc8c17272433242238c16193210fc21f0446192a4e4c44f0cc5175e05985d6938f0dfc20a49c580420a7404e807293870cfc00a823e8f2f1e5c24049c18676047444a49bf8732067406744ad801a12b24dec9bd0d0526ee4dd868288830d841cd83c1088201c4137c34b04dd26361a6898c80e300a403849bd8cfe118434549bb8cfe117c34649b98256241a303c6070e0d145619b839506ea14541dc49b7830626ae16586a28c0f181c40946c18336068440b46538e32044c42c4607823a1f22111c6530446181a35fc6c10d7e113c35e445788ae26aa45ac8b5036526d6248808f00c1007e086801e93670434129801e93631354259492387360d3c21583b286f30d6412e837891cf0cdc1d146dd8322248a02dc1910732033c25e849100b51ae6277849300c1007e1ae801e8d6f239c49f452d832a14b2173c6b90dba0b9c35b473d84ce1cf2410c39b07851e5e24680588efb05543cb47618efa20843b081630ef120860bc816510391df63be882102c2216a4d7c1d501b126b618e831f07811ae61fc86b88d77002403846b98d761b7422a844f0d711b9637289ab88a61b8a36ec6bb08b2115c22986dc845308a44b9822a93530034046803a934b04b4492492b877a151a47cc01312551cf6008873c91df004447c43c982d20f2224cc17f0931237e1cd88de884b06dc21248b383ce22ca14dc8ef053522ee07e802d117526861b38927826224b2492c025124d244e1a088948dbf06740d1882a8ab71b7c33145598ab2156a36fc9a10ccd15be2b784610ad91b1e177891282bf09044a640d981b2057a35dc6bb05ce1b7a35dc9250d8e116c35d4695812e09a4000469382f61d12348c39b07660c741a888e107850fee38c8085810a1bf2135c3fb04d519e633c845508b61a5233cc69308a21a42295c8ff0a55174e1eb81ca8b03174c33c822f0b02030c30c46798cf219bc4a989a48ce30bac33849a58b1e02e430c46a38c321a8c2c780b90ba51a8e351844d0a6119ae33581f10c9206f42c8494985a6110a159c2b30785096e45d825a81d308cc42840ab815603a2361c94903ad015e02880568d4b004436146a38c3219d4058c0bd0ba500fe00480b1007d1a864c987068d3f0adc146469d90121ee40cd881c8d3703e449b83f308851a662e780ad0b79163605c858c8b2302e42c84697817619ba32dc0bb0ba5189e1cd853484af095c03a45dd8cfe1a0c230845f08b21a2c34685470d1d166609788ea8a2f145c18b428385de0a0a155c2ef07da244a14dc24f05560a6a231c1f910dd0e1e1c3865a874311cc18a42bb87b6118c218425f84be1a6431380bb0bb9097e2ee862704be02f434f425f9352166412f89530d45097e4d4859904be1a94236853084bf177423a86a105d226a42cc82bb0d36189c054830507c2269434b869d08160afc17e83d10a92152c1d0837b04be0b3a4d4c627017217724d3c2ef08312696228844f0d3e11d435049a3903a08dc421421b84360edc210843a8cb70bbc1424613853a0f12305c60b0432086c309460b8c16089432d41e781ae034c0f349a188aa197a361c3390d85015e0448056933f12c425c889f06360c2a4cec83d1026066c3e045b9911e210c0ce88188b5716e422885aa93371af422d86be933311cc11d48af915e033a4cbc677084e1862453c8a700bd24ae0bb83411255100e18e840286c70d8c137c26f0499233e1c6838b07da233a4cac86f0fee040c40c488980ee07023a3c16102b61d1a1d0c3e10742102a1fec99508020ff4444499591220ffc44549938232043c3e449919022040c3f7498f8e061c3c0ae86f2931b04d41c643f1849e0aac03383f093170d040bb87e4877706541dd44ff849e13fa4c1c2d30625082620f820d04112606070837f0275))) (q (ReplayFast.packedGroup 6 0x33c42180151032041c3cd801b092e1f9200ac05d0e5a0054000812d13ba192202ec63500ba12a2067c7f7002a101c00140558fee000c4478001019e210c1cc80550b721e6c4e688af00350156000888f11961f1402a84bd00bb124402e40db894e2462067c00300e721d400040158006223c000815102fa1e6c42189cd0732006c247848b094e12e406780550b721f14465888b067627743f240038006223400a89c90d72000200ac003111a1fdc0bb879a8007223c44680010006222c340851f09720054039872d01b6206406f8843137e014c3cd40df826605ec197864881b704cc0a5884300aa1f1404d804680e7005444786810a46124428f84b1000201cc40c80cd0d7216e2039c0010296210c3cd8053001a017a00ac015111d01763cd801b8026230a00ac6810a42129c3fb841b0f35000e446888f0002000c1a681350f36006c39686931086014c3278819137e12f4248805f002a1e0443f401b80021e6c447800d003604d40a5817b1032192402dc10f10dd006e421805300be122c25c805512721f1446585b880071fdc000888d00061cb43cd80130036007c3e2805100be123c25389951315007e04d8968803704e432740038fee0d043cd801b0006206200dc00f020a234c254849113a9000e3fb800111961f14028807911f1000642f800301b6217c00f888500e6222c02d801b000600043cd8093067a210c48a805300ba124426489db036501ce02d801b003e2214001800110be24f409b815111ba1e6c12e827b09da21fa02dc1670fee217c02d888b003e0f24442405b8fee059c42f80010036016c40c8101003e221403988430f36004c0498061091e122c25384b9112a0c6413140738622006a02dc361124d006e001801b003e221442f888f00b6210c3cd809300a601cc36e405b911e016c06f800302fe1264261867710de07541fe40df803e2214001800110be16b442183990f362764049805300e703bc25e405b803e221442f87f7092a1fdc00f888510be223c02d87c5010e06d42d7881880b7007c442885f111e016c40c8101032a1e6c0098093116a018202dc0730001007e001801f0037054400d885e803f000c06f80010f360a2443f801510be016c44781b111160ce4084884300a6017c453848f04ba11e44928819003e1f1404e853a8213000406f805b111e06c4445800306a61e6c144887f002a217c0bf89c501ce1f1409488c11366206202dc00301be1e6c144887f002a217c02d81151085016e029805a81bf000c0b3879b051221fc00a885f01be26d4254407382621f6a001c00110be22340b5810911160cdc03988850f3605c40498003111e249440c810d06ba118c0c94003866e1a044548523000603be248805c80e72234084888b10be05ac000879b02e201cc4478925103227143e2807d059101ce446800102d604243cd814510be05c4445839506b61a0428f852308f612c42838491099609dc40c810d032a007c1dd81b301de1f141498077003201ca13bc025025212dc02587c500ee014402e41458002217c19f8276821305ac000810903620c6a084c001111e0c6c42f879b000205ac49e8151026e0d3413f834310320d7c25b87c500fa0514084886e896f00844e9434384fe23aa0d8c27f120905ae446885f0fee05ac0d888850686125644583c98f36024c00985130791118e1cb818d0a8a12da1a1c1b100020c6e3c082908363223442f87f70f36062c0d88819036a222c08b87cf072a0e5c447824b108506c6009885f02d60d040008101122612a4255849108f606c20dac9a1000106c6460892f139501b600680510f2e1f82000c85f00da000406dc1510037101c3b6400180da036c396885f0036221404c879b001a018424784910a32120c26481b11116048c1348317036a118c00041b181b601b442f872d00361e6c0068885013201842478479091612e40d883431086276418d849510320074085818d01dd12561b0839b137204ac46e83c791360f0a1a1c06d01b6217c396801b0f360034442809900c2122c25c81b1067b05fc12541b18f36217c44789d1022b05fc203401b851221fc3cd801101160184247848b092211e4275848309721324352888b022a206400e810b0a5a223c00d884313b2063418d80ee822b1e6c144887f01a20d9c09588d9098e097411f855906320d0c4ec889110860e74272406d81b61cb442f888d0f3600340b8808b00c2124c23d81150f3605c4006808b00c2124c23d848b097201b40c9c31110850456446888f125e0cf40ea889080db05c41cb89d911ce222a00dc495011600341b089c10f8a006c02881151032042c0c98039036202ec036411586c20d341e3812b11360e3206dc72d10be1fdc00781150f36059c045806101b6123a4edc12110dd24560c7818d0f8a206409489068d7305ec0a444ed8126005448a806106320ce4245888b097216b44ec8842867f097419f89c302e21ae4276891500fa148c44289db0f89277e1a981810e89245600a8093122a01824eec11b10dd229e00a88a7047d276e13f89c511161a0444749d980a6098c0678819031e0d9c09588b70f891ae600a81710d72270a4ebc13501cd2756044806093a7027402549d19086014c36e40df8fee0d1400a80de924b04a4492490586c204dc48248a980c222a449749cf83aa10c24e6c05310ea) (q (ReplayFast.packedGroup 6 0x1eba131c743020e1e5212ec7d30f92066c3d7425384a6065a08ec11d0fe21c0c09287e6823b047408c811b0e4d0476434811d0e35096e443883d03421f02129c111020e1f9a11fc07b01121bf2118c0f9063a039a0fbc7990ea206743b341b586ba0cec1ba85890fc9069630381a5020e044c38141b38e1e1ca40d086fc8357067438341a58fe21c9c0828812832b06940ca8817033221020d2c83710ee0674406419790261f2408d880a832b068c0cf87fc83230624464418f8ea201fc3da418d86121a0a0a0c141102e1ff40d087b482830504360819d0f85050642081a50f6d048e0d583bc822f1de403d87b8820308f42dd40ef81de040408687f081df1f2408b88128007000c0778000823f16a4471859e81df0c440774099847a0172045c151029901a611e845280c301843db818d0f6901860c788bc80bf02640458792806f04ec1b481408007065c000800300c223a4219890900be08f401b405f80be1cea01bc85b10ba048c21b8191121203fc4bb811f036621640ca835b0a2a1b2c36785fb00d200dc3dc853b0e3106ce1a688d70711065e0008197047a04820cbc197000106c62b4857508b215b20d7c65d0cbe117c33241ab8ad215cc22f856c80bf08f402f885108021af40fb85fa832f08f40c94195880221420c9c43300bb01740b3c1670dae117c371419186da0b441874177915a0a3a030c23d00c105ae2da85b308a216a2030c00100c223a421985cb02450186000800300c205142dd843708660174118876110d221b44358681066e0e541ad851f0a42141c28c83b903560dd40b3c461123901860008061024314a4219845280c3000c1a680010b7610cc02e82310ec221b403088d707150186000843300ba08c43c181370256048438d880b00ee01820a5c9310d19006e332801b0cbd00ee006803a828b075420a41238d7e115c372845d0dcd0486219805100ba06bc4de411f8b3e16c422e85b2821f14a42294061801a14b4129806082130d242dd40ef830e056435140df897e16ac2db40db9212013a042c8d507ce1064168836e80e71a2c341845b0d19017e332865d08ba198a02ec99b0d69016e091810b1025016633c86890d0a1a1a02bc5a90b6211542da4055898a144448d86e680a316cc2d4845b0b61012e0258727023e21a2025c12302421c6a00fc0950109006e22886668033065c0c8818f0f85000e0018000802f216408d8850802b0c2435a400f86d603f2001c17503161a8a000c001002a003c0c08353000603fc07340038002000c00a800f03020d4c4eb888b13be1cb43cd89cd001a006440c801d002e0a24442808d04d201644ba803a802f000400a800f0302277c396835313ae222c3cd89cd10fe261c19c808911b5003e0018001002a1fdc00780ff003e1cb44d28819020e222c46e825d04f621fc0258017068a08fc42184ef09261e6c0ae801a803f1fdc1cd8033020a1df42cc881906c2232c1e3400f8fee00540018001001e1cb402588430f36004c0ae801b091e129c44a80cb067621fc445813904f62372007c7f7001e007c40c8051110a012c421879b02ba006c247848301be21ba028c7f7002a0a2443f879b068a012c421815d0036125c469404b80e6005200fc7f70066000c00a800106d2208400f88a101f604bc445850b1086269c02e401f80020054001836910421894156879b0f8a207402a40158006000400a888b003e012c39689a5065e2062025c01f002a222c092886e803f007c0008003111a0054445879b066e014439689a5026620641ae805705220d5c451869302a2210c1cb84bb07461f14290809b00421464462804a80af269440c813301420d8c3e2805710860e5c0b284ba80af05ec0e04051911a0054445879b066e003402b881900a22214046825a80a30054445805710320d7400080030f36003400f805b0f8a014403c8059091e11e444f810f1085016e00083630005015e0008003111a0054445879b001a007c19b81270032241c0a581510f8a210c02b83970a8a124a00fc0151116000c00087f7003e1df40838950803f000c446879b02ee262c25484910036064a00cc03306d2049c07d88a3003221fc4c386a5002213bc244888900750056001800106c2005440c80ef003e263402d8144803f03bc07f8001002a20643cd888d0fee05dc082872d003e210c0c483970036122c25c830b0f8a026c0e0401f802a206407787f7020a1cb400080030f36004c446817701fe0d84143801f0f8a226c028838d00be0d2c24780db10fd03be0008003002a20643cd8361111a03bc3fb898d021e210c08481458e5a06c413d8290821300740068109091e2292087c17b0495042612e84eb0906270c4d4887f04ea2212077c0030f360d8444681770026262c25484910036018402f884300a20a1c3e2829d110a0a4404687810e59036e00b80da81bf007404b8920802b000c1b08001025e24dc07d802f005a233c18f834d0786228418882b103120702001c001111e000c00a89df0e5a037c44580ef1032044c3cd89cd001a21d42dc873d123e21fc2578289091a2214046805881df037c4458001000600544ef8181024e228c3cd887f130e273419c888911b5037e0008003002a033e1a9818113ad00563fb8015019e160a02ac88b0e5a1df403c806d04d2261c1448884802b1fdc02a888b0676) (ReplayFast.packedGroup 6 0x5fc03089010295021e480801a808f023c00180070736024c04388750c26011c04d80cb012a06ec0d283630d45032e1a581bf03020692023c00700060e6c0438093011e07140e08095008e06942c540878006001c1cd8087078a0f0412a84f6810f000c003839b011e024c04380950616070204ac353030224041d940878126001c00181f7010e0d2c1cd81a501420f141e082550541021e1a581c706da0604043409380061934003408f8006001c080855b0b7625541cd808f03760f141e0825505620a8404d88e111460692047c5bb12aa07040c0830a810f09d403d819080ff1fc4065887a80fb021c03e807e810f021c39a400780060e44003407f8f7201fc42b40878ef2021c3c9408d93be0782040c081011e025203ec09300fa1efa042c23501d1017e042808d10ae017c392408d811a024c38c408f811e0202042c77900be1bca003c007010a05140a04085810a08f400180cf000d016e085805b101107de0c086288283050411e81f7000e000c068805d0886156419c43338ade15a202dc10b00b508a62ac889683ef0504080405b80b61c1a04ac0950de50506001800706a606040a081f7037a039a0fbc5bb0452111a0cac1bd0c510506003814103aa10c40fb4141800e000c1a980d10ab20504039894302cf110c1d288f0800f26dc0b38007037a02162ee82290329001e0428333000e14a40fbc07303ee0cf402840078666021400184430d76001c19cc3ef07e6225a199c08502820ccc294807286671564001844307de0fcc2af8896866314a402e41ab8762000a042c16706de000c0db8339070e0dfc0fb83dd010a0ecc0b583330662022447281aa810b000c0b38339070e0dfc0fb83dd03260e9419e85550aa602121bfc3dd0ac2052c0c983a50abe02164e3837f01090e1e4a181f700ae0cf6044896903550ce60a0814b0282250c0b3800303260e9419e81410672250a19ec33d08290dbe00181c30762114a1b6c6e90b51064e1e98430831b167c2d884610b51059e4db818d02ce064c0dd86a30ca2050404f83638c3e0c2432f419382ce06340c9435f8fe21e540ae883c8593191c3f5418d936e0b240b3835f03761a8c08180a1031a187a1afc1410633026c08142c9832e040c164831906121a0c0fb80910b510b2613f804e858717ec22a85fe81df03bc404884710b1059e0b381831356059e001835f038a06fc2ee809f01360b240ca85590612059c0d7834b0aba08ae1d682c282cf000c0d283470d6a15ac11584530a52059a115c2c304550d7e0a085dc84eb09d43da43578cba197c23086628697197432f84590ccd0d163db87af02ba1cd2154c0f7127d006600c82a88683250c2ad8057035a0aa2025c04b10b221440928718802f250c2ad8057035a005c3ef42878b361e52041c083050d03de1b38609005e03da19bc1270e8a0c74496429191e61062019c03303c107ae1fa869a803f007c1fd408183d61c6200fc01f01021ee2137c2670a2e1a92131c3091101066e0cd8766847f267c251408381061e4c03c87be810702340418734804f1efc0cd883a802b08cc00a40238046009a030c0610d3907ae0448778821b12943f7410b8ca6043408587268077007401d41e1847e1cd404086f28327162c0e0419184c61d420bdc3090122166c36b4121812e1bca07bc02d119d000e0bd800301ee00040938191032605ec00180f70002049c0c883110241064e0db814881ef05ec000800303d603dc0c981e1037625040a241e1800600040bd81eb01ee064c219845307d214a42228369126e07840ea851c832710cc0c9805503760efc11840f783d605ec0008003032203dc219826f03760522137c00108a60c4429440f783261d240dd80f702d201520f5c17b04de07ac0bb82ef03aa1adc20a41eb84de10cc0008055032605ec07b8369126e03ec01683f5044e07aa137c17b0002000c0c881c504de0e7c188842c84df00040bd82910866006c19b83ed04de0c6c08e426f87da1824016826f051d0cde32b893f065d0c6e20c82ef009d0a46001817b000207141488433067e0cdc18d433f934a10b432b4291868a00020bdc00306960d5c19f817b037606f40ea80e7069a10520bdc33f0696000c1af833f06ae0d2c0008003086605dc177817b03aa23f20bdc1770382052c0bd8291078a0d8c44d4291852211240bb433f86ae0d2c001833f037606f4451828e867f0004219805106820cfa1b1c8f705190d5e1a580010006064c1ab835f826a05121abc34b0002064c0908357028a0d3434f88b886af0d2c00181c301c20712090c0010242064a1a5c00103220c441ab852900060d7c1a58551000210cc00d830b02061e04147435f800204841abc0010006064c1a58551086625fc185810312ca0a321a5c001029206421a2c43300a90d0e2bd80c10b810d06063842e867f17ec217845b0bf90cf61ec85590282157c04243398ab205042af837e81ef10b407b4337877e24da197c11d00350c6e02a897f085a24fc08e43199322219a187c60b12fa1982185c1970b150b46081858a8593204441d819d1105041629d813c8207040c350880a8207040c08289930fcd040e38181030e350a4e2b8856b08be159a148c0750281094e1e6838683571c3c0d58728832f065c129886902061fc2143c7250de601fc37e4277880215f213ac7c1020e)))) (q (q (ReplayFast.packedGroup 6 0x17c0418253080e0d7c30f8985131d017e0108289050500861e680d3057a0e941528369078200840ef822700bd011e0698367025e04ac4db839d0ab2011a038c3b1080d01860f08050809b034c1ee83e70635009e00d801f023d006e0308027000e021c03f80610ab2009c0038003003616ec229834b07ba06fc2ee817d03020e9c079802f04b6046c016c02d0fe900be0698367071a0bbc046401b80fe01840138007000606ec351801b119a156c4a1850b04b603cc092811b03660cdc1c2802d8f5e06843e9401b80fe06ec0308027000e000c1ee840700e201340a5801b076603cc19388d101f606cc017802d0232049407388cf0fe10136003802700fe06ec047800307ba01c41f680f708320bbc04980250099024e08e80ca811f2504480407180fe06ec3518061004e001c00180f9127e195c118836b023a106432882ef00e101fe0308027000e01fc043c1eb088501fe11e802708a616ec003800312020f742ac80d306ce0e34177808d074e0e7407389b680c3001c1b48003004e208407d82b11141016e030887c804f009c0dc86a3037a001c096812f024e03fc069800300b615642ee840700e20adc140825306a216ec0b3805c80e306cc4a4838506be100413780610512187c2878355082901863de81a11071016e01381b90d46001c096812f024e000c1cd83690786092c4a4835f08020ac444d861f05420f34287898e80271e443f6887b10aa004c1bb402780c2009c02d823d066101a64de840700310186001800700b6009c06985590456101c00c86830c4202f42ec405f8012149a013c311000e009c4db405b80d2000c003855900b608f40808019073a06ac0a6405b81a60e6c1b489ad0c960cd2023c19311aa271a013c1290145008646a8414800f023c013805b000e0714010400780b6023c01381c5000e000c01388dd00be023c02d811f00ba011c038807d04fe007a02dc07f0042009c047805f035e000c0df8181032d0086023808f00be01741f48027035e000c077805b09320a440108061137501fe047805f004e06bc001800706c2237446f807f0302208418c889a80ff001c001802711ba0e6c1b083c30b7e09ec470405f8006023c013814500fe017c084819706ad01fe0c081be80e30fa41cd836111ba0f0c177807109b9017e15d8046804f011c04780e900ba000c003805f004e01fc04381c3023e060404881390c1e0412043c00303721a4203fc39b013e0a741e182bd06c2183a013c05f008e023c074805d07d20fe407f8003000e01fc049811f0106277c09c84150c4e05440be89bb004e267412e818f036a021a049c39b03720ecc18e8413118e208203fc05f011e03a402e83f901fe000c003839b012a0a240e189bb02a205f40c0808704ba047c049807f06761f9425584e302160f0c1bc82bc8217001c023808f01d2017402f8003012a0a4c0e1811f01260ebc09183d5082902561cd81b90281017e02f813b01d2000c003839b06a603841d9405f800e025409080e9011e042c09b805f023d0486001800706c20e6c1e18095026e25b2085c10b011e03a402e82930006001c1cd829d0ab20f0c18e832913020eca085c08f01d2001c08589ba81d305140478003027a0612048c0e90122048209ec14502f6026c09e417b828a023c0018185028a023c0018007073606e4351817b0322277c0a680158c3e00544a44191814a05ee0a280a1027b05ec4e7813c82f705140478003030a0514001800706c220840bd829d10ea04d404781b90d46252430f88e1061208cc1208565121d05ee0a28003000e0d84410808f02f606161d881c282ff07840c6417b91361aa20a2c003000e0e6c4e780ce82170c4403040cf936e0ec40a6408f800608f4067808f038206041858007000623741b088210302226c4b482d0811f042c001823d036e001c1cd83b3063a2084351835306420c8c3138325138e01cc06780510a120a7443a808e8217033c11e800302160ec40e0410b939e000c023889d019e001c4a5810b027a25a411e8047113a273c0018007019e21d44a581b70d46042c4a4814504ee26720a2c59512661a0a085c361104225c4156889b08820a2a013c0271021033e0018007047a06ec348823d008e22741088003000e0e6c0dd814d11f6042c06786a3037a06a41da89490c3e0c2434181450136252c4aa8197133a100433141458206029432c86550c1a018c0a182d8821708f40dd8003000e0e6c085814187660ac40c2410b847a028404f8003000e033c0dd86a3037a0e6c0a689490206252c4aa86630ca210044ce40cf83760652023c0cf008e08f2080c68f0d06116433f407f90261f0441e823f00fd023646a8416808f001c001839b07820cb4195864b135a023402380cf036e271c1ed83b2819f114c00180070c9a2404046408f811e021a049c13903c102362dd823d0b76011c0018007036e06f4351864d1286015c0468613019e277c04980e98f26022439240cf800e011c2dd8003036e1a8c3268943037a015c046861310ea187c049c09102f61e52046c08d010e06dc1cd814d011f09740ae807b0f6d021e3a8873510ea066a023c003000e0e6c04780930c9a011c010829107d60f02023c003000e023c023864d00b6021a04ac311136d024e0478093012a021a065c67d0cbd02560498047011e000c077835301ce) (q (ReplayFast.packedGroup 6 0x1d403d86fe80bf023c23a805f0062162c05c85a70b620f4427d81fb00ca0b3202fc08f002a013423a85fb003f17fc2f0821d003d00c6047823d047200542ac847505d625840058533093e0934458828f061a0abc1c8836500ea078c0c18425039e013c01882da809b089c2ef401f8bfe0e0c2f7401584be007c00a806d00bd007e2fe8015811e11d402f8015003e113418a83131212021c45580db05a60b5413881f1006a1c7c05c838e803f023c02f801508ea007c02f801503ea07a405c8636802b023c23a804d0032023c02f804d05d611d42ff80810b86005413e85410a9e128405b88b100ce0abc2f6408185d617fc040822d04c206dc2c5804f03e6021202fc08f08ea0244041808100be162a048c08f009b11d42368081062a0c4c15782d308860c4415a8181009a2082047c08f085d01f603e85c0811f0d0c0638585011b02f41a140878b1608f2042c78501121c72041c5370b61020611c823d08da08b2016c02d07e101fe05e85cc80d302e4315406586e60bac2d0406180c2019403440618afe01842fb407d818e161203cc2b7131101ce32085b100e302e42fd406d8172190a02fc25f0af616542d9805f0b6901a629f863e80cb02f427e40618182171202fc0ab0442133c1f2405d8c8a1154320405b8c8611443224059915a0d540eb405781ae23fa028c40d04e50136194853912c5012e4b183530a55006600c85fa809301e40364009889e0022023c11309590116165840702e9000e001885e806f1b443734033889a000a017c4d5090900b605682bf05c2093c16782f7093a0a5c3f9402787aa072a010c21500ca0084104402584320822010c49b0fe5007e05c864080371904321844f0c8900662fe844f0bfd005e1f0821a802b180c10e85e28027175421385bc801f004c00785c0802702ec05f857a801f02ec062858480130b8c1e882fd0c7900060018000800f26c40fe4003800e002400780030136150a001c015002e004c0038009001e232c001811d035d000e00b801500ba114c2948003002e005402e8007001e002446584150c4a189c0dc8091023d0056007801700260024001887507621a8c0e1809f0029005e00b8013000e002400788cb0032241c49a842d065d006600b822f0026001c004800f0056000c07f81b70032015420183bf01f900663518875119600ac1fc84150a6a189c19380fd03b2263c1af838512920d6c0ff826f09b2138c18b837504d20cec30f82890fd9005e0098009001e001c4658017120e021c00c811d0ab50066003800f0012232c4804017801e001c00481bd0a85004e003800f00060d4c0c0812701cd003e003800f0012004c11e88b706d600ac30489070522021c2dd4013800e003c0048907010e00ac304823d001e012c1a5400f8042004c04c8013000e0024015823d0b76005c2218973001d005e009823d000e000c1a9800901a60e6c1b4861d0666174c19a4013800e000c00d823d0026114c00c85288027001c00d81310006004c00f8009025208f42a381b107ba00ac06989b7073a0f9c20c82ef0091004e0018007003604c420a812901fe002403b8017013a0114203823d010a054435886b504c60d5435980130492091c132810d10ad006e00d823d010202142cf401b803600860018391136d006e00d8003000e00242948625014d006e003812b082a08f41ed8452802f04a44db4009800e006c0048021025a07140048007004204b400b801b067e009c02a4021802e00240038021125a195c1b4802d004a25cc1734025800e0024010892d06d60094304801b063500b60038009004224b41b48657002e006c216802700b20c3c06f81ad022d009e496836b004a182418d4021802e026400180070012005c00c823d021d0066094839b029e26da00bc0070012005c09689a5010e1564012860911a2000c4ef801b038205f4026855b128600b412d811b01e5005e0038009004a006c0018019004224b43048369010e0d0408a80168043006400380d3000600842ac823d0b7608ac03440218012001c00181290736033a00cc0070012009400d8003003224b446886090656013200cc0070012000c00d801f0042177403880188043002400381310006006c00f8547004e15641ee812901a626dc03e839d00420f9c3634027803608f41b6401f804a04c4094803705560122004c01b0012018400f8027005e002400d8003038205f4294814b02d600cc0d94027805e001c1b4893700060e6c00d8027038a0efc1e04027805e001c1b4893700060e6c00483c1077e009a017c057005e001c00f812f01fe002400d800300e60144023805c80af00bc294802f000e007c09780ff0012006c001814b08a605ac023c1b7080e096c041828900b500be004802f00360182017c0030736007c004801b07ba0ecc0db81e1023d007e00f8009003608f408f40098012006c003802f03c2063402b88fb0d3500be004801b02fe001c0178127025e06dc0f0804680b703cc0d9805b080209ba023c0470012006c2ca814901e609dc12d40478d46002400d8003073605344a4827706bd00be004801b003e08f40c640098012006c00181850012006c00380d30006007c1b6854707360da41e183b10326092c4db83530aaa24aa004c0070006011c48083470c1200241d2802e808f006c0038003008e08f40db81270d46) (ReplayFast.packedGroup 6 0x3042bd82c30bc2240c2a4837b0a9e085c17283e106060afc17c8035006200b42f5403f804a17f44a5803f0b8100962f084370012114417d841d0b8208742e08013041a176403c80250286136c41b87670a7a10a44d14017817e005a01fc03f045e030c007403f80ca11342fd83e10bde209421b85e700120be42f080c1043a1434205857b054e15241bd803f116101962fd843701f6179c00482c301820024009857b00ca10cc21881d50ba603a43b183a5013a020411e40fb845e02fc07bc0c30af5019e0a8806681eb054445f404b82a2214a022c151008900560a8804a8027005400940f382a2100a077c151064103a60a8816881cf054449140e582a21a42070c1510d8503660a884068177054412540b782a2228a05ac15101cd02a60a881c080f305440a4407382a2070a038c18b002501a60c18012803f05441d940178012005c2cf857b0176161200bc97700c500260318977002e007c2da85b300c611d42d885a7002a004c004859c803f005c031801f08ea190432180150026191431b862b00130834004401f802e02e42fe806300d202e400f406988ea01c200bc06308ea25dc039806312ee005c2ce80690bc1005e0318473074223b400b82a705ba02d405480790bfe17bc2e082af081617ac2a4854d049e0dec279829905ea02da054c063002e02d44bb83a111da0b742da857b0b4e161415f83e10606018c054840b0a960abc3dd82ce80f3018c05c8078816b11cc48489770b4217a405c8630802f018c239890901b202d400b80b90bd1005e03180b501b211d403880b501b202e405a83a10bfe0abc2f585e1002e176205bc2c7079e10c205ac0d9074223b416e8473121211d44bb85b50af616c42d385a1057e02a41f08305054e0abc2d1859d049e0c04210821d059e140429784f1093a152c05b843b052e140c07080e5080202d2072c26d08110386160826a81b325dc2c2807988ea190423983a1055e242432286310c6618ac00b862080c710bc2f980e10c7602a403c86d9002a004c3558683004a086426f84a1016e018c03586cd12b20ac434882a2816300cc42140798d5617cc03c80e10ad618ec18280a90162113423884670dae1b6c17483e1081610bc2a580190da61b2435482bf0bea1b32058c079047a038203cc0b10be61aac070801500261a0c03c8143042611342388467046e1b5c36d81f505e620ac1e78407086901e6070801500261aac341814302d202c42f981a9047610c403c80e1002a004c1ed81d50dae07d43e881730ec902c60708015002615ac12f85d3085e06f400580b101a6052406c83ab074a08a404e83f701ea08dc0f681d30861038631d896b0d69037e353801281b7178c106860081af00540a640d5912621140b1887281a700540ea80e706a610d2067c3ed016207ba065c559053d031e2ac8910818b156448740b18ab214ca055c5590701029e2ac83bc81471564478409d8ab222ca04ac5590669002e2ac800a80cb025422a83f900c9026604188430eea05cc3ee4065802a05244bb801312f6019404281bd1146039c1a9828e80cb11dc032409592ee0254370847d0c0902564bb80950bf20ba43f1801500261ab410680330daa0f4417e84f8812b005400980950bca107c10687cd0be1025605e845b0c5a18e420f837c8127044439c40918236041c3a7408d811a046c41f408d8f9204443f340878e9a05cc3e34085846e005400980818102020e041815b134d020e3fb81610e95020611b81a9002a004c3ba87dd02e6268a017c039005e07f202dc05b017a208a03ec81f0ede05b441e407b81aa03444b082cb002501e601989a280db05cc3ec406781ce258a032c3b70eda0b5c3bf405f82b2061c009405d90c61fa40ad882a809f062406c8012807f0adc162403585ca253a018c4a1015a02dc14a8504805b091447040138c3202c433a8581005a19cc00983830cd2089430c402d8cea00b433784750baa19d4016866f08ea186c05c867512ee163a016c65b0c31004e33d8675005a19bc0098469132e1602009c013005a19bc33a8031006a186c0fc85810d46185c105886e806b0bb433a4031802600b434b4013805a19bc33a858105da004a016c6750b0219b420f867305fa11b418a867108ea0efc01885bd0d3217542e78305042a0f8c29882af0aee00b42e840318cea11b41df8475006208f401a81f503f6185432481bd0b1900d6335861a806319d423684750062186c2988590806319d423683bf00621854298858c806319d42c086730d4607a2013c17910c1005600a80270376258400c83b1051e22b401a4027806200540dd823912c208f423580190ab2002c24f824d051e0ea41f383a912c208b401a8391004e14cc0e7892901c900d644c818a806300544bb8015037608e411e8477044e10fc21e803105e200fc4b0800b093e09341478391030603840e781d50ee209e4485896f098100c64b0801982be01e200ac019089a146c00a401b80ba18ea00cc01500360064237863b003601f200cc0150032006c00a80310c820f84310862b076210e414686370a9e0a9c17f4031802a006c0f286448037005404680198a3611cc2174015802a190c00a85b3017217f200ac015011e013423a80310036020c05c80188063023c23a805f0b820bac01881b70b1622c41c78279009e161401a82af0dee))) (q (q (ReplayFast.packedGroup 6 0x17416485c7004e0ffc0ad884a80730adc052403580da0474018c0310236056c06740318062058400381250dd500c606781250e0100be009800501b2030a00ac09108d608dc44e801f12ee06f40028013002a013c07982b7098e00860368025071d0056010846b046e227400f81bd000a004c02780f31042004c027889d01de0a2c22586c506a2073401a8014804308dc44e801f000a004c027804b00de002a00fc0cb011d004642487a502ba1fe2006c94500c1001e0568782800b004c048809302660014003800d00621c6a006c0130122024c0998237000a001c00687150e1e05e4377400d801a004c099812700220d7407f803b0026058c0b086f880231c2438381630e09001e11b80910126001409380ff00260044003816302c2007c3ad80130f4608bc01e401f82c202f2003c011000a004c003801d90d605943c14007800a004c0488011046e024c006812701fe001c40a81650ea1001e05980070025004611b809101260014006812701fe08bc00e88290ffa20dc0598010803b004c0028091003a20cc0bc8764803b004c0028091046e024c00680ff01660074003c0070f45007600980050122024c093880502f21d32006c127026604d407f801301aa003400e80e110790076117801d10d200f4409401d802608bc0b18871007a206a006c72f0e4e058c3894005812604cc09a80910026001400680f70e4d003600f8005012604d407f8091046e004c00e802101120034017816110d221cc05981dd0332255c01c402f801a022400e822f108a20c405981dd005d00860028093026a0244010876e807b066401e4021800a024c09a82370f42024c00f8005026a0664010403d803a02cc0ee81fd136203aa010c78b0f2a08142eb401f800a024c09381350122004c409880302c21d62002c093024e04cc0488013000a007c383870502c21bb200fc01f000a024c09980ff012208dc010871103ba1c3c11781d5039e1c5c38583ff040613340e4402186ba007c0028093026603fc11b80130042058401dc72303ba066407684b309aa08bc0ff83ff03aa1caa010c01f000a024c09980ff046e0d7411786f503ba066407684b309aa07fc1ff81d50df5007e00280930266024400980b70e35001604980ff012208dc0098005003e00f404480491052008441682670d4a1f5c01d4021905600741ae8013045e0a2441782691352011c23f84810dbe12c4270883501e200841098423041d01260b0886303321cf4023886504d20a24433403d803e001404981bd046e012401e8782809300140488764807b1e1410281990e7a1e1c1448789012e164a00fc0050126049c048801310161fec0b0874e800b024c09381bd01fe0244059800501120034477801f007a203c3fe828900a620443cb8694807b02cc04488ef002608bc0b087ff0512200434a8269090a012426a87b304020ffc12b80e7100d007e04980ff01660014044800d026a024411b8013045e0d7400e803908fe121425884d500e203c406681db04020ffc00f8161033a02740738876803f212c0e88826800b02cc049812701fe024411b8013045e00141cd802101ce119c1e08359003e1d7c1ff820109a6135c27484870d4a1a543aa82890ead007e059822f000e1e9c3b483ff0402134426b84b1090e227c34a87370c261e7a003c01d045e001a002c0b30126049c07f8091046e00143b487730e9a068c066873d096612d43b584d5090e0a2434a8100800b02cc049812701fe08dc117801f000a1d44008878e800b02cc0498127037a03fc11b800508e210ac07e87530ebe067c1ff85da803f08bc3ae87a500230074003c07103ba001a002c013003e0e4c05980fd0ea608140cf80050eaa0a243ab80970b29001613386a50022139c27784b90912051c002803c81fb02cc117819d019a1cf425984b509aa121c34a8101051203f43ce4101845e1e7c07ec1dd03f9027643c809d10c502de38681610de1024e00980b701f60a3a048c07900250236046809102e6058406781110f8d024605680910125032e18380ca81f70d4c05a40f78e26058437b40e181c21dbc0bc884c81c3058c0b087a880db0d7c3a3806c819f1f443b281731051032e2368008818701e402740c18e661cc40ad8734817f05543bd40bd82c61e32056c76502b61d02053c0830ee9028e079897080db01b43b740278faa1fe40d0819d0f6224d43e540038006009c3bf409d87fe21ca040c1e7019d01c6088890c80d30b2c034406b92ee25ea032c05701c101360ba8070807f188c2d2858700d6165a01ac3cb07bd00c639081630e1900b605d8528804b018c05e8016803f0d4c00f402186a603d200bc5c1002e03ec2f34017804215ec4bb80250bfa005c2ff80630bc2107c009820d0bde1f342fd846b000100860608063005a008412f8017009a17fa010c02d002600942fe85e100421762012c02501ee0094016c0bf0bcd009600b85ff11f6097c056889d042217642338557122e10cc1a783d7004a018c48485e90742119415383b5014e13fc2f54025880a005c2ff85570016245c1eb846708660d3c1e7801301d217842ec81430bde227410883a50452028c12c8443019607541da85eb05be054c03581a709e9005e01285e70b8210dc0168307002d00b601285e712f21702012c5c10bde10dc00480250bfa252c2fd803f04be) (ReplayFast.packedGroup 5 0x10ca00cc0190eed002e00980e9001300240698005002a006c11685d301a207540e7800b005e031a00dc00903aa245a004c0090036013a004c00912ee007a004c0df00e601a2003c307000e0022011c0110479006600c884f02f21dd200cc16102c61eaa001c025000500460098079000a017c00c83a508ce00140098045047201ec00581d501f60d4c00880288033032c0028013008a08e403d800b01f6004400c846b045a0fb40574019800a004c06c807b004600ac00c80a280470dc40028013008a08e403d800b01f603cc4ad8477087a008c17880198032023a011c8bb004604fa015c031005500a6014822d012a00be1fb80ae8053001411c81cb045900460e7801100260364002804c800f11b40034025804a05c40b6888c804b1eac0b7879a803f005c0318025019218ba00ec01f003a05940bc8828803b1d940b1801c803f20cc3c6816110d5001e4c1801f063a001c18f82b30885001e00f831f01ae001c027823d003e004c07180a8800f004c06c801f068e0d4c00982ed062a08f400a82af000e021200fc01305da00a447a895f008203644848953057208f41d082af03aa007a014c9090052004c0178176805300a4009804f005f03d42214029802602ec2214027869a019200dc3a5006a10ac00d895308ea035c4b3831312120e844cc82af03a6007c46682b912ba08b200fc0850026001e0368075000e0d1401f8287080224ea003c075000e100401f80c102c200ba00dc03508560e94009801b01ae23ec0348027003e001c0e9873f07ae0f6c014840100da23341a482b9037a02ac2bc8563040e076c0434029802601a447d857d037a0d24331802900d9001e0038161019d006e01a83db0856004c06c8027004a006a01ac3a5002600d40458068806b0014218403180fa05840ab8858805f05cc3d6402b8ede02fc3ca4029811a195c01840278106029c3ee81730161007e0028000802b08e4002823a802301a4002c0050122013c11b8005003e00540138471012225dc0de801300c6039407980ef009600a40178011007200d403f86108023039407980ef039a00ac39f803b002200dc158825100b2238201dc26104061aba017c0a10016010c4584029805e00e403680290446172410682c880730d1c1548080805f00ac106802f0b9200d41a3840f00cd00be04d80a100160a8c30f8043053500ae07c82c9043e065c08188d9082203740284029806a24b40464027802a007c11b806b002600140de8977005e030c215802700ae002a013c027004309e40104027808600e40218057013e03140158029078a009c26382851299009e02b806d048600d4292821f0cc6)) (q (ReplayFast.packedGroup 3 0x42cf40038c5e0006003800900060d4c0118001002606f405a40018016008c002800d0001002e01180050015002600480690006036400940098006004c06c8005001202640094009801200540de8010802b0024031805b000a000c00480630026005407283090a52187c15b8020802b0024008c00d0065000e00d80630026000c2268011003206f400a801d004e009402d40278066004c02a897d044e009c12f401d8026024400e402783e207cc06d4025805a013c4d780248033000c019801b001b00340094011928e000e00980030026001403c801880070044001401b8022006c11e4025882a073c013401b800a) (ReplayFast.packedGroup 1 0x3000a25dc000400380ee001400b800f0172000a002c00f00090006000801e800b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15079 : (runProg 6 (evenMask 217) (s15079,get4 s15079 0) p15079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  intro h16 h56 h70 h78 h87 h90 h92 h94 h102 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R (R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94) u110 110)
  have u74 := (R (R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94) u110 110)
  have u111 := (R u109 (R u77 Z2321 77) 109)
  have u105 := (R u109 (R u77 Z2324 77) 109)
  have u101 := (R u109 (R u77 Z2326 77) 109)
  have u125 := (R u109 (R u77 Z2327 77) 109)
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u76 := (R u90 (R u78 (R u74 Z497 74) 78) 90)
  have u66 := (R u90 (R u78 (R u74 Z502 74) 78) 90)
  have u106 := (R u90 (R u78 (R u74 Z504 74) 78) 90)
  have u13 := (R u77 Z618 77)
  have u79 := (R u109 (R u78 (R u77 Z648 77) 78) 109)
  have u69 := (R u109 (R u78 (R u77 Z653 77) 78) 109)
  have u93 := (R u109 (R u78 (R u77 Z654 77) 78) 109)
  have good : Claims4 f s15079 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z7495,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1439 u26 26),Z3070,(R Z5054 u76 76)⟩,⟨⟨(R u16 Z358 16),(R Z7782 u94 94),(R u16 Z358 16),(R u16 Z358 16)⟩,Z1886,Z3352,(R Z5569 u87 87)⟩,⟨Z990,(R u45 (R u43 Z2393 43) 45),Z3718,Z6780⟩,⟨Z1134,Z2664,(R Z4769 u79 79),(R (R Z6983 u70 70) u94 94)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7574,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1590,(R u45 Z3121 45),(R (R (R (R Z5231 u56 56) u79 79) u87 87) u120 120)⟩,⟨Z398,(R (R Z2044 u101 101) u111 111),Z3465,(R (R Z5702 u56 56) u120 120)⟩,⟨Z1007,(R u113 Z2508 113),Z3813,(R Z6844 u92 92)⟩,⟨Z1164,Z2734,(R (R Z4872 u56 56) u120 120),(R Z7011 u70 70)⟩⟩,⟨⟨⟨Z167,(R Z7602 u94 94),Z167,Z167⟩,(R u113 (R u65 Z1714 65) 113),Z3255,(R (R (R Z5307 u56 56) u79 79) u120 120)⟩,⟨(R u16 Z786 16),Z2172,Z3536,(R (R Z5785 u56 56) u120 120)⟩,⟨(R Z1041 u92 92),(R u49 Z2529 49),Z3876,(R (R Z6936 u70 70) u92 92)⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R Z2835 u87 87) u120 120),(R (R (R (R Z4933 u56 56) u76 76) u79 79) u120 120),(R Z7140 u94 94)⟩⟩,⟨⟨⟨(R (R Z273 u14 14) u38 38),Z7684,(R (R Z273 u14 14) u38 38),(R (R Z273 u14 14) u38 38)⟩,Z1841,Z3283,Z5411⟩,⟨(R u90 Z920 90),(R u43 Z2244 43),Z3599,Z5868⟩,⟨Z1103,(R u113 Z2602 113),(R (R (R Z4408 u56 56) u87 87) u120 120),(R Z6959 u70 70)⟩,⟨Z1397,(R u43 Z3005 43),(R (R (R (R Z5008 u56 56) u76 76) u93 93) u120 120),Z7430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7503 u94 94),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1490 u13 13),Z3076,(R Z5196 u79 79)⟩,⟨⟨(R u16 Z364 16),(R Z7789 u94 94),(R u16 Z364 16),(R u16 Z364 16)⟩,(R u102 Z1981 102),Z3359,(R Z5580 u87 87)⟩,⟨Z994,(R u16 Z2455 16),Z3737,Z6802⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z2675 u120 120),(R Z4782 u79 79),(R (R Z6995 u70 70) u92 92)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z7588 u92 92) u94 94),(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R (R Z1619 u79 79) u87 87) u93 93),Z3182,(R (R Z5263 u79 79) u93 93)⟩,⟨(R u43 Z519 43),Z2054,Z3495,(R (R (R Z5734 u56 56) u93 93) u120 120)⟩,⟨Z1018,(R u113 Z2512 113),Z3823,(R Z6853 u94 94)⟩,⟨Z1201,(R u102 Z2770 102),(R (R Z4894 u56 56) u120 120),(R Z7027 u70 70)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z7609,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,Z1746,(R Z3262 u111 111),(R (R Z5323 u56 56) u120 120)⟩,⟨(R u16 Z796 16),(R Z2179 u10 10),Z3550,(R (R Z5807 u56 56) u120 120)⟩,⟨(R (R (R Z1089 u69 69) u87 87) u93 93),(R u113 Z2550 113),Z3882,(R Z6942 u70 70)⟩,⟨(R Z1276 u26 26),(R u49 Z2902 49),(R (R Z4941 u76 76) u93 93),(R Z7402 u94 94)⟩⟩,⟨⟨⟨Z310,(R (R Z7736 u92 92) u94 94),Z310,Z310⟩,Z1856,Z3296,(R (R (R Z5427 u56 56) u87 87) u120 120)⟩,⟨Z941,(R u43 Z2252 43),Z3633,Z5872⟩,⟨Z1107,(R u113 Z2614 113),(R (R Z4576 u56 56) u120 120),(R Z6963 u70 70)⟩,⟨(R Z1408 u92 92),(R u107 Z3031 107),(R (R (R Z5025 u56 56) u76 76) u120 120),(R Z7445 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z7533 u94 94),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1572,Z3095,(R Z5206 u79 79)⟩,⟨⟨(R u16 Z368 16),(R Z7796 u94 94),(R u16 Z368 16),(R u16 Z368 16)⟩,(R (R u102 (R Z1995 u70 70) 102) u110 110),Z3378,(R Z5584 u87 87)⟩,⟨Z998,(R (R (R Z2483 u80 80) u110 110) u111 111),Z3762,Z6810⟩,⟨Z1152,(R Z2680 u120 120),Z4810,(R (R Z7002 u70 70) u94 94)⟩⟩,⟨⟨⟨Z139,(R Z7592 u92 92),Z139,Z139⟩,Z1643,(R (R (R Z3207 u94 94) u110 110) u125 125),(R (R (R Z5281 u56 56) u79 79) u120 120)⟩,⟨(R (R (R Z559 u73 73) u76 76) u79 79),(R u102 Z2079 102),Z3501,(R (R Z5757 u56 56) u120 120)⟩,⟨Z1025,(R u113 Z2516 113),Z3859,(R Z6886 u70 70)⟩,⟨Z1222,(R u102 Z2780 102),(R (R Z4898 u56 56) u120 120),Z7074⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7643 u92 92) u94 94),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u107 Z1815 107),Z3267,(R (R (R Z5336 u56 56) u87 87) u120 120)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u107 Z2228 107),Z3581,(R (R Z5848 u56 56) u120 120)⟩,⟨Z1095,(R u113 Z2554 113),Z3886,(R (R Z6950 u70 70) u94 94)⟩,⟨(R u90 Z1342 90),Z2958,(R Z4959 u76 76),(R Z7413 u92 92)⟩⟩,⟨⟨⟨(R (R (R Z347 u69 69) u79 79) u87 87),(R Z7759 u92 92),(R (R (R Z347 u69 69) u79 79) u87 87),(R (R (R Z347 u69 69) u79 79) u87 87)⟩,Z1869,Z3303,(R (R Z5477 u56 56) u120 120)⟩,⟨Z960,(R (R Z2294 u76 76) u106 106),Z3652,(R (R Z6721 u70 70) u92 92)⟩,⟨Z1111,Z2628,(R (R Z4714 u56 56) u120 120),(R Z6967 u70 70)⟩,⟨Z1421,(R u107 Z3041 107),(R (R Z5046 u76 76) u106 106),(R Z7456 u94 94)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z7538 u94 94),Z88,Z88⟩,Z1586,(R Z3103 u92 92),(R (R (R Z5218 u56 56) u79 79) u120 120)⟩,⟨Z372,Z2018,Z3439,(R (R Z5668 u56 56) u120 120)⟩,⟨Z1003,(R u49 Z2491 49),Z3795,(R Z6820 u94 94)⟩,⟨Z1159,(R u49 Z2694 49),(R (R Z4845 u56 56) u120 120),(R (R Z7006 u70 70) u94 94)⟩⟩,⟨⟨⟨Z162,(R Z7598 u94 94),Z162,Z162⟩,(R (R (R Z1672 u80 80) u92 92) u94 94),Z3234,(R (R Z5302 u79 79) u106 106)⟩,⟨(R u16 Z782 16),(R u102 Z2090 102),Z3517,Z5781⟩,⟨Z1034,(R u49 Z2525 49),Z3866,(R Z6932 u70 70)⟩,⟨Z1239,(R Z2809 u56 56),Z4902,(R Z7109 u94 94)⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z7655 u94 94),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,(R u107 Z1830 107),Z3274,(R Z5368 u93 93)⟩,⟨Z883,(R u107 Z2240 107),Z3587,(R (R Z5864 u56 56) u120 120)⟩,⟨Z1099,Z2575,(R (R (R Z4108 u56 56) u76 76) u120 120),(R Z6954 u70 70)⟩,⟨Z1360,Z2983,(R (R (R (R Z4975 u56 56) u76 76) u87 87) u120 120),Z7418⟩⟩,⟨⟨⟨Z354,(R Z7774 u94 94),Z354,Z354⟩,Z1877,Z3322,(R (R Z5504 u56 56) u120 120)⟩,⟨(R Z984 u87 87),(R u45 Z2330 45),Z3710,(R Z6727 u70 70)⟩,⟨Z1115,Z2652,(R (R Z4740 u76 76) u93 93),(R (R Z6973 u70 70) u94 94)⟩,⟨Z1432,Z3052,(R Z5050 u76 76),Z7465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z7496,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1467,Z3073,(R Z5055 u76 76)⟩,⟨⟨Z360,(R Z7784 u94 94),Z360,Z360⟩,Z1887,Z3353,(R (R (R Z5577 u56 56) u87 87) u120 120)⟩,⟨Z991,(R u45 (R u43 Z2394 43) 45),Z3719,(R Z6784 u94 94)⟩,⟨(R (R Z1142 u70 70) u94 94),Z2669,(R (R Z4773 u79 79) u93 93),(R (R (R Z6992 u70 70) u92 92) u94 94)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7577,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1591,Z3158,(R (R Z5232 u79 79) u87 87)⟩,⟨(R (R Z400 u70 70) u80 80),(R (R Z2046 u101 101) u111 111),Z3488,(R (R Z5703 u56 56) u120 120)⟩,⟨Z1008,(R u113 Z2509 113),Z3816,(R Z6848 u94 94)⟩,⟨Z1166,(R (R Z2757 u38 38) u56 56),(R (R Z4885 u56 56) u120 120),(R Z7012 u70 70)⟩⟩,⟨⟨⟨Z174,(R Z7604 u94 94),Z174,Z174⟩,(R u113 (R u65 Z1720 65) 113),(R (R Z3258 u111 111) u125 125),(R (R (R Z5308 u56 56) u79 79) u120 120)⟩,⟨(R u16 Z787 16),Z2176,Z3540,Z5786⟩,⟨Z1044,(R u49 Z2530 49),Z3878,(R (R Z6937 u70 70) u94 94)⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z2836 u87 87) u120 120),(R (R Z4934 u76 76) u79 79),(R Z7142 u94 94)⟩⟩,⟨⟨⟨Z300,(R (R Z7733 u92 92) u94 94),Z300,Z300⟩,Z1847,Z3291,(R (R Z5412 u56 56) u120 120)⟩,⟨(R u90 Z924 90),(R u43 Z2245 43),Z3613,(R (R Z5869 u56 56) u120 120)⟩,⟨Z1104,(R u113 Z2603 113),(R (R Z4498 u56 56) u120 120),(R Z6960 u70 70)⟩,⟨Z1403,(R u43 Z3009 43),(R (R Z5009 u76 76) u93 93),Z7433⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R Z7522 u92 92) u94 94),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,Z1523,Z3078,(R (R Z5197 u79 79) u93 93)⟩,⟨⟨Z365,(R Z7790 u94 94),Z365,Z365⟩,(R (R u102 (R (R Z1991 u70 70) u101 101) 102) u110 110),Z3372,(R (R (R Z5581 u56 56) u87 87) u120 120)⟩,⟨Z995,Z2456,Z3756,Z6807⟩,⟨(R (R Z1147 u70 70) u94 94),(R Z2676 u120 120),(R (R Z4795 u56 56) u120 120),(R (R Z6996 u70 70) u92 92)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7589 u92 92),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R Z1622 u79 79) u87 87) u93 93),Z3195,(R (R (R (R Z5264 u56 56) u79 79) u93 93) u120 120)⟩,⟨(R u43 Z522 43),Z2056,Z3496,(R (R (R Z5743 u56 56) u93 93) u120 120)⟩,⟨Z1019,(R u113 Z2513 113),Z3830,(R Z6854 u94 94)⟩,⟨Z1206,(R u102 Z2777 102),Z4895,(R Z7033 u70 70)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z7610,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1754 u38 38),(R (R Z3263 u111 111) u125 125),(R Z5328 u87 87)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u43 Z2211 43),Z3551,(R (R Z5811 u56 56) u120 120)⟩,⟨(R (R Z1090 u87 87) u93 93),(R u113 Z2551 113),Z3883,(R Z6945 u70 70)⟩,⟨(R u90 Z1284 90),(R u113 Z2921 113),(R (R (R Z4948 u56 56) u76 76) u120 120),Z7403⟩⟩,⟨⟨⟨Z320,(R (R Z7737 u92 92) u94 94),Z320,Z320⟩,Z1858,Z3297,Z5451⟩,⟨Z957,(R u107 Z2273 107),Z3635,(R Z6716 u70 70)⟩,⟨Z1108,(R u113 Z2616 113),(R (R Z4694 u56 56) u120 120),(R Z6964 u70 70)⟩,⟨(R Z1409 u92 92),(R u107 Z3033 107),(R (R (R Z5038 u56 56) u76 76) u120 120),(R Z7453 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z7534 u94 94),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1583,Z3099,(R Z5207 u79 79)⟩,⟨⟨Z369,Z7808,Z369,Z369⟩,Z1996,Z3380,(R Z5585 u87 87)⟩,⟨Z999,(R (R (R Z2484 u80 80) u110 110) u111 111),Z3763,Z6813⟩,⟨Z1154,Z2681,(R (R Z4815 u87 87) u93 93),(R (R Z7003 u70 70) u94 94)⟩⟩,⟨⟨⟨Z141,(R Z7593 u92 92),Z141,Z141⟩,(R u16 Z1644 16),(R (R (R Z3208 u94 94) u110 110) u125 125),(R (R (R Z5294 u56 56) u79 79) u120 120)⟩,⟨(R u16 Z582 16),Z2084,Z3503,(R (R (R Z5775 u56 56) u106 106) u120 120)⟩,⟨Z1027,(R u113 Z2517 113),Z3860,(R Z6888 u70 70)⟩,⟨(R Z1224 u56 56),(R Z2782 u120 120),(R (R Z4899 u56 56) u120 120),Z7082⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z7648 u92 92),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u107 Z1819 107),Z3268,(R Z5339 u87 87)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u107 Z2229 107),Z3582,(R (R (R Z5853 u56 56) u106 106) u120 120)⟩,⟨Z1096,(R u113 Z2555 113),(R (R Z4034 u56 56) u120 120),(R Z6951 u70 70)⟩,⟨(R u90 (R u74 Z1343 74) 90),Z2973,(R (R (R Z4962 u56 56) u76 76) u120 120),(R Z7414 u94 94)⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u87 87),(R Z7771 u94 94),(R (R Z349 u69 69) u87 87),(R (R Z349 u69 69) u87 87)⟩,Z1873,Z3306,(R (R (R Z5495 u56 56) u106 106) u120 120)⟩,⟨Z970,(R u45 Z2297 45),Z3684,(R (R Z6722 u70 70) u94 94)⟩,⟨Z1112,Z2648,(R (R Z4716 u56 56) u120 120),(R Z6968 u70 70)⟩,⟨Z1422,(R u107 Z3042 107),(R (R (R Z5047 u56 56) u76 76) u120 120),(R Z7457 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z7557,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1587,(R Z3104 u92 92),(R Z5219 u79 79)⟩,⟨Z385,Z2021,Z3462,(R (R Z5676 u56 56) u120 120)⟩,⟨Z1004,(R u49 Z2495 49),Z3799,(R (R Z6839 u92 92) u94 94)⟩,⟨Z1160,(R u113 Z2708 113),(R Z4854 u93 93),(R (R Z7008 u70 70) u94 94)⟩⟩,⟨⟨⟨Z164,(R Z7599 u94 94),Z164,Z164⟩,(R (R (R Z1674 u80 80) u92 92) u94 94),Z3237,(R (R (R Z5303 u56 56) u79 79) u120 120)⟩,⟨(R u16 Z783 16),Z2093,Z3521,Z5782⟩,⟨(R Z1037 u92 92),(R u49 Z2526 49),Z3868,(R Z6933 u70 70)⟩,⟨Z1241,(R Z2810 u56 56),Z4903,(R (R Z7128 u92 92) u94 94)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z7656 u94 94),(R Z270 u38 38),(R Z270 u38 38)⟩,Z1833,Z3276,(R Z5372 u93 93)⟩,⟨(R Z904 u26 26),(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3589,(R (R Z5865 u56 56) u120 120)⟩,⟨Z1100,(R u49 Z2576 49),(R (R (R Z4240 u56 56) u79 79) u120 120),(R Z6955 u70 70)⟩,⟨Z1362,(R u90 Z2985 90),(R (R Z4976 u76 76) u87 87),Z7419⟩⟩,⟨⟨⟨(R u16 Z355 16),(R Z7777 u94 94),(R u16 Z355 16),(R u16 Z355 16)⟩,Z1879,Z3328,(R (R Z5505 u56 56) u120 120)⟩,⟨(R Z985 u87 87),(R u45 Z2332 45),Z3713,(R Z6729 u70 70)⟩,⟨Z1122,(R Z2653 u56 56),(R (R (R Z4747 u56 56) u76 76) u120 120),(R Z6977 u70 70)⟩,⟨Z1433,Z3063,(R (R (R Z5051 u56 56) u76 76) u120 120),(R Z7491 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z7497,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1468,Z3074,(R Z5056 u76 76)⟩,⟨⟨(R u16 Z361 16),(R Z7786 u94 94),(R u16 Z361 16),(R u16 Z361 16)⟩,Z1888,Z3355,(R Z5578 u87 87)⟩,⟨Z992,(R u45 (R u43 Z2395 43) 45),Z3722,Z6793⟩,⟨(R Z1143 u94 94),Z2670,(R (R (R Z4780 u56 56) u79 79) u120 120),(R (R Z6993 u70 70) u92 92)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z7579 u94 94),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1592,Z3179,(R (R Z5247 u79 79) u93 93)⟩,⟨(R (R Z401 u70 70) u80 80),(R (R Z2048 u101 101) u111 111),Z3489,(R (R Z5704 u56 56) u120 120)⟩,⟨Z1009,(R u113 Z2510 113),Z3817,(R Z6850 u94 94)⟩,⟨Z1167,(R u102 Z2768 102),Z4886,(R Z7013 u70 70)⟩⟩,⟨⟨⟨Z186,Z7607,Z186,Z186⟩,Z1731,(R (R Z3260 u111 111) u125 125),(R (R (R Z5309 u56 56) u79 79) u120 120)⟩,⟨(R u16 Z794 16),(R Z2177 u10 10),Z3545,Z5787⟩,⟨Z1065,(R u49 Z2532 49),Z3880,(R Z6940 u70 70)⟩,⟨(R (R Z1252 u87 87) u120 120),(R (R Z2837 u87 87) u120 120),(R (R Z4935 u76 76) u79 79),(R Z7144 u94 94)⟩⟩,⟨⟨⟨Z308,(R (R Z7734 u92 92) u94 94),Z308,Z308⟩,Z1849,Z3293,(R (R Z5413 u56 56) u120 120)⟩,⟨(R u90 Z927 90),(R u43 Z2248 43),Z3620,(R (R Z5870 u56 56) u120 120)⟩,⟨Z1105,(R u113 Z2604 113),Z4570,(R (R Z6961 u70 70) u92 92)⟩,⟨Z1404,(R u43 Z3018 43),(R (R Z5011 u76 76) u93 93),(R Z7435 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7531 u94 94),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1528,Z3083,(R Z5203 u79 79)⟩,⟨⟨Z366,(R Z7793 u94 94),Z366,Z366⟩,(R (R u102 (R (R Z1993 u70 70) u101 101) 102) u110 110),Z3373,(R (R (R Z5582 u56 56) u87 87) u120 120)⟩,⟨Z996,Z2478,Z3758,(R Z6808 u92 92)⟩,⟨Z1149,(R Z2677 u120 120),Z4801,(R (R Z6997 u70 70) u92 92)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7590 u92 92),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R Z1624 u79 79) u87 87) u93 93),(R (R Z3205 u110 110) u125 125),(R (R Z5267 u79 79) u93 93)⟩,⟨(R u43 Z531 43),(R u102 Z2076 102),Z3498,(R Z5746 u93 93)⟩,⟨Z1021,(R u113 Z2514 113),Z3854,(R Z6855 u94 94)⟩,⟨Z1207,Z2778,Z4896,Z7069⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z7623,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R (R Z1781 u66 66) u106 106),Z3264,(R (R Z5329 u87 87) u93 93)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u43 Z2213 43),Z3553,(R (R Z5843 u56 56) u120 120)⟩,⟨(R (R Z1091 u69 69) u87 87),(R u113 Z2552 113),Z3884,(R Z6946 u70 70)⟩,⟨(R (R Z1306 u73 73) u93 93),(R (R Z2942 u105 105) u125 125),(R Z4950 u76 76),Z7411⟩⟩,⟨⟨⟨Z321,(R (R Z7738 u92 92) u94 94),Z321,Z321⟩,Z1862,Z3300,(R (R (R Z5460 u56 56) u93 93) u120 120)⟩,⟨Z958,(R u107 Z2274 107),Z3639,(R Z6717 u70 70)⟩,⟨Z1109,(R u113 Z2617 113),(R (R Z4696 u56 56) u120 120),(R Z6965 u70 70)⟩,⟨(R Z1410 u92 92),(R u107 Z3035 107),(R Z5039 u76 76),(R Z7454 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z7535 u94 94),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1584,(R Z3100 u92 92),(R Z5210 u79 79)⟩,⟨(R u16 Z370 16),Z2003,Z3382,(R Z5586 u87 87)⟩,⟨Z1001,(R (R (R Z2485 u80 80) u110 110) u111 111),Z3793,Z6814⟩,⟨Z1155,(R u49 Z2682 49),(R (R (R Z4822 u56 56) u87 87) u120 120),(R (R Z7004 u70 70) u94 94)⟩⟩,⟨⟨⟨Z158,(R Z7594 u92 92),Z158,Z158⟩,(R u16 Z1645 16),(R (R (R Z3209 u94 94) u110 110) u125 125),(R Z5295 u79 79)⟩,⟨(R Z589 u10 10),(R u102 Z2086 102),Z3505,(R (R Z5779 u56 56) u120 120)⟩,⟨Z1028,(R u113 Z2521 113),Z3861,(R (R Z6892 u70 70) u94 94)⟩,⟨(R Z1227 u56 56),Z2787,(R (R Z4900 u56 56) u120 120),(R Z7086 u94 94)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z7653 u94 94),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u107 Z1827 107),Z3270,Z5358⟩,⟨(R u113 (R u65 Z875 65) 113),(R u107 Z2230 107),Z3585,(R Z5856 u106 106)⟩,⟨Z1097,(R u113 Z2556 113),(R (R Z4036 u56 56) u120 120),(R Z6952 u70 70)⟩,⟨(R u90 (R u74 Z1353 74) 90),(R u90 Z2976 90),(R Z4963 u76 76),Z7415⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u79 79) u87 87),(R Z7772 u94 94),(R (R (R Z350 u69 69) u79 79) u87 87),(R (R (R Z350 u69 69) u79 79) u87 87)⟩,Z1875,Z3309,(R (R Z5499 u56 56) u120 120)⟩,⟨Z982,(R u45 Z2299 45),Z3707,(R Z6723 u70 70)⟩,⟨Z1113,(R Z2650 u56 56),(R (R Z4720 u56 56) u120 120),(R Z6970 u70 70)⟩,⟨Z1423,(R u107 Z3044 107),(R Z5048 u76 76),(R Z7458 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z7569 u94 94),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1588,(R u45 Z3108 45),(R (R Z5223 u79 79) u87 87)⟩,⟨Z386,Z2032,Z3463,(R (R (R Z5694 u56 56) u106 106) u120 120)⟩,⟨Z1005,(R u113 Z2506 113),Z3800,(R Z6840 u92 92)⟩,⟨Z1161,(R u113 Z2714 113),(R (R (R Z4855 u56 56) u93 93) u120 120),(R Z7009 u70 70)⟩⟩,⟨⟨⟨Z165,(R Z7600 u94 94),Z165,Z165⟩,(R (R (R Z1677 u80 80) u92 92) u94 94),Z3244,(R Z5304 u79 79)⟩,⟨(R u16 Z784 16),(R Z2100 u120 120),Z3524,(R (R Z5783 u56 56) u120 120)⟩,⟨(R Z1039 u92 92),(R u49 Z2527 49),Z3873,(R Z6934 u70 70)⟩,⟨Z1244,Z2827,(R (R Z4922 u76 76) u79 79),(R Z7138 u94 94)⟩⟩,⟨⟨⟨(R (R Z271 u14 14) u38 38),(R Z7657 u94 94),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,Z1837,Z3277,(R (R Z5378 u56 56) u120 120)⟩,⟨Z906,Z2242,Z3591,Z5866⟩,⟨Z1101,(R u49 Z2579 49),Z4294,(R Z6956 u70 70)⟩,⟨Z1365,(R u90 Z2987 90),(R (R (R Z4998 u56 56) u76 76) u120 120),Z7422⟩⟩,⟨⟨⟨Z356,(R Z7779 u94 94),Z356,Z356⟩,Z1880,Z3339,(R (R Z5521 u87 87) u93 93)⟩,⟨(R Z988 u87 87),(R u45 Z2335 45),Z3715,(R Z6739 u94 94)⟩,⟨Z1125,(R Z2654 u56 56),(R Z4748 u76 76),(R Z6978 u70 70)⟩,⟨(R Z1434 u26 26),Z3065,(R (R (R Z5052 u56 56) u76 76) u120 120),(R Z7492 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z7499,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1471,Z3075,(R (R Z5194 u79 79) u87 87)⟩,⟨⟨Z363,(R Z7788 u94 94),Z363,Z363⟩,Z1889,Z3357,(R Z5579 u87 87)⟩,⟨Z993,Z2435,Z3735,(R Z6797 u94 94)⟩,⟨(R (R Z1145 u70 70) u94 94),Z2674,(R Z4781 u79 79),(R (R Z6994 u70 70) u92 92)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7580,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1605,Z3181,(R (R (R Z5254 u56 56) u79 79) u120 120)⟩,⟨(R (R Z405 u70 70) u80 80),Z2049,Z3491,(R (R (R Z5721 u56 56) u93 93) u120 120)⟩,⟨Z1016,(R u113 Z2511 113),Z3818,(R Z6851 u94 94)⟩,⟨Z1172,Z2769,(R (R (R Z4890 u56 56) u106 106) u120 120),(R Z7014 u70 70)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z7608,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,Z1745,(R (R Z3261 u111 111) u125 125),(R Z5312 u79 79)⟩,⟨(R u16 Z795 16),(R Z2178 u10 10),Z3546,Z5788⟩,⟨Z1068,(R u113 Z2549 113),Z3881,(R Z6941 u70 70)⟩,⟨(R Z1253 u120 120),(R (R Z2838 u87 87) u120 120),(R (R Z4938 u76 76) u87 87),Z7398⟩⟩,⟨⟨⟨Z309,(R (R Z7735 u92 92) u94 94),Z309,Z309⟩,Z1853,Z3294,(R (R Z5414 u56 56) u120 120)⟩,⟨(R Z932 u66 66),(R u43 Z2251 43),Z3632,(R (R Z5871 u56 56) u120 120)⟩,⟨Z1106,(R u113 Z2605 113),(R (R Z4574 u56 56) u120 120),(R (R Z6962 u70 70) u94 94)⟩,⟨(R Z1407 u92 92),(R u107 Z3028 107),(R (R (R Z5017 u56 56) u76 76) u120 120),(R (R Z7444 u92 92) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7532 u94 94),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1542 u14 14) u26 26),Z3089,(R (R (R Z5204 u56 56) u79 79) u120 120)⟩,⟨⟨(R u16 Z367 16),(R Z7795 u94 94),(R u16 Z367 16),(R u16 Z367 16)⟩,(R (R u102 (R (R Z1994 u70 70) u101 101) 102) u110 110),Z3375,(R (R (R Z5583 u56 56) u87 87) u120 120)⟩,⟨Z997,(R (R Z2482 u110 110) u111 111),Z3759,(R Z6809 u94 94)⟩,⟨Z1151,(R Z2679 u120 120),(R (R Z4809 u56 56) u120 120),(R (R Z7001 u70 70) u94 94)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7591 u92 92),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1625,(R (R Z3206 u94 94) u125 125),(R (R (R Z5273 u56 56) u79 79) u120 120)⟩,⟨(R u107 Z558 107),(R u102 Z2077 102),Z3500,(R Z5752 u93 93)⟩,⟨Z1022,(R u113 Z2515 113),Z3858,Z6874⟩,⟨Z1209,(R u102 Z2779 102),Z4897,(R Z7073 u94 94)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z7629,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,(R u43 Z1789 43),Z3265,(R Z5335 u87 87)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u43 Z2225 43),Z3579,(R (R Z5847 u56 56) u120 120)⟩,⟨(R (R (R Z1094 u69 69) u87 87) u93 93),(R u113 Z2553 113),Z3885,(R (R Z6949 u70 70) u92 92)⟩,⟨(R u90 (R u74 Z1341 74) 90),Z2946,(R Z4954 u76 76),Z7412⟩⟩,⟨⟨⟨Z333,(R (R Z7740 u92 92) u94 94),Z333,Z333⟩,Z1866,Z3302,(R (R Z5469 u56 56) u120 120)⟩,⟨Z959,(R u107 Z2276 107),Z3641,(R Z6718 u70 70)⟩,⟨Z1110,Z2626,(R (R Z4712 u56 56) u120 120),(R Z6966 u70 70)⟩,⟨(R Z1411 u92 92),(R u107 Z3037 107),(R (R (R (R Z5043 u56 56) u76 76) u106 106) u120 120),(R Z7455 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z7536 u94 94),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1585,(R Z3101 u92 92),(R (R Z5211 u79 79) u93 93)⟩,⟨(R u16 Z371 16),Z2012,Z3432,(R (R (R Z5659 u56 56) u93 93) u120 120)⟩,⟨Z1002,(R u49 Z2490 49),Z3794,Z6816⟩,⟨Z1158,(R u49 Z2688 49),(R Z4823 u87 87),(R (R Z7005 u70 70) u94 94)⟩⟩,⟨⟨⟨Z159,(R Z7597 u94 94),Z159,Z159⟩,Z1660,Z3211,(R (R (R (R Z5299 u56 56) u79 79) u106 106) u120 120)⟩,⟨(R Z750 u13 13),(R u102 Z2088 102),Z3506,Z5780⟩,⟨Z1031,(R u49 Z2523 49),Z3864,(R Z6893 u70 70)⟩,⟨Z1238,Z2807,Z4901,(R Z7098 u94 94)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z7654 u94 94),(R Z268 u14 14),(R Z268 u14 14)⟩,(R u107 Z1828 107),Z3271,Z5362⟩,⟨(R u113 (R u65 Z876 65) 113),(R u107 Z2238 107),Z3586,(R (R Z5863 u56 56) u120 120)⟩,⟨Z1098,(R u113 Z2558 113),(R (R (R Z4106 u56 56) u76 76) u120 120),(R Z6953 u70 70)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R u90 Z2979 90),(R (R (R Z4968 u76 76) u87 87) u93 93),Z7417⟩⟩,⟨⟨⟨Z353,(R Z7773 u94 94),Z353,Z353⟩,Z1876,(R Z3311 u120 120),(R (R Z5503 u56 56) u120 120)⟩,⟨(R Z983 u87 87),(R u45 (R Z2312 u13 13) 45),Z3708,(R Z6726 u70 70)⟩,⟨Z1114,(R Z2651 u56 56),(R Z4736 u76 76),(R (R Z6972 u70 70) u92 92)⟩,⟨Z1430,(R u107 Z3045 107),(R Z5049 u76 76),(R Z7460 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z7573,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1589,(R u45 Z3115 45),(R (R (R Z5224 u79 79) u87 87) u93 93)⟩,⟨Z389,(R (R Z2043 u101 101) u111 111),Z3464,(R (R Z5698 u56 56) u120 120)⟩,⟨Z1006,(R u113 Z2507 113),Z3810,(R Z6843 u92 92)⟩,⟨Z1163,(R u113 Z2720 113),(R (R Z4864 u56 56) u120 120),(R Z7010 u70 70)⟩⟩,⟨⟨⟨Z166,(R Z7601 u94 94),Z166,Z166⟩,(R u49 (R u1 Z1688 1) 49),Z3246,(R Z5305 u79 79)⟩,⟨(R u16 Z785 16),(R u45 (R u43 Z2103 43) 45),Z3525,(R (R Z5784 u56 56) u120 120)⟩,⟨(R Z1040 u92 92),(R u49 Z2528 49),Z3875,(R Z6935 u70 70)⟩,⟨(R (R Z1249 u87 87) u120 120),Z2830,(R (R (R Z4926 u76 76) u79 79) u93 93),(R Z7139 u94 94)⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u38 38),(R Z7659 u94 94),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,Z1840,Z3280,(R (R Z5408 u56 56) u120 120)⟩,⟨(R Z908 u26 26),(R u43 Z2243 43),Z3595,Z5867⟩,⟨Z1102,(R u49 Z2588 49),(R (R (R Z4406 u56 56) u87 87) u120 120),(R Z6957 u70 70)⟩,⟨Z1385,(R Z2993 u106 106),(R (R Z5007 u76 76) u93 93),(R Z7425 u94 94)⟩⟩,⟨⟨⟨Z357,(R Z7781 u94 94),Z357,Z357⟩,Z1882,Z3351,(R (R (R Z5547 u56 56) u87 87) u120 120)⟩,⟨Z989,(R u45 (R u43 Z2383 43) 45),Z3716,Z6743⟩,⟨Z1128,Z2663,(R Z4749 u76 76),(R Z6981 u70 70)⟩,⟨(R Z1435 u26 26),Z3067,(R (R (R Z5053 u56 56) u76 76) u120 120),Z7494⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15079 ok15079)
