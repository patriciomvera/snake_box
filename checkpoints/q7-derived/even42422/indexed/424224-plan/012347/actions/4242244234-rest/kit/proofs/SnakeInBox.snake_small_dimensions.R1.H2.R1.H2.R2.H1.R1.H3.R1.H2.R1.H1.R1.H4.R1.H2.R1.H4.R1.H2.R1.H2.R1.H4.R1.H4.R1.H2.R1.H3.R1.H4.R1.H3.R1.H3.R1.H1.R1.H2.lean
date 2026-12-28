import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s33537 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 200975) (lf 17616915689520) (lf 3589)) (node (lf 6587436553) (lf 13219146793018) (lf 6587436553) (lf 6587436553)) (node (lf 25683648159) (lf 7190140077239326) (lf 25683648159) (lf 25683648159)) (node (lf 124645) (lf 16236078438408) (lf 124645) (lf 124645))) (node (node (lf 27017941637) (lf 210255) (lf 8319480261300286) (lf 27017941637)) (node (lf 14642600461) (lf 14176651090968) (lf 14642600461) (lf 14642600461)) (node (lf 10890807817) (lf 8738940997632040) (lf 10890807817) (lf 10890807817)) (node (lf 65393321) (lf 22027454476) (lf 65393321) (lf 65393321))) (node (node (lf 7400970914441363) (lf 221567) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8527424342803602) (lf 17068237844544) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 28105873039) (lf 8949360842271790) (lf 28105873039) (lf 28105873039)) (node (lf 34421723344) (lf 19074670606) (lf 34421723344) (lf 34421723344))) (node (node (lf 112788) (lf 12528863702046) (lf 112788) (lf 112788)) (node (lf 65368729) (lf 7471614250740760) (lf 65368729) (lf 65368729)) (node (lf 8670640303869078) (lf 14594331420736) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 66975475) (lf 17614499766310) (lf 66975475) (lf 66975475)))) (node (node (node (lf 99987) (lf 208165) (lf 16248963387440) (lf 99987)) (node (lf 24874667685) (lf 14182435036224) (lf 24874667685) (lf 24874667685)) (node (lf 17070649) (lf 13215378472990) (lf 17070649) (lf 17070649)) (node (lf 27576901) (lf 8174200038640648) (lf 27576901) (lf 27576901))) (node (node (lf 53288587) (lf 212315) (lf 53288587) (lf 53288587)) (node (lf 8468586023) (lf 21244213278) (lf 8468586023) (lf 8468586023)) (node (lf 29180138121) (lf 8737704583912492) (lf 29180138121) (lf 29180138121)) (node (lf 61707947) (lf 12667215434764) (lf 61707947) (lf 61707947))) (node (node (lf 76421) (lf 25002280506) (lf 76421) (lf 76421)) (node (lf 93751) (lf 28491970644) (lf 93751) (lf 93751)) (node (lf 28105874065) (lf 8739903875619886) (lf 28105874065) (lf 28105874065)) (node (lf 33484564181) (lf 19879976980) (lf 33484564181) (lf 33484564181))) (node (node (lf 18979) (lf 12529536101416) (lf 18979) (lf 18979)) (node (lf 25145726619) (lf 13214573166616) (lf 25145726619) (lf 25145726619)) (node (lf 56988313) (lf 8739907902151756) (lf 56988313) (lf 56988313)) (node (lf 13449243308649534) (lf 16789862905894) (lf 13449243308649534) (lf 13449243308649534)))) (node (node (node (lf 51718789) (lf 203057) (lf 17616915691576) (lf 51718789)) (node (lf 7931189803) (lf 14183643782220) (lf 7931189803) (lf 7931189803)) (node (lf 35395) (lf 14589768017950) (lf 35395) (lf 35395)) (node (lf 64342693) (lf 15961199501320) (lf 64342693) (lf 64342693))) (node (node (lf 21378702987) (lf 202089) (lf 21378702987) (lf 21378702987)) (node (lf 32123999911) (lf 13767018582060) (lf 32123999911) (lf 32123999911)) (node (lf 8247326714725514) (lf 12804940657708) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 17074789935) (lf 31703719948) (lf 17074789935) (lf 17074789935))) (node (node (lf 78361) (lf 51191932) (lf 78361) (lf 78361)) (node (lf 6697699689188502) (lf 6063277284020248) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 15725791765) (lf 8951423500331062) (lf 15725791765) (lf 15725791765)) (node (lf 66973415) (lf 12666410131492) (lf 66973415) (lf 66973415))) (node (node (lf 44386949) (lf 13770112929836) (lf 44386949) (lf 44386949)) (node (lf 8740695599) (lf 8740313239693336) (lf 8740695599) (lf 8740695599)) (node (lf 128735) (lf 58488844) (lf 128735) (lf 128735)) (node (lf 17347443321) (lf 22832767018) (lf 17347443321) (lf 17347443321)))) (node (node (node (lf 70153) (lf 211265) (lf 17618526308412) (lf 70153)) (node (lf 88621) (lf 17483244043348) (lf 88621) (lf 88621)) (node (lf 8036632260609156) (lf 6415535471877160) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 119401) (lf 16373517940744) (lf 119401) (lf 119401))) (node (node (lf 7259957204161670) (lf 214393) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 8737020457) (lf 14043238668342) (lf 8737020457) (lf 8737020457)) (node (lf 31867642573) (lf 14041891248172) (lf 31867642573) (lf 31867642573)) (node (lf 34288279215) (lf 34393323532) (lf 34288279215) (lf 34288279215))) (node (node (lf 79387) (lf 13770107686936) (lf 79387) (lf 79387)) (node (lf 10985779033828392) (lf 7470927055968280) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 60999) (lf 8953897938382906) (lf 60999) (lf 60999)) (node (lf 33484559065) (lf 8316590553594916) (lf 33484559065) (lf 33484559065))) (node (node (lf 31048683143) (lf 14594747181102) (lf 31048683143) (lf 31048683143)) (node (lf 25954186935) (lf 6767240414255134) (lf 25954186935) (lf 25954186935)) (node (lf 58043085) (lf 14318369022008) (lf 58043085) (lf 58043085)) (node (lf 199939) (lf 16790399776810) (lf 199939) (lf 199939))))) (node (node (node (node (lf 69253) (lf 205079) (lf 31165806640) (lf 69253)) (node (lf 14103629321) (lf 14182433463354) (lf 14103629321) (lf 14103629321)) (node (lf 6768549873409182) (lf 8949358694788126) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 124647) (lf 5851894024521736) (lf 124647) (lf 124647))) (node (node (lf 27022144137) (lf 221519) (lf 8601230923323460) (lf 27022144137)) (node (lf 14645746189) (lf 17475185998872) (lf 14645746189) (lf 14645746189)) (node (lf 5911824443228325896) (lf 8739765631359016) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 120427) (lf 15964957591564) (lf 120427) (lf 120427))) (node (node (lf 18977855382532) (lf 26212376600) (lf 18977855382532) (lf 18977855382532)) (node (lf 47008405) (lf 14183093541960) (lf 47008405) (lf 47008405)) (node (lf 7825252091006094) (lf 8949635720180782) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 64875251) (lf 14312731080718) (lf 64875251) (lf 64875251))) (node (node (lf 16530959) (lf 13426109218846) (lf 16530959) (lf 16530959)) (node (lf 33468797593) (lf 6768201681630232) (lf 33468797593) (lf 33468797593)) (node (lf 31765077) (lf 17480549988416) (lf 31765077) (lf 31765077)) (node (lf 65918651) (lf 6697697377021990) (lf 65918651) (lf 65918651)))) (node (node (node (lf 5509637) (lf 204071) (lf 17623895038000) (lf 5509637)) (node (lf 31321313959) (lf 17068653080640) (lf 31321313959) (lf 31321313959)) (node (lf 17068593) (lf 8739489411272734) (lf 17068593) (lf 17068593)) (node (lf 28625445) (lf 11700577260552) (lf 28625445) (lf 28625445))) (node (node (lf 18422728758276) (lf 211297) (lf 18422728758276) (lf 18422728758276)) (node (lf 14914708015) (lf 13216725893160) (lf 14914708015) (lf 14914708015)) (node (lf 7614145052117128) (lf 6767929488075820) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 16805829165) (lf 14316489167884) (lf 16805829165) (lf 16805829165))) (node (node (lf 14430743) (lf 26222862400) (lf 14430743) (lf 14430743)) (node (lf 5588619561984091174) (lf 34129116284) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 54893257) (lf 17065816682542) (lf 54893257) (lf 54893257)) (node (lf 17075377129684) (lf 17612083853332) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 84643) (lf 13426111840296) (lf 84643) (lf 84643)) (node (lf 17205419660442) (lf 7472851201331224) (lf 17205419660442) (lf 17205419660442)) (node (lf 63069) (lf 17069843214412) (lf 63069) (lf 63069)) (node (lf 34560931575) (lf 8386959566732326) (lf 34560931575) (lf 34560931575)))) (node (node (node (lf 10228231) (lf 202035) (lf 9020693001832504) (lf 10228231)) (node (lf 25144679083) (lf 17069861826636) (lf 25144679083) (lf 25144679083)) (node (lf 102083) (lf 17475986585630) (lf 102083) (lf 102083)) (node (lf 27577895) (lf 12250336224264) (lf 27577895) (lf 27577895))) (node (node (lf 23526186631) (lf 200045) (lf 23526186631) (lf 23526186631)) (node (lf 25681546895) (lf 17065553489964) (lf 25681546895) (lf 25681546895)) (node (lf 14649955909) (lf 7261197895761964) (lf 14649955909) (lf 14649955909)) (node (lf 12886153763527726) (lf 23906509836) (lf 12886153763527726) (lf 12886153763527726))) (node (node (lf 14955029) (lf 13421544225816) (lf 14955029) (lf 14955029)) (node (lf 8668436978551958) (lf 7189177199251480) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 29719112341) (lf 8738943413551162) (lf 29719112341) (lf 29719112341)) (node (lf 127609) (lf 14315683864612) (lf 127609) (lf 127609))) (node (node (lf 60115589) (lf 17065558470700) (lf 60115589) (lf 60115589)) (node (lf 17062723119) (lf 8953893374980120) (lf 17062723119) (lf 17062723119)) (node (lf 108187) (lf 16385203297294) (lf 108187) (lf 108187)) (node (lf 17347441217) (lf 15965762904106) (lf 17347441217) (lf 17347441217)))) (node (node (node (lf 9293627408781830) (lf 222127) (lf 16248963387452) (lf 9293627408781830)) (node (lf 14642600491) (lf 17488084270200) (lf 14642600491) (lf 14642600491)) (node (lf 5876288089845695494) (lf 11979770059816) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 12673603213496360) (lf 11426502024204) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 28089589385) (lf 201607) (lf 28089589385) (lf 28089589385)) (node (lf 20899323730984) (lf 17479212530742) (lf 20899323730984) (lf 20899323730984)) (node (lf 16247379040970) (lf 14179330202668) (lf 16247379040970) (lf 16247379040970)) (node (lf 62773969) (lf 16245742149644) (lf 62773969) (lf 62773969))) (node (node (lf 79499) (lf 14182424550424) (lf 79499) (lf 79499)) (node (lf 65368759) (lf 6415533324393496) (lf 65368759) (lf 65368759)) (node (lf 111315) (lf 7472856570040384) (lf 111315) (lf 111315)) (node (lf 9024343486091480) (lf 11704606938150) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 31052353159) (lf 26218133550) (lf 31052353159) (lf 31052353159)) (node (lf 25954184879) (lf 7470927861274654) (lf 25954184879) (lf 25954184879)) (node (lf 130783) (lf 29985120316) (lf 130783) (lf 130783)) (node (lf 209815) (lf 8176266186360874) (lf 209815) (lf 209815))))) (node (node (node (node (lf 99973) (lf 218393) (lf 34393323568) (lf 99973)) (node (lf 7661177353) (lf 26221279290) (lf 7661177353) (lf 7661177353)) (node (lf 8950050333482142) (lf 8738527338591262) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 120483) (lf 8174062599686152) (lf 120483) (lf 120483))) (node (node (lf 7048439726935172) (lf 214357) (lf 9023998784497774) (lf 7048439726935172)) (node (lf 61954730) (lf 12528188943390) (lf 61954730) (lf 61954730)) (node (lf 27030030985) (lf 8953895522463784) (lf 27030030985) (lf 27030030985)) (node (lf 29152811) (lf 22292745228) (lf 29152811) (lf 29152811))) (node (node (lf 76435) (lf 22591381544) (lf 76435) (lf 76435)) (node (lf 64320165) (lf 14595947276364) (lf 64320165) (lf 64320165)) (node (lf 107089) (lf 8738941802938414) (lf 107089) (lf 107089)) (node (lf 125557) (lf 17611278546958) (lf 125557) (lf 125557))) (node (node (lf 15277104901262) (lf 14594742986782) (lf 15277104901262) (lf 15277104901262)) (node (lf 8202774059) (lf 8738526533284888) (lf 8202774059) (lf 8202774059)) (node (lf 45593) (lf 14045649344584) (lf 45593) (lf 45593)) (node (lf 16807942717) (lf 8316178505166886) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 9705989) (lf 197931) (lf 16241715607602) (lf 9705989)) (node (lf 31317117577) (lf 17480969944128) (lf 31317117577) (lf 31317117577)) (node (lf 5769115597764849712) (lf 8739764289181726) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 62247653) (lf 7330049980126216) (lf 62247653) (lf 62247653))) (node (node (lf 9434640309031940) (lf 218465) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 14910510631) (lf 14591115438120) (lf 14910510631) (lf 14910510631)) (node (lf 8177645701662856) (lf 7471616935095340) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62248653) (lf 16790399767564) (lf 62248653) (lf 62248653))) (node (node (lf 41759383) (lf 27431608396) (lf 41759383) (lf 41759383)) (node (lf 25684176563) (lf 6555171302161432) (lf 25684176563) (lf 25684176563)) (node (lf 14390073069712) (lf 8949636793922614) (lf 14390073069712) (lf 14390073069712)) (node (lf 33353331) (lf 8174203796737060) (lf 33353331) (lf 33353331))) (node (node (lf 84517) (lf 11980317154348) (lf 84517) (lf 84517)) (node (lf 16793237037) (lf 7473126079240216) (lf 16793237037) (lf 16793237037)) (node (lf 63003) (lf 17483234342996) (lf 63003) (lf 63003)) (node (lf 34291441343) (lf 8317003138893862) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 43848327) (lf 214327) (lf 14319173532732) (lf 43848327)) (node (lf 31590275755) (lf 17482178690124) (lf 31590275755) (lf 31590275755)) (node (lf 5840188786643076100) (lf 6767241756432424) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64869095) (lf 7331012052807688) (lf 64869095) (lf 64869095))) (node (node (lf 27829019279) (lf 197999) (lf 27829019279) (lf 27829019279)) (node (lf 13080233331854) (lf 13217531199534) (lf 13080233331854) (lf 13080233331854)) (node (lf 14649952781) (lf 8950047768608812) (lf 14649952781) (lf 14649952781)) (node (lf 66969319) (lf 16242520911884) (lf 66969319) (lf 66969319))) (node (node (lf 20574972553) (lf 13423691717656) (lf 20574972553) (lf 20574972553)) (node (lf 16257413687) (lf 8948395816800280) (lf 16257413687) (lf 16257413687)) (node (lf 32939281045) (lf 8739493169369146) (lf 32939281045) (lf 32939281045)) (node (lf 16271069753) (lf 17614231330852) (lf 16271069753) (lf 16271069753))) (node (node (lf 5299825684777029154) (lf 17477875334188) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 17062196791) (lf 6766965536346142) (lf 17062196791) (lf 17062196791)) (node (lf 8811378329097370) (lf 29973575716) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 33880641) (lf 17615036637226) (lf 33880641) (lf 33880641)))) (node (node (node (lf 27015844487) (lf 206151) (lf 16799258171452) (lf 27015844487)) (node (lf 8199099917) (lf 11565310955544) (lf 8199099917) (lf 8199099917)) (node (lf 60661447) (lf 7471616398224424) (lf 60661447) (lf 60661447)) (node (lf 61198025) (lf 16374323223564) (lf 61198025) (lf 61198025))) (node (node (lf 54600334) (lf 215421) (lf 54600334) (lf 54600334)) (node (lf 10774259678340642) (lf 14593531357242) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 14919441991) (lf 17065548247084) (lf 14919441991) (lf 14919441991)) (node (lf 67492585) (lf 17624968783884) (lf 67492585) (lf 67492585))) (node (node (lf 49102491) (lf 20433618456) (lf 49102491) (lf 49102491)) (node (lf 24878338713) (lf 7471064494922776) (lf 24878338713) (lf 24878338713)) (node (lf 111255) (lf 7473131447949376) (lf 111255) (lf 111255)) (node (lf 9024343482937528) (lf 22295896102) (lf 9024343482937528) (lf 9024343482937528))) (node (node (lf 8104935117636742) (lf 13426115510326) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 34276212399) (lf 6415534129699870) (lf 34276212399) (lf 34276212399)) (node (lf 52837) (lf 31733897276) (lf 52837) (lf 52837)) (node (lf 206089) (lf 23906509872) (lf 206089) (lf 206089))))) (node (node (node (node (lf 99975) (lf 198949) (lf 15969252575280) (lf 99975)) (node (lf 14107828777) (lf 14044563013667) (lf 14107828777) (lf 14107828777)) (node (lf 8740696625) (lf 7190827272011806) (lf 8740696625) (lf 8740696625)) (node (lf 8530729332999330) (lf 6274243931687944) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 3938827) (lf 214359) (lf 3938827) (lf 3938827)) (node (lf 6589011495) (lf 14040017442846) (lf 6589011495) (lf 6589011495)) (node (lf 28104297097) (lf 6767379732257836) (lf 28104297097) (lf 28104297097)) (node (lf 65920747) (lf 16377544461324) (lf 65920747) (lf 65920747))) (node (node (lf 78485) (lf 23391667758) (lf 78485) (lf 78485)) (node (lf 32797451428) (lf 14596215711822) (lf 32797451428) (lf 32797451428)) (node (lf 21273161) (lf 7473129032030254) (lf 21273161) (lf 21273161)) (node (lf 16808995413) (lf 11289874155540) (lf 16808995413) (lf 16808995413))) (node (node (lf 7824008685366414) (lf 17480961031198) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 5660817894048289818) (lf 7190826466705432) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 56994505) (lf 8951013599386696) (lf 56994505) (lf 56994505)) (node (lf 6849983639568037948) (lf 14315952306214) (lf 6849983639568037948) (lf 6849983639568037948)))) (node (node (node (lf 39129733) (lf 208171) (lf 14318368225336) (lf 39129733)) (node (lf 15965644998792) (lf 14595423774792) (lf 15965644998792) (lf 15965644998792)) (node (lf 34410429624) (lf 8739901728136222) (lf 34410429624) (lf 34410429624)) (node (lf 64346853) (lf 18269364232) (lf 64346853) (lf 64346853))) (node (node (lf 10615537167) (lf 202083) (lf 10615537167) (lf 10615537167)) (node (lf 14914706959) (lf 11980312173612) (lf 14914706959) (lf 14914706959)) (node (lf 61709003) (lf 6768204365984812) (lf 61709003) (lf 61709003)) (node (lf 62233261) (lf 15753228) (lf 62233261) (lf 62233261))) (node (node (lf 48049811) (lf 28505350228) (lf 48049811) (lf 48049811)) (node (lf 24878337687) (lf 7469964983286808) (lf 24878337687) (lf 24878337687)) (node (lf 108227) (lf 7261748993757238) (lf 108227) (lf 108227)) (node (lf 65400551) (lf 6696735035905060) (lf 65400551) (lf 65400551))) (node (node (lf 10280714512909316) (lf 13425307579436) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 8740697655) (lf 7473263518194712) (lf 8740697655) (lf 8740697655)) (node (lf 113355) (lf 29973563404) (lf 113355) (lf 113355)) (node (lf 9024756338244798) (lf 9021515219640358) (lf 9024756338244798) (lf 9024756338244798)))) (node (node (node (lf 52240007) (lf 212283) (lf 15969252575292) (lf 52240007)) (node (lf 8245948290520738) (lf 27700033614) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 28642216581) (lf 7470929203451944) (lf 28642216581) (lf 28642216581)) (node (lf 62770855) (lf 13487288907784) (lf 62770855) (lf 62770855))) (node (node (lf 27824823943) (lf 207221) (lf 27824823943) (lf 27824823943)) (node (lf 16380782791822) (lf 23391696942) (lf 16380782791822) (lf 16380782791822)) (node (lf 31864494795) (lf 8739491290320940) (lf 31864494795) (lf 31864494795)) (node (lf 66969263) (lf 31165806604) (lf 66969263) (lf 66969263))) (node (node (lf 14868143221908) (lf 13425302336536) (lf 14868143221908) (lf 14868143221908)) (node (lf 8739115545) (lf 6767239608948760) (lf 8739115545) (lf 8739115545)) (node (lf 8599858840176788) (lf 8950874281383994) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 6777925770117427256) (lf 15964957603876) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 23532490375) (lf 13426113413166) (lf 23532490375) (lf 23532490375)) (node (lf 8470158879) (lf 8948396622106654) (lf 8470158879) (lf 8470158879)) (node (lf 64093) (lf 55343152) (lf 64093) (lf 64093)) (node (lf 67501761) (lf 14316489177130) (lf 67501761) (lf 67501761)))) (node (node (node (lf 20573393541) (lf 216393) (lf 17624968783932) (lf 20573393541)) (node (lf 6588484109) (lf 12802261546008) (lf 6588484109) (lf 6588484109)) (node (lf 102985) (lf 7050091124785192) (lf 102985) (lf 102985)) (node (lf 61197001) (lf 19879962636) (lf 61197001) (lf 61197001))) (node (node (lf 13380115) (lf 213375) (lf 13380115) (lf 13380115)) (node (lf 63794867) (lf 13769702936640) (lf 63794867) (lf 63794867)) (node (lf 11757088458443790) (lf 6767929756511278) (lf 11757088458443790) (lf 11757088458443790)) (node (lf 34422249704) (lf 6696457205206030) (lf 34422249704) (lf 34422249704))) (node (node (lf 57750676) (lf 17480959458328) (lf 57750676) (lf 57750676)) (node (lf 50688665) (lf 6556820569615384) (lf 50688665) (lf 50688665)) (node (lf 114327) (lf 8739906291539008) (lf 114327) (lf 114327)) (node (lf 32831035) (lf 15965226033190) (lf 32831035) (lf 32831035))) (node (node (lf 7661178405) (lf 14594749278262) (lf 7661178405) (lf 7661178405)) (node (lf 34275686071) (lf 8737702704864286) (lf 34275686071) (lf 34275686071)) (node (lf 58987) (lf 16385215880254) (lf 58987) (lf 58987)) (node (lf 203021) (lf 14318368223280) (lf 203021) (lf 203021)))))) (node (node (node (node (node (lf 5637) (lf 206095) (lf 25517652016) (lf 5637)) (node (lf 14105727527) (lf 13426116558906) (lf 14105727527) (lf 14105727527)) (node (lf 34275684015) (lf 7471615056047134) (lf 34275684015) (lf 34275684015)) (node (lf 117443) (lf 9776435043336) (lf 117443) (lf 117443))) (node (node (lf 22722978441) (lf 213327) (lf 9023442586228798) (lf 22722978441)) (node (lf 8199096845) (lf 14588967954456) (lf 8199096845) (lf 8199096845)) (node (lf 14112033289) (lf 13216720650280) (lf 14112033289) (lf 14112033289)) (node (lf 61182633) (lf 13078728558604) (lf 61182633) (lf 61182633))) (node (node (lf 76309) (lf 42803267) (lf 76309) (lf 76309)) (node (lf 48588453) (lf 25807616064) (lf 48588453) (lf 48588453)) (node (lf 32132931215) (lf 6768204634420270) (lf 32132931215) (lf 32132931215)) (node (lf 124531) (lf 16236883763214) (lf 124531) (lf 124531))) (node (node (lf 81439) (lf 13424767036446) (lf 81439) (lf 81439)) (node (lf 25952604825) (lf 8738251655375896) (lf 25952604825) (lf 25952604825)) (node (lf 111193) (lf 8951424842508352) (lf 111193) (lf 111193)) (node (lf 66975467) (lf 12254362756134) (lf 66975467) (lf 66975467)))) (node (node (node (lf 6836920372497540) (lf 197927) (lf 16798721298480) (lf 6836920372497540)) (node (lf 22726658697) (lf 14594341644352) (lf 22726658697) (lf 22726658697)) (node (lf 17070641) (lf 8950045889560606) (lf 17070641) (lf 17070641)) (node (lf 27576869) (lf 8314937528044552) (lf 27576869) (lf 27576869))) (node (node (lf 44906123) (lf 215387) (lf 44906123) (lf 44906123)) (node (lf 6589009423) (lf 17475991305246) (lf 6589009423) (lf 6589009423)) (node (lf 31327621769) (lf 11980306930732) (lf 31327621769) (lf 31327621769)) (node (lf 8812479994762410) (lf 22832763916) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 55913093) (lf 26221289530) (lf 55913093) (lf 55913093)) (node (lf 7664854567) (lf 17483239062612) (lf 7664854567) (lf 7664854567)) (node (lf 54894281) (lf 14179598638126) (lf 54894281) (lf 54894281)) (node (lf 65399539) (lf 16237689069588) (lf 65399539) (lf 65399539))) (node (node (lf 20003) (lf 13424769657896) (lf 20003) (lf 20003)) (node (lf 13081846043802) (lf 8950045084254232) (lf 13081846043802) (lf 13081846043802)) (node (lf 65385113) (lf 8740320219015244) (lf 65385113) (lf 65385113)) (node (lf 13449243308645438) (lf 17614499772454) (lf 13449243308645438) (lf 13449243308645438)))) (node (node (node (lf 51726981) (lf 207153) (lf 8316593237949496) (lf 51726981)) (node (lf 5370334616419582986) (lf 14595952257100) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 36419) (lf 8951420279105566) (lf 36419) (lf 36419)) (node (lf 60132005) (lf 16236078456840) (lf 60132005) (lf 60132005))) (node (node (lf 23526186635) (lf 207209) (lf 23526186635) (lf 23526186635)) (node (lf 25681548943) (lf 14041896491052) (lf 25681548943) (lf 25681548943)) (node (lf 105037) (lf 8949635451745324) (lf 105037) (lf 105037)) (node (lf 12886153764588590) (lf 31972679692) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 6565397) (lf 34134106238) (lf 6565397) (lf 6565397)) (node (lf 8668436978558118) (lf 6133646028722200) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 6128983214411523140) (lf 17066890424374) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66973367) (lf 22027460644) (lf 66973367) (lf 66973367))) (node (node (lf 60117669) (lf 14044990838828) (lf 60117669) (lf 60117669)) (node (lf 8740695583) (lf 14588962711576) (lf 8740695583) (lf 8740695583)) (node (lf 114331) (lf 29967802382) (lf 114331) (lf 114331)) (node (lf 33881725) (lf 13079533871146) (lf 33881725) (lf 33881725)))) (node (node (node (lf 9808654857) (lf 215361) (lf 15970863194172) (lf 9808654857)) (node (lf 6588487205) (lf 17483252431956) (lf 6588487205) (lf 6588487205)) (node (lf 8036632797480068) (lf 6556272961281064) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 16267907625) (lf 16785836374024) (lf 16267907625) (lf 16267907625))) (node (node (lf 7259959083474570) (lf 215971) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 10700453750265896) (lf 14592994486326) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 31867640517) (lf 8950872402335788) (lf 31867640517) (lf 31867640517)) (node (lf 8953285932850350) (lf 16243326221324) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 15482395) (lf 14039194289688) (lf 15482395) (lf 15482395)) (node (lf 50688695) (lf 8737564460603416) (lf 50688695) (lf 50688695)) (node (lf 36375) (lf 17479744682042) (lf 36375) (lf 36375)) (node (lf 33484559033) (lf 9020278000614436) (lf 33484559033) (lf 33484559033))) (node (node (lf 24607805063) (lf 17065815606830) (lf 24607805063) (lf 24607805063)) (node (lf 25954186927) (lf 7048715393062942) (lf 25954186927) (lf 25954186927)) (node (lf 113365) (lf 17616915703352) (lf 113365) (lf 113365)) (node (lf 201987) (lf 17615036643370) (lf 201987) (lf 201987))))) (node (node (node (node (lf 71301) (lf 211225) (lf 31703726128) (lf 71301)) (node (lf 7663276581) (lf 14594750326842) (lf 7663276581) (lf 7663276581)) (node (lf 8950050334534830) (lf 6768202486936606) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 118467) (lf 11288260397064) (lf 118467) (lf 118467))) (node (node (lf 5921439234722948) (lf 201041) (lf 9023993147353156) (lf 5921439234722948)) (node (lf 31855040165) (lf 11566116261918) (lf 31855040165) (lf 31855040165)) (node (lf 5912387943877872648) (lf 14041354377256) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 29153899) (lf 16239836547084) (lf 29153899) (lf 29153899))) (node (node (lf 18977856170500) (lf 21918982174) (lf 18977856170500) (lf 18977856170500)) (node (lf 64317093) (lf 14595410405448) (lf 64317093) (lf 64317093)) (node (lf 8389164252632206) (lf 7050091930091566) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 65923827) (lf 15962004813838) (lf 65923827) (lf 65923827))) (node (node (lf 10066995192540174) (lf 13770109259806) (lf 10066995192540174) (lf 10066995192540174)) (node (lf 8738943295639704) (lf 7049676660438040) (lf 8738943295639704) (lf 8738943295639704)) (node (lf 23374361) (lf 7262026287585352) (lf 23374361) (lf 23374361)) (node (lf 17488499299514) (lf 6908803611127846) (lf 17488499299514) (lf 17488499299514)))) (node (node (node (lf 9703941) (lf 207143) (lf 17624968783920) (lf 9703941)) (node (lf 31317118601) (lf 25812596800) (lf 31317118601) (lf 31317118601)) (node (lf 17331155505) (lf 13765134290974) (lf 17331155505) (lf 17331155505)) (node (lf 30722629) (lf 11700580406280) (lf 30722629) (lf 30722629))) (node (node (lf 18427023725572) (lf 213345) (lf 18427023725572) (lf 18427023725572)) (node (lf 14911036943) (lf 13766481711144) (lf 14911036943) (lf 14911036943)) (node (lf 8177095005538440) (lf 7049404466883628) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 12815647313021004) (lf 15965762901004) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 14433815) (lf 26881331267) (lf 14433815) (lf 14433815)) (node (lf 5588619561984091158) (lf 5921852599843864) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 28105347729) (lf 8953896327770158) (lf 28105347729) (lf 28105347729)) (node (lf 126583) (lf 11429457447972) (lf 126583) (lf 126583))) (node (node (lf 85667) (lf 17065021599784) (lf 85667) (lf 85667)) (node (lf 17205014647962) (lf 8739488605966360) (lf 17205014647962) (lf 17205014647962)) (node (lf 63059) (lf 17482160601164) (lf 63059) (lf 63059)) (node (lf 34560929471) (lf 8598065800838182) (lf 34560929471) (lf 34560929471)))) (node (node (node (lf 10231303) (lf 207155) (lf 8317830188539960) (lf 10231303)) (node (lf 23533541003) (lf 27423209548) (lf 23533541003) (lf 23533541003)) (node (lf 104131) (lf 6133923054114856) (lf 104131) (lf 104131)) (node (lf 29150791) (lf 12662653087752) (lf 29150791) (lf 29150791))) (node (node (lf 27821153927) (lf 203117) (lf 27821153927) (lf 27821153927)) (node (lf 32128196263) (lf 23123261484) (lf 32128196263) (lf 32128196263)) (node (lf 14651005509) (lf 7472304129867820) (lf 14651005509) (lf 14651005509)) (node (lf 66969323) (lf 24711819276) (lf 66969323) (lf 66969323))) (node (node (lf 7656974857) (lf 13422886408216) (lf 7656974857) (lf 7656974857)) (node (lf 94777) (lf 7470652178059288) (lf 94777) (lf 94777)) (node (lf 29181184661) (lf 13219136569402) (lf 29181184661) (lf 29181184661)) (node (lf 16271594041) (lf 15964957597732) (lf 16271594041) (lf 16271594041))) (node (node (lf 8033879178167428) (lf 17068647837740) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 17062723103) (lf 17475181279256) (lf 17062723103) (lf 17062723103)) (node (lf 128715) (lf 28362956836) (lf 128715) (lf 128715)) (node (lf 33881665) (lf 16240641859626) (lf 33881665) (lf 33881665)))) (node (node (node (lf 9293627408781828) (lf 200005) (lf 16386402865212) (lf 9293627408781828)) (node (lf 8199099941) (lf 34134097020) (lf 8199099941) (lf 8199099941)) (node (lf 54366919) (lf 8948810281147432) (lf 54366919) (lf 54366919)) (node (lf 12674634408824872) (lf 19071507468) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 38083720) (lf 211325) (lf 38083720) (lf 38083720)) (node (lf 20899323729960) (lf 13219141812282) (lf 20899323729960) (lf 20899323729960)) (node (lf 16247378252996) (lf 8740315924047916) (lf 16247378252996) (lf 16247378252996)) (node (lf 67493609) (lf 16248963387404) (lf 67493609) (lf 67493609))) (node (node (lf 95899) (lf 14590446446616) (lf 95899) (lf 95899)) (node (lf 25952612009) (lf 6556270813797400) (lf 25952612009) (lf 25952612009)) (node (lf 114393) (lf 8739493974675520) (lf 114393) (lf 114393)) (node (lf 9024343486091448) (lf 6696735304340518) (lf 9024343486091448) (lf 9024343486091448))) (node (node (lf 6415535501558918) (lf 17480965225518) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 25954184863) (lf 8737565265909790) (lf 25954184863) (lf 25954184863)) (node (lf 114335) (lf 31193878588) (lf 114335) (lf 114335)) (node (lf 198921) (lf 9020691122784298) (lf 198921) (lf 198921))))) (node (node (node (node (lf 71303) (lf 210207) (lf 13494536666160) (lf 71303)) (node (lf 14107824677) (lf 17480968371258) (lf 14107824677) (lf 14107824677)) (node (lf 8949980942916766) (lf 12803061609502) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 124611) (lf 9018487536109576) (lf 124611) (lf 124611))) (node (node (lf 7048439728771718) (lf 217429) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 31720821924) (lf 12803066852382) (lf 31720821924) (lf 31720821924)) (node (lf 28104298121) (lf 17477328762920) (lf 28104298121) (lf 28104298121)) (node (lf 62773995) (lf 12666678561804) (lf 62773995) (lf 62773995))) (node (node (lf 55913107) (lf 26216570920) (lf 55913107) (lf 55913107)) (node (lf 64320149) (lf 17069848457292) (lf 64320149) (lf 64320149)) (node (lf 10892384841) (lf 13217525956654) (lf 10892384841) (lf 10892384841)) (node (lf 16271074901) (lf 9020275047824398) (lf 16271074901) (lf 16271074901))) (node (node (lf 15281266963606) (lf 17068644167710) (lf 15281266963606) (lf 15281266963606)) (node (lf 8202774043) (lf 12802256303128) (lf 8202774043) (lf 8202774043)) (node (lf 31765065) (lf 7473269960645704) (lf 31765065) (lf 31765065)) (node (lf 6849983639570143324) (lf 9019865952186406) (lf 6849983639570143324) (lf 6849983639570143324)))) (node (node (node (lf 18094597) (lf 199979) (lf 17616110385202) (lf 18094597)) (node (lf 31321313929) (lf 14045667956808) (lf 31321313929) (lf 31321313929)) (node (lf 34544647865) (lf 14040012199966) (lf 34544647865) (lf 34544647865)) (node (lf 64344805) (lf 8174474916549640) (lf 64344805) (lf 64344805))) (node (node (lf 18427031853572) (lf 220075) (lf 18427031853572) (lf 18427031853572)) (node (lf 14910510607) (lf 17065016619048) (lf 14910510607) (lf 14910510607)) (node (lf 104011) (lf 8738254339730476) (lf 104011) (lf 104011)) (node (lf 62248621) (lf 17615036634124) (lf 62248621) (lf 62248621))) (node (node (lf 40185479) (lf 27686640707) (lf 40185479) (lf 40185479)) (node (lf 24878343847) (lf 6766277536267288) (lf 24878343847) (lf 24878343847)) (node (lf 43603) (lf 7050093003833398) (lf 43603) (lf 43603)) (node (lf 33353271) (lf 9018628733160484) (lf 33353271) (lf 33353271))) (node (node (lf 10276865685341188) (lf 13423696960556) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 16794286637) (lf 8739763483875352) (lf 16794286637) (lf 16794286637)) (node (lf 12182188888462362) (lf 17488066181240) (lf 12182188888462362) (lf 12182188888462362)) (node (lf 34290392767) (lf 8317827772620838) (lf 34290392767) (lf 34290392767)))) (node (node (node (lf 52236935) (lf 219447) (lf 16243326221372) (lf 52236935)) (node (lf 25144678027) (lf 14596229081166) (lf 25144678027) (lf 25144678027)) (node (lf 5840189336398889988) (lf 7048716735240232) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 61198023) (lf 8175436989231112) (lf 61198023) (lf 61198023))) (node (node (lf 23529856651) (lf 205711) (lf 23529856651) (lf 23529856651)) (node (lf 16380782793894) (lf 14042164926510) (lf 16380782793894) (lf 16380782793894)) (node (lf 5984586550283113540) (lf 7191378906877996) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62770895) (lf 25517651980) (lf 62770895) (lf 62770895))) (node (node (lf 24870464137) (lf 12528862129176) (lf 24870464137) (lf 24870464137)) (node (lf 7664849433) (lf 6133920906631192) (lf 7664849433) (lf 7664849433)) (node (lf 8600134121530564) (lf 7473130642643002) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 17345860153) (lf 8175440747327524) (lf 17345860153) (lf 17345860153))) (node (node (lf 5299825134215644166) (lf 17480964701228) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8471207455) (lf 7470652983365662) (lf 8471207455) (lf 8471207455)) (node (lf 113245) (lf 29974093862) (lf 113245) (lf 113245)) (node (lf 33878593) (lf 12667216490538) (lf 33878593) (lf 33878593)))) (node (node (node (lf 22722974343) (lf 211273) (lf 17623895038012) (lf 22722974343)) (node (lf 14645746219) (lf 11840188864536) (lf 14645746219) (lf 14645746219)) (node (lf 54365831) (lf 8738253802859560) (lf 54365831) (lf 54365831)) (node (lf 61197993) (lf 17611278523404) (lf 61197993) (lf 61197993))) (node (node (lf 27955371144) (lf 219517) (lf 27955371144) (lf 27955371144)) (node (lf 10774259140674578) (lf 17067432538170) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 10892381711) (lf 8953896059334700) (lf 10892381711) (lf 10892381711)) (node (lf 62247633) (lf 11289068849166) (lf 62247633) (lf 62247633))) (node (node (lf 49100435) (lf 21917399064) (lf 49100435) (lf 49100435)) (node (lf 33468804777) (lf 8737701899557912) (lf 33468804777) (lf 33468804777)) (node (lf 126675) (lf 8739768852584512) (lf 126675) (lf 126675)) (node (lf 9024343214502072) (lf 13078997000230) (lf 9024343214502072) (lf 9024343214502072))) (node (node (lf 8104935922943110) (lf 13770115551286) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 34276212383) (lf 6556271619103774) (lf 34276212383) (lf 34276212383)) (node (lf 54885) (lf 32002333756) (lf 54885) (lf 54885)) (node (lf 208137) (lf 24711819312) (lf 208137) (lf 208137))))) (node (node (node (node (lf 75403) (lf 199973) (lf 16244131530800) (lf 75403)) (node (lf 14105727497) (lf 14044585826368) (lf 14105727497) (lf 14105727497)) (node (lf 17071673) (lf 7261196016713758) (lf 17071673) (lf 17071673)) (node (lf 117349) (lf 6485350165793800) (lf 117349) (lf 117349))) (node (node (lf 11278859) (lf 217431) (lf 11278859) (lf 11278859)) (node (lf 8468586027) (lf 14177456397342) (lf 8468586027) (lf 8468586027)) (node (lf 31329718981) (lf 7189592200469548) (lf 31329718981) (lf 31329718981)) (node (lf 62772939) (lf 17614499761164) (lf 62772939) (lf 62772939))) (node (node (lf 55915157) (lf 26218143790) (lf 55915157) (lf 55915157)) (node (lf 32797451412) (lf 17070116892750) (lf 32797451412) (lf 32797451412)) (node (lf 23100636305480) (lf 8739766436665390) (lf 23100636305480) (lf 23100636305480)) (node (lf 16271067733) (lf 11427313110036) (lf 16271067733) (lf 16271067733))) (node (node (lf 15897) (lf 11842341328936) (lf 15897) (lf 15897)) (node (lf 25684698795) (lf 7261195211407384) (lf 25684698795) (lf 25684698795)) (node (lf 65385173) (lf 17069306343496) (lf 65385173) (lf 65385173)) (node (lf 6849983638762731580) (lf 15965226039334) (lf 6849983638762731580) (lf 6849983638762731580)))) (node (node (node (lf 43324037) (lf 216367) (lf 15967641958456) (lf 43324037)) (node (lf 15967659052168) (lf 17069324955720) (lf 15967659052168) (lf 15967659052168)) (node (lf 67207870) (lf 14177451154462) (lf 67207870) (lf 67207870)) (node (lf 62245573) (lf 13074970468360) (lf 62245573) (lf 62245573))) (node (node (lf 9502945590383622) (lf 207203) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 5444222897855679502) (lf 12530067991596) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 53843595) (lf 7049679344792620) (lf 53843595) (lf 53843595)) (node (lf 31869737645) (lf 26324525068) (lf 31869737645) (lf 31869737645))) (node (node (lf 41758343) (lf 33323806787) (lf 41758343) (lf 41758343)) (node (lf 33200369319) (lf 8736602387921944) (lf 33200369319) (lf 33200369319)) (node (lf 124627) (lf 7473130105772086) (lf 124627) (lf 124627)) (node (lf 65400503) (lf 8174478674646052) (lf 65400503) (lf 65400503))) (node (node (lf 45437605) (lf 13217267744812) (lf 45437605) (lf 45437605)) (node (lf 8740697647) (lf 8739900922829848) (lf 8740697647) (lf 8740697647)) (node (lf 128733) (lf 55336972) (lf 128733) (lf 128733)) (node (lf 9024755801373886) (lf 8390120662685734) (lf 9024755801373886) (lf 9024755801373886)))) (node (node (node (lf 43855495) (lf 203069) (lf 16244131530812) (lf 43855495)) (node (lf 8245123388097674) (lf 17482447125582) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 8036632798268098) (lf 8737566608087080) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64868007) (lf 14311925774344) (lf 64868007) (lf 64868007))) (node (node (lf 27829026447) (lf 203659) (lf 27829026447) (lf 27829026447)) (node (lf 6589012521) (lf 17478138788910) (lf 6589012521) (lf 6589012521)) (node (lf 31863445189) (lf 13767013339180) (lf 31863445189) (lf 31863445189)) (node (lf 62758575) (lf 31703726092) (lf 62758575) (lf 62758575))) (node (node (lf 7612489329617032) (lf 13216056901656) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 16257413673) (lf 7048714587756568) (lf 16257413673) (lf 16257413673)) (node (lf 8600133718083732) (lf 8739905486232634) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 6777925770114281528) (lf 16239836559396) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 31050257063) (lf 13770113454126) (lf 31050257063) (lf 31050257063)) (node (lf 17062194735) (lf 6133921711937566) (lf 17062194735) (lf 17062194735)) (node (lf 24422989) (lf 58488880) (lf 24422989) (lf 24422989)) (node (lf 67498689) (lf 15965762910250) (lf 67498689) (lf 67498689)))) (node (node (node (lf 22720877189) (lf 211277) (lf 7331843934292030) (lf 22720877189)) (node (lf 14642600485) (lf 13214578409496) (lf 14642600485) (lf 14642600485)) (node (lf 10890808901) (lf 7190828614189096) (lf 10890808901) (lf 10890808901)) (node (lf 61196969) (lf 16237689055244) (lf 61196969) (lf 61196969))) (node (node (lf 39660179) (lf 215423) (lf 39660179) (lf 39660179)) (node (lf 49112723) (lf 14044580845632) (lf 49112723) (lf 49112723)) (node (lf 11759150178276366) (lf 7471617203530798) (lf 11759150178276366) (lf 11759150178276366)) (node (lf 32005804240) (lf 8314938333350926) (lf 32005804240) (lf 32005804240))) (node (node (lf 57750676) (lf 11841668929566) (lf 57750676) (lf 57750676)) (node (lf 65372857) (lf 6767926803721240) (lf 65372857) (lf 65372857)) (node (lf 126663) (lf 14182014557248) (lf 126663) (lf 126663)) (node (lf 33355379) (lf 16240104988710) (lf 33355379) (lf 33355379))) (node (node (lf 5513169417) (lf 17068650459190) (lf 5513169417) (lf 5513169417)) (node (lf 25684696735) (lf 11978427882526) (lf 25684696735) (lf 25684696735)) (node (lf 6381115388755739682) (lf 18266200072) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 206093) (lf 15967641956400) (lf 206093) (lf 206093)))))) (node (node (node (node (node (lf 5639) (lf 202005) (lf 26324531248) (lf 5639)) (node (lf 7661178377) (lf 13770116599866) (lf 7661178377) (lf 7661178377)) (node (lf 34275683999) (lf 8738252460682270) (lf 34275683999) (lf 34275683999)) (node (lf 117411) (lf 10188751906824) (lf 117411) (lf 117411))) (node (node (lf 27017945737) (lf 215375) (lf 9023580025183294) (lf 27017945737)) (node (lf 14645746213) (lf 17062869135384) (lf 14645746213) (lf 14645746213)) (node (lf 14114132489) (lf 8950047231737896) (lf 14114132489) (lf 14114132489)) (node (lf 33481396905) (lf 13491046991884) (lf 33481396905) (lf 33481396905))) (node (node (lf 11415071237) (lf 21917409304) (lf 11415071237) (lf 11415071237)) (node (lf 48588437) (lf 17480554708032) (lf 48588437) (lf 48588437)) (node (lf 32132404879) (lf 8738529486074926) (lf 32132404879) (lf 32132404879)) (node (lf 30729779) (lf 17611278540814) (lf 30729779) (lf 30729779))) (node (node (lf 16530971) (lf 13425303909406) (lf 16530971) (lf 16530971)) (node (lf 33470902953) (lf 12527378394136) (lf 33470902953) (lf 33470902953)) (node (lf 45653) (lf 17068232601664) (lf 45653) (lf 45653)) (node (lf 66975419) (lf 6697285060158502) (lf 66975419) (lf 66975419)))) (node (node (node (lf 68101) (lf 200999) (lf 16386939738160) (lf 68101)) (node (lf 31317118629) (lf 14594751899712) (lf 31317118629) (lf 31317118629)) (node (lf 17331157553) (lf 7261745772531742) (lf 17331157553) (lf 17331157553)) (node (lf 30726757) (lf 8596412506852360) (lf 30726757) (lf 30726757))) (node (node (lf 53302923) (lf 218459) (lf 53302923) (lf 53302923)) (node (lf 14911036967) (lf 11842336348200) (lf 14911036967) (lf 14911036967)) (node (lf 31329718921) (lf 8948810818018348) (lf 31329718921) (lf 31329718921)) (node (lf 121453) (lf 13079533868044) (lf 121453) (lf 121453))) (node (node (lf 109205) (lf 25812607040) (lf 109205) (lf 109205)) (node (lf 8470687271) (lf 33323808888) (lf 8470687271) (lf 8470687271)) (node (lf 28105872017) (lf 8740316192483374) (lf 28105872017) (lf 28105872017)) (node (lf 65399525) (lf 13488899520532) (lf 65399525) (lf 65399525))) (node (node (lf 22051) (lf 13425306530856) (lf 22051) (lf 22051)) (node (lf 17205419664554) (lf 7191376222523416) (lf 17205419664554) (lf 17205419664554)) (node (lf 17071611154584) (lf 14595942033484) (lf 17071611154584) (lf 17071611154584)) (node (lf 13449243307596862) (lf 7331428396203046) (lf 13449243307596862) (lf 13449243307596862)))) (node (node (node (lf 69127) (lf 208177) (lf 7331843128985656) (lf 69127)) (node (lf 5372024291182269986) (lf 14595960645708) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 38467) (lf 17063669198878) (lf 38467) (lf 38467)) (node (lf 118375) (lf 16785836367880) (lf 118375) (lf 118375))) (node (node (lf 27821153931) (lf 209257) (lf 27821153931) (lf 27821153931)) (node (lf 32128196267) (lf 14179335445548) (lf 32128196267) (lf 32128196267)) (node (lf 10891859525) (lf 7050091661656108) (lf 10891859525) (lf 10891859525)) (node (lf 12885122300288046) (lf 32779558924) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 7656975893) (lf 34129116227) (lf 7656975893) (lf 7656975893)) (node (lf 8668436978558102) (lf 6555858496933912) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 6128138514200037396) (lf 17479207811126) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 64868023) (lf 13078728564772) (lf 64868023) (lf 64868023))) (node (node (lf 45435525) (lf 14591657289772) (lf 45435525) (lf 45435525)) (node (lf 17062723127) (lf 8951419473799192) (lf 17062723127) (lf 17062723127)) (node (lf 108235) (lf 29967808526) (lf 108235) (lf 108235)) (node (lf 17347443265) (lf 13491852304426) (lf 17347443265) (lf 17347443265)))) (node (node (node (lf 9291426234108932) (lf 219457) (lf 16245742149692) (lf 9291426234108932)) (node (lf 8200149547) (lf 33337178232) (lf 8200149547) (lf 8200149547)) (node (lf 101959) (lf 7471066642406440) (lf 101959) (lf 101959)) (node (lf 12674634408839240) (lf 17610473240584) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 7259959083474566) (lf 219513) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 20897309677608) (lf 17066895667254) (lf 20897309677608) (lf 20897309677608)) (node (lf 15146256012484) (lf 7473266202549292) (lf 15146256012484) (lf 15146256012484)) (node (lf 62773993) (lf 17617720998924) (lf 62773993) (lf 62773993))) (node (node (lf 81563) (lf 14040690628632) (lf 81563) (lf 81563)) (node (lf 48590505) (lf 11840183621656) (lf 48590505) (lf 48590505)) (node (lf 60951) (lf 7191381591232576) (lf 60951) (lf 60951)) (node (lf 34559341241) (lf 9020690317477924) (lf 34559341241) (lf 34559341241))) (node (node (lf 31052357287) (lf 17068648362030) (lf 31052357287) (lf 31052357287)) (node (lf 25954186911) (lf 7189452882466846) (lf 25954186911) (lf 25954186911)) (node (lf 113357) (lf 17622164897848) (lf 113357) (lf 113357)) (node (lf 203659) (lf 8316591358901290) (lf 203659) (lf 203659))))) (node (node (node (node (lf 75397) (lf 213273) (lf 31972685872) (lf 75397)) (node (lf 6587435529) (lf 17068651507770) (lf 6587435529) (lf 6587435529)) (node (lf 8950050334534814) (lf 7190414955148318) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 124651) (lf 6485212726839304) (lf 124651) (lf 124651))) (node (node (lf 7047339141565572) (lf 211285) (lf 9023445002147920) (lf 7047339141565572)) (node (lf 45438116) (lf 11840994170910) (lf 45438116) (lf 45438116)) (node (lf 5912387943877871624) (lf 8739903070313512) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 28628555) (lf 16789594458124) (lf 28628555) (lf 28628555))) (node (node (lf 40184467) (lf 21244184094) (lf 40184467) (lf 40184467)) (node (lf 64317077) (lf 26881357896) (lf 64317077) (lf 64317077)) (node (lf 8389164252630158) (lf 7190829419495470) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 64349875) (lf 16236883769358) (lf 64349875) (lf 64349875))) (node (node (lf 25677346447) (lf 14044987168798) (lf 25677346447) (lf 25677346447)) (node (lf 95803) (lf 7190414149841944) (lf 95803) (lf 95803)) (node (lf 45641) (lf 7473132521691208) (lf 45641) (lf 45641)) (node (lf 17346914925) (lf 7331016079339558) (lf 17346914925) (lf 17346914925)))) (node (node (node (lf 18092549) (lf 208167) (lf 7331017689952306) (lf 18092549)) (node (lf 24874666633) (lf 26222852160) (lf 24874666633) (lf 24874666633)) (node (lf 33849913) (lf 8950595645378590) (lf 33849913) (lf 33849913)) (node (lf 30722597) (lf 6696731277808648) (lf 30722597) (lf 30722597))) (node (node (lf 9434640309031940) (lf 215393) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 8468059687) (lf 14041359620136) (lf 8468059687) (lf 8468059687)) (node (lf 8177644761352328) (lf 7190141956287532) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 12814616116631596) (lf 16240641856524) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 5009904806540354566) (lf 26894737480) (lf 5009904806540354566) (lf 5009904806540354566)) (node (lf 5588619149531696150) (lf 6062590089247768) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 54893201) (lf 17478134069294) (lf 54893201) (lf 54893201)) (node (lf 33354359) (lf 6485353923890212) (lf 33354359) (lf 33354359))) (node (node (lf 87715) (lf 17068646789160) (lf 87715) (lf 87715)) (node (lf 8740173357) (lf 13764328984600) (lf 8740173357) (lf 8740173357)) (node (lf 42523) (lf 17070111649870) (lf 42523) (lf 42523)) (node (lf 34560925375) (lf 9020278269049894) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 37556871) (lf 210231) (lf 9021517635559480) (lf 37556871)) (node (lf 31587130027) (lf 27431598156) (lf 31587130027) (lf 31587130027)) (node (lf 100933) (lf 6415398032922664) (lf 100933) (lf 100933)) (node (lf 29150759) (lf 6697693350490120) (lf 29150759) (lf 29150759))) (node (node (lf 23529857679) (lf 207213) (lf 23529857679) (lf 23529857679)) (node (lf 32123997839) (lf 17477870353452) (lf 32123997839) (lf 32123997839)) (node (lf 10891856397) (lf 8738941534502956) (lf 10891856397) (lf 10891856397)) (node (lf 62772943) (lf 13493731356684) (lf 62772943) (lf 62772943))) (node (node (lf 14955017) (lf 11841667356696) (lf 14955017) (lf 14955017)) (node (lf 8739122729) (lf 8737289582694424) (lf 8739122729) (lf 8739122729)) (node (lf 32941386437) (lf 8950049647657018) (lf 32941386437) (lf 32941386437)) (node (lf 17345866345) (lf 16239836553252) (lf 17345866345) (lf 17345866345))) (node (node (lf 85543) (lf 23128242220) (lf 85543) (lf 85543)) (node (lf 8471211567) (lf 6063278089326622) (lf 8471211567) (lf 8471211567)) (node (lf 104091) (lf 29973569572) (lf 104091) (lf 104091)) (node (lf 33880697) (lf 16378081337386) (lf 33880697) (lf 33880697)))) (node (node (node (lf 20573393543) (lf 202053) (lf 17623358165052) (lf 20573393543)) (node (lf 6051088909) (lf 34142485628) (lf 6051088909) (lf 6051088909)) (node (lf 60658375) (lf 6556822717099048) (lf 60658375) (lf 60658375)) (node (lf 12674634408300584) (lf 19074653196) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 27955371144) (lf 212349) (lf 27955371144) (lf 27955371144)) (node (lf 91699) (lf 14043775539258) (lf 91699) (lf 91699)) (node (lf 16247379040964) (lf 14591647066156) (lf 16247379040964) (lf 16247379040964)) (node (lf 62771921) (lf 16799258171404) (lf 62771921) (lf 62771921))) (node (node (lf 41760403) (lf 14594741413912) (lf 41760403) (lf 41760403)) (node (lf 25952611993) (lf 6767377047903256) (lf 25952611993) (lf 25952611993)) (node (lf 111303) (lf 13769697693760) (lf 111303) (lf 111303)) (node (lf 9024343486083256) (lf 6907841538446374) (lf 9024343486083256) (lf 9024343486083256))) (node (node (lf 8104935923207842) (lf 13425310200886) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 34276212407) (lf 11840988928030) (lf 34276212407) (lf 34276212407)) (node (lf 66129) (lf 31703737916) (lf 66129) (lf 66129)) (node (lf 200969) (lf 8177090820087850) (lf 200969) (lf 200969))))) (node (node (node (node (lf 75399) (lf 218399) (lf 17617720998960) (lf 75399)) (node (lf 14103628297) (lf 13769707917376) (lf 14103628297) (lf 14103628297)) (node (lf 98881) (lf 8949633572697118) (lf 98881) (lf 98881)) (node (lf 124579) (lf 5992768952880136) (lf 124579) (lf 124579))) (node (node (lf 7048439728771716) (lf 218453) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 61954724) (lf 13215383715870) (lf 61954724) (lf 61954724)) (node (lf 31325523593) (lf 6415536008748076) (lf 31325523593) (lf 31325523593)) (node (lf 65919723) (lf 22295890956) (lf 65919723) (lf 65919723))) (node (node (lf 55913107) (lf 23128252460) (lf 55913107) (lf 55913107)) (node (lf 64309909) (lf 27418228812) (lf 64309909) (lf 64309909)) (node (lf 21274189) (lf 8950048037044270) (lf 21274189) (lf 21274189)) (node (lf 16807945813) (lf 7331837491841038) (lf 16807945813) (lf 16807945813))) (node (node (lf 15281266963598) (lf 21918971934) (lf 15281266963598) (lf 15281266963598)) (node (lf 16524801587) (lf 8949632767390744) (lf 16524801587) (lf 16524801587)) (node (lf 23368217) (lf 8739907365280840) (lf 23368217) (lf 23368217)) (node (lf 6849983639570143292) (lf 13078997006374) (lf 6849983639570143292) (lf 6849983639570143292)))) (node (node (node (lf 18098693) (lf 203051) (lf 13081412925496) (lf 18098693)) (node (lf 12667110115464) (lf 14183098522696) (lf 12667110115464) (lf 12667110115464)) (node (lf 50691256) (lf 8950870523287582) (lf 50691256) (lf 50691256)) (node (lf 61196997) (lf 12250333601800) (lf 61196997) (lf 61196997))) (node (node (lf 73231) (lf 221537) (lf 73231) (lf 73231)) (node (lf 14914706983) (lf 22586390568) (lf 14914706983) (lf 14914706983)) (node (lf 20748875) (lf 12530062748716) (lf 20748875) (lf 20748875)) (node (lf 62245581) (lf 23903887372) (lf 62245581) (lf 62245581))) (node (node (lf 48050839) (lf 27700043854) (lf 48050839) (lf 48050839)) (node (lf 25684176551) (lf 7047752515075096) (lf 25684176551) (lf 25684176551)) (node (lf 42563) (lf 13218599698486) (lf 42563) (lf 42563)) (node (lf 65400563) (lf 11704335356964) (lf 65400563) (lf 65400563))) (node (node (lf 10280714513697314) (lf 12530072972332) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 21723960603692) (lf 14039206893592) (lf 21723960603692) (lf 21723960603692)) (node (lf 114397) (lf 29966235656) (lf 114397) (lf 114397)) (node (lf 9024756340350174) (lf 8388196517322790) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 39657095) (lf 220471) (lf 17617720998972) (lf 39657095)) (node (lf 31590276779) (lf 17070110579779) (lf 31590276779) (lf 31590276779)) (node (lf 5840189336935760900) (lf 7189454224644136) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 61197991) (lf 8316174478635016) (lf 61197991) (lf 61197991))) (node (node (lf 27824823947) (lf 209263) (lf 27824823947) (lf 27824823947)) (node (lf 16378768215182) (lf 14591920744494) (lf 16378768215182) (lf 16378768215182)) (node (lf 5984586550283110412) (lf 7261747651579948) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 62770863) (lf 26324531212) (lf 62770863) (lf 62770863))) (node (node (lf 12664958429320) (lf 13424765463576) (lf 12664958429320) (lf 12664958429320)) (node (lf 16255315497) (lf 6415395885439000) (lf 16255315497) (lf 16255315497)) (node (lf 7755433910044820) (lf 8739768047278138) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 16267915833) (lf 13491047004196) (lf 16267915833) (lf 16267915833))) (node (node (lf 5299825683971458054) (lf 13424771230766) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17062196783) (lf 8737290388000798) (lf 17062196783) (lf 17062196783)) (node (lf 47701) (lf 29974100006) (lf 47701) (lf 47701)) (node (lf 67501817) (lf 13079533877290) (lf 67501817) (lf 67501817)))) (node (node (node (lf 27017941639) (lf 213321) (lf 16799526607932) (lf 27017941639)) (node (lf 14641550861) (lf 11977627819032) (lf 14641550861) (lf 14641550861)) (node (lf 60657287) (lf 8949360036965416) (lf 60657287) (lf 60657287)) (node (lf 33481412265) (lf 11702186289164) (lf 33481412265) (lf 33481412265))) (node (node (lf 54600328) (lf 210303) (lf 54600328) (lf 54600328)) (node (lf 49114803) (lf 25002309690) (lf 49114803) (lf 49114803)) (node (lf 14919441935) (lf 17477865633836) (lf 14919441935) (lf 14919441935)) (node (lf 67492561) (lf 9018488341415950) (lf 67492561) (lf 67492561))) (node (node (lf 49100427) (lf 20433634840) (lf 49100427) (lf 49100427)) (node (lf 33468804761) (lf 11977622576152) (lf 33468804761) (lf 33468804761)) (node (lf 108183) (lf 14044575602752) (lf 108183) (lf 108183)) (node (lf 128635) (lf 13491315433510) (lf 128635) (lf 128635))) (node (node (lf 86569) (lf 14044993460278) (lf 86569) (lf 86569)) (node (lf 25684700847) (lf 6767377853209630) (lf 25684700847) (lf 25684700847)) (node (lf 58981) (lf 34415116348) (lf 58981) (lf 58981)) (node (lf 198925) (lf 13081412923440) (lf 198925) (lf 198925))))) (node (node (node (node (lf 83595) (lf 202021) (lf 15970863194160) (lf 83595)) (node (lf 14107824649) (lf 14044996081728) (lf 14107824649) (lf 14107824649)) (node (lf 17071665) (lf 7472302250819614) (lf 17071665) (lf 17071665)) (node (lf 28627557) (lf 11425702497288) (lf 28627557) (lf 28627557))) (node (node (lf 11279883) (lf 218455) (lf 11279883) (lf 11279883)) (node (lf 6589011471) (lf 14589773260830) (lf 6589011471) (lf 6589011471)) (node (lf 29178038921) (lf 7259960945171500) (lf 29178038921) (lf 29178038921)) (node (lf 62772907) (lf 22829618188) (lf 62772907) (lf 62772907))) (node (node (lf 40184453) (lf 24465409590) (lf 40184453) (lf 40184453)) (node (lf 32795871380) (lf 17482433756238) (lf 32795871380) (lf 32795871380)) (node (lf 28105874121) (lf 14042159683630) (lf 28105874121) (lf 28105874121)) (node (lf 16807938645) (lf 11702187873300) (lf 16807938645) (lf 16807938645))) (node (node (lf 33311) (lf 13423427475496) (lf 33311) (lf 33311)) (node (lf 25684694683) (lf 7472301445513240) (lf 25684694683) (lf 25684694683)) (node (lf 56994457) (lf 17481623730248) (lf 56994457) (lf 56994457)) (node (lf 130687) (lf 16240104994854) (lf 130687) (lf 130687)))) (node (node (node (lf 51712645) (lf 198961) (lf 16242520913976) (lf 51712645)) (node (lf 15967659051144) (lf 26894727240) (lf 15967659051144) (lf 15967659051144)) (node (lf 34410429624) (lf 8951007962242078) (lf 34410429624) (lf 34410429624)) (node (lf 62245541) (lf 13487288901640) (lf 62245541) (lf 62245541))) (node (node (lf 9505146761122822) (lf 199017) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 25681548967) (lf 12804945900588) (lf 25681548967) (lf 25681548967)) (node (lf 61710027) (lf 7190416834196524) (lf 61710027) (lf 61710027)) (node (lf 16317982808236) (lf 27938283532) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 48053911) (lf 33337188472) (lf 48053911) (lf 48053911)) (node (lf 25683650215) (lf 10878110940184) (lf 25683650215) (lf 25683650215)) (node (lf 108179) (lf 14043233425462) (lf 108179) (lf 108179)) (node (lf 66973427) (lf 8315216164049956) (lf 66973427) (lf 66973427))) (node (node (lf 23264053893) (lf 13426112888876) (lf 23264053893) (lf 23264053893)) (node (lf 8740697631) (lf 14176645848088) (lf 8740697631) (lf 8740697631)) (node (lf 113307) (lf 58482700) (lf 113307) (lf 113307)) (node (lf 8989227831901374) (lf 8601226896791590) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 52252295) (lf 208189) (lf 16381571008572) (lf 52252295)) (node (lf 8245948021818506) (lf 17070935568468) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 7473132551373956) (lf 11842331105320) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 60657319) (lf 15961199507464) (lf 60657319) (lf 60657319))) (node (node (lf 6132957785691270) (lf 211321) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 8737021485) (lf 12806288077878) (lf 8737021485) (lf 8737021485)) (node (lf 29717011141) (lf 8950597524426796) (lf 29717011141) (lf 29717011141)) (node (lf 34288293551) (lf 31972685836) (lf 34288293551) (lf 34288293551))) (node (node (lf 14868143221896) (lf 13426107645976) (lf 14868143221896) (lf 14868143221896)) (node (lf 16257413657) (lf 7189452077160472) (lf 16257413657) (lf 16257413657)) (node (lf 45639) (lf 8951011720338490) (lf 45639) (lf 45639)) (node (lf 6777925769845846072) (lf 16789594470436) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 24606232199) (lf 14044991363118) (lf 24606232199) (lf 24606232199)) (node (lf 17062194719) (lf 6415396690745374) (lf 17062194719) (lf 17062194719)) (node (lf 32815701) (lf 29980392496) (lf 32815701) (lf 32815701)) (node (lf 34560667840) (lf 16240641865770) (lf 34560667840) (lf 34560667840)))) (node (node (node (lf 27015844485) (lf 212301) (lf 8598481338927166) (lf 27015844485)) (node (lf 8200149517) (lf 13764334227480) (lf 8200149517) (lf 8200149517)) (node (lf 14114132551) (lf 7261197358891048) (lf 14114132551) (lf 14114132551)) (node (lf 33481411241) (lf 11704333781004) (lf 33481411241) (lf 33481411241))) (node (node (lf 40708755) (lf 217471) (lf 40708755) (lf 40708755)) (node (lf 63796915) (lf 14182019800128) (lf 63796915) (lf 63796915)) (node (lf 11759150178274318) (lf 8738254608165934) (lf 11759150178274318) (lf 11759150178274318)) (node (lf 34422249680) (lf 9018625780370446) (lf 34422249680) (lf 34422249680))) (node (node (lf 112794) (lf 13423424854046) (lf 112794) (lf 112794)) (node (lf 48583321) (lf 7049401782529048) (lf 48583321) (lf 48583321)) (node (lf 102039) (lf 8951012525644864) (lf 102039) (lf 102039)) (node (lf 33355371) (lf 16377544466470) (lf 33355371) (lf 33355371))) (node (node (lf 14103629349) (lf 26220230710) (lf 14103629349) (lf 14103629349)) (node (lf 34275686063) (lf 6556821374921758) (lf 34275686063) (lf 34275686063)) (node (lf 118501) (lf 12662652016648) (lf 118501) (lf 118501)) (node (lf 208141) (lf 16242520911920) (lf 208141) (lf 208141)))))) (node (node (node (node (node (lf 4650039322884967428) (lf 206101) (lf 27938289712) (lf 4650039322884967428)) (node (lf 14107824679) (lf 14044994508858) (lf 14107824679) (lf 14107824679)) (node (lf 34275679903) (lf 12528183700510) (lf 34275679903) (lf 34275679903)) (node (lf 120551) (lf 7328538151626760) (lf 120551) (lf 120551))) (node (node (lf 27022140041) (lf 216399) (lf 8177094309748804) (lf 27022140041)) (node (lf 14641547789) (lf 20438906904) (lf 14641547789) (lf 14641547789)) (node (lf 5912387943877872708) (lf 7473128226723880) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 8741766846058664) (lf 14315683858444) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 18969802318852) (lf 20438877720) (lf 18969802318852) (lf 18969802318852)) (node (lf 64320179) (lf 14045654587464) (lf 64320179) (lf 64320179)) (node (lf 8389164252632262) (lf 12805209093166) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 31254067) (lf 13488094214158) (lf 31254067) (lf 31254067))) (node (node (lf 8138255) (lf 13216058474526) (lf 8138255) (lf 8138255)) (node (lf 33470902937) (lf 8949357889481752) (lf 33470902937) (lf 33470902937)) (node (lf 23374409) (lf 8953898743689280) (lf 23374409) (lf 23374409)) (node (lf 65922747) (lf 12666679619622) (lf 65922747) (lf 65922747)))) (node (node (node (lf 3412485) (lf 202023) (lf 16799258171440) (lf 3412485)) (node (lf 24874667657) (lf 17068242825280) (lf 24874667657) (lf 24874667657)) (node (lf 33849917) (lf 7472852006637598) (lf 33849917) (lf 33849917)) (node (lf 28625477) (lf 9018624975064072) (lf 28625477) (lf 28625477))) (node (node (lf 13904191757451) (lf 207763) (lf 13904191757451) (lf 13904191757451)) (node (lf 8468585999) (lf 11979775302696) (lf 8468585999) (lf 8468585999)) (node (lf 8177645701663940) (lf 6556823253969964) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 16805841453) (lf 13491852301324) (lf 16805841453) (lf 16805841453))) (node (node (lf 77335) (lf 25807586880) (lf 77335) (lf 77335)) (node (lf 5586648824694721558) (lf 17488070900856) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 54894225) (lf 8951422426589230) (lf 54894225) (lf 54894225)) (node (lf 65399509) (lf 16237689075732) (lf 65399509) (lf 65399509))) (node (node (lf 26147) (lf 13216730873896) (lf 26147) (lf 26147)) (node (lf 17205419664538) (lf 7261744967225368) (lf 17205419664538) (lf 17205419664538)) (node (lf 47691) (lf 8951426453121100) (lf 47691) (lf 47691)) (node (lf 13449173917031486) (lf 8316590822030374) (lf 13449173917031486) (lf 13449173917031486)))) (node (node (node (lf 3936775) (lf 199987) (lf 8317005554812984) (lf 3936775)) (node (lf 5372023466279846922) (lf 17069842143299) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 101059) (lf 8953894180286494) (lf 101059) (lf 101059)) (node (lf 29151847) (lf 17610473234440) (lf 29151847) (lf 29151847))) (node (node (lf 21378702983) (lf 199021) (lf 21378702983) (lf 21378702983)) (node (lf 32123999887) (lf 14591652309036) (lf 32123999887) (lf 32123999887)) (node (lf 14651005515) (lf 7190829151060012) (lf 14651005515) (lf 14651005515)) (node (lf 12886153764576302) (lf 34393317388) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 6564361) (lf 34142494846) (lf 6564361) (lf 6564361)) (node (lf 8668024526163094) (lf 6766964731039768) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 6128983214411523092) (lf 7261199774810170) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 8953906156129462) (lf 13491046998052) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 60119717) (lf 14594746656812) (lf 60119717) (lf 60119717)) (node (lf 8740691487) (lf 17062863892504) (lf 8740691487) (lf 8740691487)) (node (lf 128723) (lf 15349981936654) (lf 128723) (lf 128723)) (node (lf 33881721) (lf 14316489170986) (lf 33881721) (lf 33881721)))) (node (node (node (lf 9293627404848132) (lf 220481) (lf 17620136927292) (lf 9293627404848132)) (node (lf 6588487181) (lf 17488066179139) (lf 6588487181) (lf 6588487181)) (node (lf 20746823) (lf 8737704047041576) (lf 20746823) (lf 20746823)) (node (lf 12674634408839208) (lf 6909211901459464) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 7259959083209862) (lf 199555) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 20899323730988) (lf 24465438774) (lf 20899323730988) (lf 20899323730988)) (node (lf 16245767640260) (lf 8739903607184428) (lf 16245767640260) (lf 16245767640260)) (node (lf 67493613) (lf 16244131530764) (lf 67493613) (lf 67493613))) (node (node (lf 79507) (lf 14044985595928) (lf 79507) (lf 79507)) (node (lf 48590489) (lf 8948670694709272) (lf 48590489) (lf 48590489)) (node (lf 12041175985327126) (lf 7261750335934528) (lf 12041175985327126) (lf 12041175985327126)) (node (lf 33481405113) (lf 6485629070234662) (lf 33481405113) (lf 33481405113))) (node (node (lf 31050256007) (lf 23396677678) (lf 31050256007) (lf 31050256007)) (node (lf 34276212411) (lf 7259821627168798) (lf 34276212411) (lf 34276212411)) (node (lf 114383) (lf 29981968444) (lf 114383) (lf 114383)) (node (lf 207763) (lf 7331841249937450) (lf 207763) (lf 207763))))) (node (node (node (node (lf 83589) (lf 214297) (lf 32779565104) (lf 83589)) (node (lf 14105727525) (lf 25007290426) (lf 14105727525) (lf 14105727525)) (node (lf 8950050334530718) (lf 7471889933956126) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 120515) (lf 11288263542792) (lf 120515) (lf 120515))) (node (node (lf 7048438653193348) (lf 212309) (lf 9023994757965904) (lf 7048438653193348)) (node (lf 31720821924) (lf 11978433125406) (lf 31720821924) (lf 31720821924)) (node (lf 31325523653) (lf 17065011376168) (lf 31325523653) (lf 31325523653)) (node (lf 28628523) (lf 17614231324684) (lf 28628523) (lf 28628523))) (node (node (lf 40184467) (lf 26213949470) (lf 40184467) (lf 40184467)) (node (lf 48581269) (lf 17481628449864) (lf 48581269) (lf 48581269)) (node (lf 8389164117101710) (lf 7472304398303278) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 8813030826419378) (lf 16374323247118) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 25677344399) (lf 14182426123294) (lf 25677344399) (lf 25677344399)) (node (lf 8471737883) (lf 7471889128649752) (lf 8471737883) (lf 8471737883)) (node (lf 62041) (lf 8739769926326344) (lf 62041) (lf 62041)) (node (lf 17346914877) (lf 8175441015762982) (lf 17346914877) (lf 17346914877)))) (node (node (node (lf 5511685) (lf 214313) (lf 14317562918962) (lf 5511685)) (node (lf 31321313957) (lf 17480559688768) (lf 31321313957) (lf 31321313957)) (node (lf 33849905) (lf 7473126884546590) (lf 33849905) (lf 33849905)) (node (lf 26511909) (lf 6907837511914504) (lf 26511909) (lf 26511909))) (node (node (lf 18427031853578) (lf 217441) (lf 18427031853578) (lf 18427031853578)) (node (lf 6319525391) (lf 14178798574632) (lf 6319525391) (lf 6319525391)) (node (lf 8177645701663880) (lf 7260510700989484) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 12815647311435820) (lf 16378081334284) (lf 12815647311435820) (lf 12815647311435820))) (node (node (lf 40185491) (lf 27418204227) (lf 40185491) (lf 40185491)) (node (lf 5588619561984085014) (lf 6414433812757528) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 54891153) (lf 6768205708162102) (lf 54891153) (lf 54891153)) (node (lf 31780407) (lf 11429460593700) (lf 31780407) (lf 31780407))) (node (node (lf 91811) (lf 17477338463272) (lf 91811) (lf 91811)) (node (lf 16794286651) (lf 8950594840072216) (lf 16794286651) (lf 16794286651)) (node (lf 63051) (lf 17070916956244) (lf 63051) (lf 63051)) (node (lf 34291445439) (lf 7331840713066534) (lf 34291445439) (lf 34291445439)))) (node (node (node (lf 39654023) (lf 213303) (lf 13494536666172) (lf 39654023)) (node (lf 25144153739) (lf 17482170301516) (lf 25144153739) (lf 25144153739)) (node (lf 11428729413) (lf 6556135522326568) (lf 11428729413) (lf 11428729413)) (node (lf 62771943) (lf 6908799584595976) (lf 62771943) (lf 62771943))) (node (node (lf 27824824975) (lf 209261) (lf 27824824975) (lf 27824824975)) (node (lf 32128196239) (lf 12530336427054) (lf 32128196239) (lf 32128196239)) (node (lf 14651005453) (lf 13217257521196) (lf 14651005453) (lf 14651005453)) (node (lf 62772911) (lf 14318368223244) (lf 62772911) (lf 62772911))) (node (node (lf 5047131659050690568) (lf 13423423281176) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8739122713) (lf 11565305712664) (lf 8739122713) (lf 8739122713)) (node (lf 32941386389) (lf 7261749530628154) (lf 32941386389) (lf 32941386389)) (node (lf 17345866297) (lf 16789594464292) (lf 17345866297) (lf 17345866297))) (node (node (lf 7394316839) (lf 26217609260) (lf 7394316839) (lf 7394316839)) (node (lf 8471211551) (lf 6555859302240286) (lf 8471211551) (lf 8471211551)) (node (lf 128667) (lf 28362962980) (lf 128667) (lf 128667)) (node (lf 17346916929) (lf 16790399770666) (lf 17346916929) (lf 17346916929)))) (node (node (node (lf 22720877191) (lf 209221) (lf 16386939738172) (lf 22720877191)) (node (lf 14641550885) (lf 10878116183064) (lf 14641550885) (lf 14641550885)) (node (lf 52792967) (lf 7190141419416616) (lf 52792967) (lf 52792967)) (node (lf 65393383) (lf 16236883745804) (lf 65393383) (lf 65393383))) (node (node (lf 27955371144) (lf 213919) (lf 27955371144) (lf 27955371144)) (node (lf 10770410849977362) (lf 14181214493754) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 106063) (lf 8951422158153772) (lf 106063) (lf 106063)) (node (lf 67493585) (lf 17623895037964) (lf 67493585) (lf 67493585))) (node (node (lf 41760395) (lf 17068642594840) (lf 41760395) (lf 41760395)) (node (lf 33470902967) (lf 7189589516114968) (lf 33470902967) (lf 33470902967)) (node (lf 126681) (lf 8950600208781376) (lf 126681) (lf 126681)) (node (lf 8777846451450040) (lf 12666678566950) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 8104385361822854) (lf 13218609922102) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 25954180767) (lf 8948671500015646) (lf 25954180767) (lf 25954180767)) (node (lf 24206459842640) (lf 31730751548) (lf 24206459842640) (lf 24206459842640)) (node (lf 201993) (lf 9023439901874218) (lf 201993) (lf 201993))))) (node (node (node (node (lf 83591) (lf 220447) (lf 14319978842160) (lf 83591)) (node (lf 7663276553) (lf 13770118172736) (lf 7663276553) (lf 7663276553)) (node (lf 17071677) (lf 7050089782607902) (lf 17071677) (lf 17071677)) (node (lf 100003) (lf 11425699351560) (lf 100003) (lf 100003))) (node (node (lf 71179) (lf 210263) (lf 71179) (lf 71179)) (node (lf 89647) (lf 13765139533854) (lf 89647) (lf 89647)) (node (lf 31327621829) (lf 6556273498151980) (lf 31327621829) (lf 31327621829)) (node (lf 62248619) (lf 16240104983564) (lf 62248619) (lf 62248619))) (node (node (lf 40184453) (lf 26217619500) (lf 40184453) (lf 40184453)) (node (lf 24742807700) (lf 17482165320780) (lf 24742807700) (lf 24742807700)) (node (lf 21274185) (lf 8739491558756398) (lf 21274185) (lf 21274185)) (node (lf 16808995429) (lf 8390117441460238) (lf 16808995429) (lf 16808995429))) (node (node (lf 15281266961550) (lf 26213939230) (lf 15281266961550) (lf 15281266961550)) (node (lf 8471209515) (lf 7050088977301528) (lf 8471209515) (lf 8471209515)) (node (lf 31765017) (lf 14183088299080) (lf 31765017) (lf 31765017)) (node (lf 6849983639570135100) (lf 13491315439654) (lf 6849983639570135100) (lf 6849983639570135100)))) (node (node (node (lf 18106885) (lf 207147) (lf 13493731358776) (lf 18106885)) (node (lf 15967659052196) (lf 14183106911304) (lf 15967659052196) (lf 15967659052196)) (node (lf 34410429624) (lf 7473264323501086) (lf 34410429624) (lf 34410429624)) (node (lf 61196965) (lf 12662652035080) (lf 61196965) (lf 61196965))) (node (node (lf 6316367367) (lf 200035) (lf 6316367367) (lf 6316367367)) (node (lf 14910508559) (lf 17477333482536) (lf 14910508559) (lf 14910508559)) (node (lf 54368971) (lf 8949360573836332) (lf 54368971) (lf 54368971)) (node (lf 62245549) (lf 24710766604) (lf 62245549) (lf 62245549))) (node (node (lf 41758355) (lf 28496961620) (lf 41758355) (lf 41758355)) (node (lf 33201943223) (lf 7188490004479000) (lf 33201943223) (lf 33201943223)) (node (lf 109267) (lf 8950049110786102) (lf 109267) (lf 109267)) (node (lf 66974455) (lf 11704338502692) (lf 66974455) (lf 66974455))) (node (node (lf 5263725831013024772) (lf 12804950881324) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 97855) (lf 8950869717981208) (lf 97855) (lf 97855)) (node (lf 113363) (lf 28362950668) (lf 113363) (lf 113363)) (node (lf 9024756340341950) (lf 8599302751428646) (lf 9024756340341950) (lf 9024756340341950)))) (node (node (node (lf 43851399) (lf 208185) (lf 14319978842172) (lf 43851399)) (node (lf 6556273527833738) (lf 17070130262094) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 28641168005) (lf 7259822969346088) (lf 28641168005) (lf 28641168005)) (node (lf 62770887) (lf 9019861925654536) (lf 62770887) (lf 62770887))) (node (node (lf 23529856647) (lf 218023) (lf 23529856647) (lf 23529856647)) (node (lf 16380782793870) (lf 17065821925422) (lf 16380782793870) (lf 16380782793870)) (node (lf 28105348805) (lf 7472853885685804) (lf 28105348805) (lf 28105348805)) (node (lf 66969295) (lf 27938289676) (lf 66969295) (lf 66969295))) (node (node (lf 14863981684872) (lf 12803740038168) (lf 14863981684872) (lf 14863981684872)) (node (lf 16255315481) (lf 6556133374842904) (lf 16255315481) (lf 16255315481)) (node (lf 8600134121530516) (lf 14043770296378) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 6777925770117435480) (lf 14315683870756) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 24607806119) (lf 13425308103726) (lf 24607806119) (lf 24607806119)) (node (lf 17062196767) (lf 11566111019038) (lf 17062196767) (lf 17062196767)) (node (lf 47693) (lf 15349988228134) (lf 47693) (lf 47693)) (node (lf 34560930497) (lf 13491852310570) (lf 34560930497) (lf 34560930497)))) (node (node (node (lf 27022135943) (lf 214345) (lf 17624163474492) (lf 27022135943)) (node (lf 8200149541) (lf 12527383637016) (lf 8200149541) (lf 8200149541)) (node (lf 8106588688450694) (lf 8949634914874408) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 65393381) (lf 19876816908) (lf 65393381) (lf 65393381))) (node (node (lf 75283) (lf 211867) (lf 75283) (lf 75283)) (node (lf 48064147) (lf 17479749401658) (lf 48064147) (lf 48064147)) (node (lf 11759150178276422) (lf 6556823522405422) (lf 11759150178276422) (lf 11759150178276422)) (node (lf 67490513) (lf 11426507803662) (lf 67490513) (lf 67490513))) (node (node (lf 78996) (lf 26212366360) (lf 78996) (lf 78996)) (node (lf 50688681) (lf 8948808133663768) (lf 50688681) (lf 50688681)) (node (lf 126687) (lf 8950875086690368) (lf 126687) (lf 126687)) (node (lf 33356411) (lf 14315952300070) (lf 33356411) (lf 33356411))) (node (node (lf 6587436581) (lf 14182432414774) (lf 6587436581) (lf 6587436581)) (node (lf 25684700831) (lf 7471065300229150) (lf 25684700831) (lf 25684700831)) (node (lf 54887) (lf 34418262076) (lf 54887) (lf 54887)) (node (lf 199949) (lf 13493731356720) (lf 199949) (lf 199949))))) (node (node (node (node (lf 99979) (lf 207141) (lf 16245742149680) (lf 99979)) (node (lf 5334235587691431944) (lf 14182024780864) (lf 5334235587691431944) (lf 5334235587691431944)) (node (lf 17331158577) (lf 8738939655454750) (lf 17331158577) (lf 17331158577)) (node (lf 30724709) (lf 6696456399899656) (lf 30724709) (lf 30724709))) (node (node (lf 44899979) (lf 210267) (lf 44899979) (lf 44899979)) (node (lf 14911036971) (lf 17063674441758) (lf 14911036971) (lf 14911036971)) (node (lf 31325522569) (lf 7471067179277356) (lf 31325522569) (lf 31325522569)) (node (lf 65918635) (lf 12254897001484) (lf 65918635) (lf 65918635))) (node (node (lf 55915157) (lf 26220240950) (lf 55915157) (lf 55915157)) (node (lf 32797444244) (lf 17070922199124) (lf 32797444244) (lf 32797444244)) (node (lf 54894285) (lf 8950872670771246) (lf 54894285) (lf 54894285)) (node (lf 13097123365570644) (lf 11702191019028) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 33305) (lf 13423695911976) (lf 33305) (lf 33305)) (node (lf 33738815147) (lf 8738938850148376) (lf 33738815147) (lf 33738815147)) (node (lf 65385161) (lf 7473270497516620) (lf 65385161) (lf 65385161)) (node (lf 13449243308649582) (lf 16377544472614) (lf 13449243308649582) (lf 13449243308649582)))) (node (node (node (lf 43330181) (lf 201009) (lf 16379960391736) (lf 43330181)) (node (lf 87595) (lf 17481641819208) (lf 87595) (lf 87595)) (node (lf 67207864) (lf 8740314044999710) (lf 67207864) (lf 67207864)) (node (lf 64342725) (lf 14311925768200) (lf 64342725) (lf 64342725))) (node (node (lf 9505146765057546) (lf 201065) (lf 9505146765057546) (lf 9505146765057546)) (node (lf 23533014671) (lf 13217262764076) (lf 23533014671) (lf 23533014671)) (node (lf 54367883) (lf 7260785578898476) (lf 54367883) (lf 54367883)) (node (lf 122479) (lf 31165800460) (lf 122479) (lf 122479))) (node (node (lf 48049799) (lf 37812291) (lf 48049799) (lf 48049799)) (node (lf 25683644055) (lf 8947708622027800) (lf 25683644055) (lf 25683644055)) (node (lf 109141) (lf 8950873744513078) (lf 109141) (lf 109141)) (node (lf 64874167) (lf 9018903611069476) (lf 64874167) (lf 64874167))) (node (node (lf 30781297317) (lf 13767023562796) (lf 30781297317) (lf 30781297317)) (node (lf 17062723131) (lf 8951007156935704) (lf 17062723131) (lf 17062723131)) (node (lf 114379) (lf 55343116) (lf 114379) (lf 114379)) (node (lf 131713) (lf 12254897004586) (lf 131713) (lf 131713)))) (node (node (node (lf 6977933276680327) (lf 209815) (lf 16793889441852) (lf 6977933276680327)) (node (lf 8245948290253962) (lf 28505339988) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 8036082504795268) (lf 8948672842192936) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 8671741968485542) (lf 16236078462984) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 7258857692533894) (lf 213369) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8737021481) (lf 13218604941366) (lf 8737021481) (lf 8737021481)) (node (lf 31864494789) (lf 7262022529488940) (lf 31864494789) (lf 31864494789)) (node (lf 34288291503) (lf 32779565068) (lf 34288291503) (lf 34288291503))) (node (node (lf 14868143220872) (lf 13765812719640) (lf 14868143220872) (lf 14868143220872)) (node (lf 16255308313) (lf 7259820821862424) (lf 16255308313) (lf 16255308313)) (node (lf 61017) (lf 17067427295290) (lf 61017) (lf 61017)) (node (lf 34559356649) (lf 17614231336996) (lf 34559356649) (lf 34559356649))) (node (node (lf 31052354215) (lf 14182430317614) (lf 31052354215) (lf 31052354215)) (node (lf 17062190623) (lf 6556134180149278) (lf 17062190623) (lf 17062190623)) (node (lf 32815693) (lf 32002333744) (lf 32815693) (lf 32815693)) (node (lf 199555) (lf 16378081343530) (lf 199555) (lf 199555)))) (node (node (node (lf 22722974341) (lf 216397) (lf 9020693807138878) (lf 22722974341)) (node (lf 14645748269) (lf 14039212136472) (lf 14645748269) (lf 14645748269)) (node (lf 14114132549) (lf 7472303592996904) (lf 14114132549) (lf 14114132549)) (node (lf 65393353) (lf 22024308748) (lf 65393353) (lf 65393353))) (node (node (lf 47000211) (lf 219519) (lf 47000211) (lf 47000211)) (node (lf 32664022707) (lf 14594336663616) (lf 32664022707) (lf 32664022707)) (node (lf 11759150042745870) (lf 12530331184174) (lf 11759150042745870) (lf 11759150042745870)) (node (lf 34422247632) (lf 11701385712654) (lf 34422247632) (lf 34422247632))) (node (node (lf 57750676) (lf 13423693290526) (lf 57750676) (lf 57750676)) (node (lf 65368745) (lf 7190139271932952) (lf 65368745) (lf 65368745)) (node (lf 126615) (lf 8740318608402496) (lf 126615) (lf 126615)) (node (lf 33355323) (lf 16789862899750) (lf 33355323) (lf 33355323))) (node (node (lf 7663276583) (lf 17480967322678) (lf 7663276583) (lf 7663276583)) (node (lf 34275686047) (lf 6767927609027614) (lf 34275686047) (lf 34275686047)) (node (lf 120549) (lf 18269345800) (lf 120549) (lf 120549)) (node (lf 197903) (lf 16792278822960) (lf 197903) (lf 197903)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f9a1298c9ccfe62963230cd97998c7cf063c08c318c6ca763c08e1d403ca6e4036317159a0198c4cbd23c287fe3de630f0678a118c2ca6e2f08aad8c1ca6e2ab62f33eaa2f18c0cbca290a2ff25b89c92a9ca6e2a962fb45991618bce2f22d1a2f70cf96818bcce6e1c78eda0cf87025a0412b2f4880e36c8f75049c1260048129893ccee8934dbf36e8dbe30c62ef3918e4a30c62df3918e4a89f62d317a87451c7e2d25e6871e8b798a18bacef21d78f2d1c7c71e62fa2e73eb87e68b8c6f621c62df1c798be2f493364ce833e5a0954a098a16e0b2a14e8b6c1828a082ed8b4c33a62883365a0870e8b4627f3658da230c62432d182b11c7d8ba388a27e6278e4e62ca2426288f863bf8bba1bd8b0a8b4979a0b2871e2f7a2d66268e668a187a28ac8f418a1cb0a2998a8e2a182068a162d72f587d68b2c27a0c9471f89f989e39398b22ee8e2289098a22c28f863bfa2ca3cb86f68b4979a0b28f26299915245591ee477913e47a911e2a38a8608182f62f298aa22789926298b662cf8cfe1c78fb63d08e563b862d34cd933a0cd968255282320aa82ee8b3c0da03ca15d8b2ce2289f989e39398b289098a23e18b0a2ee8a663bf91da47991de459915647c912a2f78a8e2a182068a1979a8a3833662696821b7a24b2d1a2498a1ca222f582ca0bd8b722f298aa2278a2a55298a662b819e2358a11890cbba299877e1d7a24289891e62af916644a8a8e0818bba8a1989a0ce979a0cf827a5a08b461ba82b18b1cbc60cd979a8b0c2ca0be616f09da16d8afc2de060832142ad0d242a62bb2cf8cfe3b8627f0b5a27e5e683365a0a2b708c82ed8ace25e44762af34b84b58aad1528a9d1ee47a62a317a86d21a2629f399878a3d0627f62ea27e0b882f98a5c2320bd627f39398b289f8f860b88a663888b0a8a59156477911e2a3a29b08182ed8a5cb0a2dd8eee2998e222f7a29a8a591ea47b911a4758bca2a18f2626598a98a6c2e21d3861a0bb62971db87ee3d08e66626629308d82f58a3ce661ee8f418a2ccfe37f6287399878a898628308b821a011627f2ee98b989ec8d6257627747791d9448d1223cb91c64786273246a26f44791de43a62572d1870e895626b4719121899c7ee09ea131898ceee3e2a2423d091da897d1de47c501b44791de406625b3c28e6e2f48fae1f38f6d895c2620ac62533278f69893ce6e2f48cde30c8f063658f69892c26a0ac502b4599029891d16245991c9890cf8a88fceee3cb623b098a13188dce6e88cce4e0dbcb363b6406f01b836d88bcb322f18aa9411c0ce41191ce3f5622b32e8cb62c062273c2a2233a18f6d3b9c35632e8ee5408d166408491f31a891e343448b0d0872e1378489871e1c640d621732aa215887c1462e861ef0d7a1ed276ccb234e89da0f9621b2f289c9885c0ae0f96213348856604e848d883c0aa2c0620b22089a222a620741390310dcc3420dc6203053a1ff2dc82f987ec8da25761f73288c3187cc35e3038c1a0f9802a18061ef00980360f98c1218061eb04c8151879cb322c061e33598c313b9c0ba0f84ed73b58ade3b961df420918346d91810bac2ea0b980453fbd1d23fb51b315f80ae12d8c0e0f951970b9874d3f0cfc20034fcf46d919538fe1c2174421338f82123f391b1876c05e05448c722388c5875c0ba2c051938719191874c0ae0f761cf173a1cb3fba1c7474907d467c3d60f6802630384bd3f4cfd2467504f47390453f2cfca413448b3478489870d046473907986fd07a172448704d84ce12150674749065177c1f217761bb0b5874d86dc88e0218c8622f61b3223808632188c1403cb362ac4fbf4118fbe45e8ccd3f3cfce40350634739061423d1d242361af39d868e2b88edd276c02612d49cf2768b7227361ab25d89d1869e15e0bf61a34668ff74538ff5867cb32866cbc62ab61838609061865cff2864d1b643661833efa181863c3520218c860e5618b465903b46d9039861cd4205284b9860cfea05851733f291722fd518f3569062473918d85fc34a025855e0e9502747b9025072cb9a27241c707180260725c5b1aa86be5bd5c3f0248c920e9455b090830114dc53670a9c521509c5914dc55a70f853670b455b156853271d617b0528ba185dc6ee21f617304f8d2e12f50f346b90f185bc18e853616b10183ee708614f0b2832124dcbce853491f24d891e2c0616734f84b5858c7563c4cf123c38c3134dc2de011496323688de0f949572588ada2554d3334d8d322e8615f0b382d2011615b2d082b9855d156336d1de4474cd73368be233561530b7814d3d7cbd22c08f5e2e8423f1be823e0ad614f2358a19852cf0a3dc614770b9c6e1039c81850cd3a12f613f3a1881d84ec6ea2d182b9445d02a45991fd0afc4ae12d82d634f8d422e842ab0af8ae20aa474b43591d244547471d28b9e1d1613716683e584cc2e20c9612f2cb86ae3ac5ca3728983e0cd973d84ac2ca0c95ca30cf833a59d5c0f703829272861270d0836d) (ReplayFast.packedGroup 6 0x458998a3318eba0cd99965f0957e29b824a2f582ca09ea12a85ba2be8fd86620808045458c6be458a3fe65ccf9a2c883365f08bd609ea12a5e6a40a1db99726688ef2396a3818ffce326658a6e8ff51632cc999638c8a662b58f9a2ec86be2c8916266883369008e5a5f0957e901a4133aca2478918bdd902cbd290262ff0b28ae22b5a16e0bda2be8995bc71c796b2666a2fe6f18f7e6678fba458a09b66583365f0933b0b2a359458cbd22ec86be2c88a6638c833690097c255fa4062f7916245991ca3ac8e5e654880a4ce5bcb030829d6f1d99a667871e1af8f9a6f19bca0cd97c255f82ca297a09a901a4028d69995903cbb23bb8e5a8f364072dc8bca8c3998e28a9991900ce320cd97c20b28f9a2ec8b2290099a290191de46f8eb23979952902c27a202a129901d11e8da8a8d900ce323e68bb23968eb246f82f647782064478a8d8ffcbc6388824a2ab63fb094865d894ce8289462ff1c796b266686be6628cc6031a2fe665999e3e683365f0957e2f582ca85ba3f60489cae7298dee07a63f72f182460bc635b2f182f98bfd6b21c7998a6668cc61af999e3aecbaa2998b223e68e323ae91be47091de471911e4568a862f7889a2278a2228b998e6648bca8bf4ca33288d0d6f2cbd28d69bc98fccafe0ac63ef2f388d62c063eb3df8eee3cb8cfe3888edd8f9c2b20aa8afe0308ede33089198afcbd68af50db24a8b013f3cfce43663e344a91e58f7ce6e1c0a3db3b68ee2391a24d243e26e24363d7060818e01163cf2c78f9a8f363d31aa8e5e3ac63cf4768f2d8e4ca2e8e463cb08182b18f1d0ce21863c347190ed8efc26204282ad8dfe37e3ad63bb47b91ea3d0509346d9091897cefe1e88e663d050b389790b18edce761ba8ee18ecc7023b563af2f48dae3da8f722bd8e8620481a28d4630f2f588d6292a30d8eac6aa8e9ce5e3ad62232f5880a88863a303081e98e7cbd636b819e3da8af68d4639b44090e58e5ca662a2639323389158e3c35218c638b663889e665637318ca37218d63873188c315a0cbd25a0637301f83958dbce563978b0209a99518d6cf8e6686337235a33544ad16644a510347b91018abc35a8ab63471eda2c914dc0c614d632b39c8cde3b4623b1ff8bd288e62db2f5a23984ccbd684c61477bc843a85162cb0e7865d41dd1ae41d51db3ac86871a191d98b1d3363ac6267088a227090804562fca6e2f1824a8db468747791bd1a0c6822bf868562dcfb221c58af08d826a2ce82b1628cb762de874d625ca6638c8a8d5e6cbd689956831fca225552c26a1b3a3594cecb7a2daa2c9434c10a856471f1c7979a43483365a0533733691bd434c71e5e6833a62890d21b6954a62593364ce82328b382f503cc0f20368045625c71e62558ab8558bdd627cbd60b2832285b8182074a2820ab471f2f590d209e82ca0c9876e20298be1c798b639698a66288f928d1989e3bf8f4247a91ee45483224cd933a0cf9682552a16e060819e8a098ae0bc871e62d8b1e2e98bca2f78a2a62a62b7396a261867ca6e867628747790b162eceee8a358b347b9099434d0d25e683365a082320c090d2625d79a0cd96822dea2b5434e2da62598be8ca82625a08bd60b287e60ca816a2bf954a06798ae43482fa47b8b762f291023de98aa35f8a2a626c96a27d589762e8eee0b2a3721c798b66268e5e62c968255298963d091ea47b90d1625cbd662550d362ea3721c798b66268e5e46ea12e8b190d162cd8ba2ec871e62d8b1e3bb8bd68dc989a397826284a876e3d091ea47b911a4548bde0b2a28662ca2932f1a2918a1d8ba2ec871e62d8e328a14dbb36ea3758b3e2ce0aa63833aca37f3d0a37b8a991b944bd1ee44b8acd8ddce7a3a08c318dcc71e62d8f9a62e619b29ba1998dbcb3a2ab50d338c98b1433d0d2433636b08182f58d9d1fa443d1ae443636329689d18d7c6f20aa63571bc887d8d3cbd61ffa1318d0c7c221a58a70b2a2d51c7c71e3ed98a58c9ca762e858a762998a18bcc1a601158a78d093364ce833a0cf979a5a0954a2f58b46098a16e0aca14e060a2811c7d8a65e6a3421c783365a08b463b68afe8d658a7552a2da8d796822c8a2f262f82ca8b5989a3998bd68d5a3421c7a3263b68ae22cd8b3e8d2a14e84a98b2629989e067876e2ea8efe62b8f4228ba2a98c9e2da8d796822c88bd68d5871e8d08ed62bfa34e85391ea06791ee62b915262e8bb22f78a2e8c9635f8d08b46098a35b08c82b18d5e2f262f8f8662e63532938a198d3e2f262f8e5639d8aee626989e3bf87a23d0634b2f5a3492bbcaee2bfa34b1f2a13140bd0d240b63471fba1318aae2aa2f758971db87b60ca819a62563431bda2d9428d1c6428633f456a32f471901d8c8ce7239a8c318bdc22601162db628a2da0ce97998b6d8a28bd93364ce954a0b28bd6098832285ba2d98bcc71e39ba2f26288fae8cb8eda2b88b465a0a3328c8633b25ba33736b8a0d8cccbd21f98f6e2e783258cbe2f21bd98a18cacbd2)) (q (ReplayFast.packedGroup 6 0x2ec96b20cd97c285082ca8e88b220ca93764de9c0e07a80f6043998a078819e060999201188ce8d1998e227a39689b89118d1c2ca0889f71703ca7e0ca96b20819f7266386fe70380f6043998a22e889e822633b2ada1b618f472b1ca91318cdcefe3d048d32348bf58c6cd3a12e62ff3e68e3284b62df25a89ed894c5ea1a0624f02088bd892cd4a274620b0eb868185ac3860e088c584dd03e3fd8165716c8d62535c3f01c807a2aa51ef0298b01477cc7231d8ed22bd894d474c27201150f726989ee44090f5473cb468f951c73eaa3d9470cb468f751b72eca3cd46ce39e8eb42bf0d682bd46bce668d151ab3eaa24d469ca468cd51a32f3a35101bcc5e01b519f0d6919d462c35a46c5177313a209276c35a276516f1ad9c59459c40285a45df0d385dd453c41270f44870d2848508fcb3a08f514b0d5a135179c34e17945e30d385e10e9c3460e943a30d183a1123c34a12348a322088a1229c88222948ab22088a90dac3420da4a8f2998a8d2a1ca662a143670d0836544dd16644d4fc74598fc5003d1b6003500b46d90093f7d1b63f7513b47491393f0d1d23f050d747490d540dd1d240d50ff46b90fd404d1c6404505f471905d451d1c647050e347790e143ed1de43e513347b913142fd0be46a514342f9189437d0be43748d345388d1401d14e4014fe34538fe1096d1a6096513f47391a13ffd1ce3ff4bf745d8bf544ed16e2fd4b674518b6544dd14a2d9513344f8b65438d1422d94acf44d8acd404d1322b34fc744e8acd234d0e2234425b4048259003cfc600343ab0d183a988bc2ca885c2620c9612f397a12d884cbd289461d32d1a3b5861cb428ef61731baa24985bca6e88b61670d5a215853c34a884614b0d5a1d1850cbd685b613b2f5a14d84ac35a85c49630d58961824c35a85959332f4a14947ac35a85048b722388b5230c88e2304e1f29d8e1d080ca7a08043970d483950f8c3560f843e70d583e512bc35a12b43df0d583dd0f6c3560f643d70d583d52adca6e2ad4aab29b8aa92acca6e2ac4983225898122ec88e22e48bf22388bd284cbce28448ef22488ed12fc35a12f44b30d684b112ec35a12e44b70d684b5285cbce2854a0f2f38a0d286cbce2864a1f2f38a1d3decbd23de4f6b2f48f693dccbd23dc46030d78601447c26a84e432f2f5832d0c8cbd60c843272f583253dbcbd23db4f772f48f7543bce7a8c649170d6a185072c1ca7dc466301e89c90cad6b21c7866224583365f0957e0ca8bda43b99521a9911d43be40a43b511f1c7911e66280c62f5a16e4dd995247a8ae2853819a64c83d60e79f1a0749c3547ad99e3df93764de8f866688e6e8f6432b5ac83365f08bd655f8b221c7832a1a982926548aae39da40a09e999e66599a284aa14e2ec8eee299876e200819e64c99923608f4647a91ee44691522a38bde3888a2e66290172cf8cfe3b7432b2f5a16e0b296b21c7832a405a2ba66280c682450172f5a16e1c793762bf8e7639ca14e65483e20669f260e799310cac2ca2f58b223ea999e6688bb23bb832a654827a84aa14e1db880206799326648d823d191ea47b91522f78a2e8bf99890cacfaa668999e3bb8bb20b28b22094832a47b90164548bde8ce998a0318a32901609372b812201c807a8fd9f728e2a0917dbc2ca7d9c27a20083332f58331447cf7e2cf8cfe3b88e6e43bd9a23e1999d426c76e3b2cbd684a4aaf2cd8bc629b824a2ab491719896b21c793764de999e3b289163df8f866688bd239b83362f697c255f82ca04aa16e90299320f599520e7909a3b18cde33ba31e3da8dca3769f327d98f227db509b39b8bd23b4911e189901f2dd82f52a2c8da2c0491719896b20cd97c255f933a6658a8a662891628c998e2b1cbca8b049171c796b21a5999e2ec82ca4ce99960318b222f7915245691ee47190ee407a41e8b7909a3308ec624689168478ac62a0829d907ca4e296999266388ce2278911901d98e0a782067dc4a8b5ac957e0cd97c233f8a5e2a2a2de8cee4068b062df0b28eca6678bb25ac8b221c78bde454915a47b91c6407909a1b482ca2f586965ac871e4dd937a65482520a782069068b7644799a23bb8329447ce6e3b4a2de3da509b66786963ea99a23bb832a1b499510cad1ea4268bd60948e663d0a3461db832a64c4a8b29996b20cd97c20b2957e6678bb22c880c20a389562268a8a44791de4558bde8bfe4060be5f732f282f10cac19a0ca4aaf3938aad3b2d99e5ac871e2b58ada2cf998a0319f723e199a28ce8b3e6628b366658eca2b88ade2b58b224dd937a0cd97c255f82ca0c8816a06799928bf88ce2dd8bca3da998e35f889e27ea39a244641b0b282f18ceca2228c8a2e663a33a6645f735ac8b3e6628eca2b88ad61b4871e031937665483365f0957e0b2832285b819a06799320f599920e78a2e7dc81d271364170cd97c1900ccfe3b463ff8af80456f1c19a458c2e21fd8ebb2f58329198d6b21c793764de999a1af9bc61c5999e) (ReplayFast.packedGroup 6 0x2bbcf0a2bb8f6d983c4921d1660b2e58f718fdc2768fd66071f28875980c19a3ae65ff1f7819a0cb63332b78ae28cc64c79318eb597ec52a84a851997dcb7a2dd87e6917a5f31f98f6d97bcdb237c65eb06d8eb9979c17278049ab2ed889e26a65e3397a571977d03a3fc65db3548f31975cd062978955974ce5e3969a896b1cf9a3e39ac5973d826972c3365c965c70cd989179ade6a972a5c67e0850674e65cb13184f213b9d45971c4d61369d7179ae5c67a19cfe1389e69971e5c673e84fa79b65c713384ca7405f9f8079d8a1389f9d970c08223165bf399970596ed0a247da25d96de2aa3d265b32ed8a8d96bcbaa2a365ab2c89781969d7d6968c3365b1659f3e3a591966c4d613b9fa1946e51a0a763bb8ee8bdd965ce5a39795d1964cbaa91b658f227a3958e0ceee8e05a833968e5e6a0658b3968e5e5c36587542833654f60931d3a0921d165835e38336622657f124875195ecbca0be65771288c3142ad0aa48065732c4a56f38c8bba91b501f2e7901d95ae12e959e37a8975067419907d948c8d6291895d1b8c1121b8826a85648af22b824685b650333f86f69408ed62bd8e4a257a52225365633f48d59957cdb23dd655b36c8f71955c6de39da5018eee3ba454655338c8eb1953cb3e33f894d952ccaa0f9654729681dd950c016046653f1f4886d8a6cb0e8a6653b04f8045462c13e46265371f0886d94cc1b6287652f34e858212d652b3bf87aa3d06527030839a11d652301e88c5947c8962e8651b0308955945cc8239465131bb8475943cf86679650b1f3a50736c9931940cfb68ae64ff36b8a0d33eccfa3b564fb227a0ad93dcafe0cc64f30f1804593be31e3da64eb0eb846d939cc723498c31938c2d617aa4df3c2874d936e1962284d0b3428ee1935cbca2e864d31f6a31e3db64cf3408ed5932cc7622f50ff23b8b0126aca8643f89a94cdca864cd8ead44ccef244c64c73f191c9930c25662ea4bf399a4bb40491f54ddc6fa0aa432b4dd832a92dc2362f1830192ccf0a3de64af2358a0d92ac26a0ae64a709982ad668c96a44c599f39a8e1d666cade2bf82ad55fcb9a274537b31f88c14ddd57e3df832a4dd937a6678f9a3e1999a47099a1928c8ce8b7647b2d18d021c48ee155fe47a55f58ab2ea8b0a28c889e62a59970658045663cbca8c0896e662c8c231d89d1654c1a606b8045452c0ae45257c3331a3a955fd57e66299962ea8b0a66799526638a322278bde45491568a98cda5f08a85654cbca0c057c30ca93764de8e326668b4685c87020ac9952471826266898ba5f0649f3ea8e6e3b851c739b91c5926c1060aa6497098a2be850a281924ce6e3da648f2f2a419922c5fe3876487399a3dd920ccfa30c647f3418a5e255847a020a36f32188c5703c26284e557f0ca9c0e042957d457d10e4575c0f0ca999666782327038a5e55f5c0f0ca8b420ab8afa2ea8b0a2578cfe6668f9a38c832a2d082aa0ab86962ba8af22bea36e2548eb22269c0d627c262627647b08c832991dcaf62876473202832589cc89e2eda2728e5646f8b18a8d0cac32a55f646b09282f1919c24a2aa64638f88f25246d15a8f08919917cafe0c9645b09e8e862028689915c07a046645305a8331913c09a046644b1ffa4473c28f6d910ceee3cf643f2bd8ee190ec07a273643739f85f238764332d78f3d90bcc3290ac97a3668a0d5acce5a3bb90123f191f647891ca5ac64273bb8e5a3cf64230b88331905c07204663af3048e5189bc91a89b8a8509cc2728eb63a78dd8f6934ccefe3968f8e3d04a0b34c8a0a26063a31aba3a58bdc976272513b333913a45f599301e88b965cc9722e851d309f91d15accf3e3ab8f2635f8cc23528df50cad972288832a5aca2f66638a3228a998a664810e8e881e58bdc32a65c8a224dd937a905998a28b999207a80de03da2f5907ceee3c964170ca9972288a3bf04381e9855e1562a162f725b8bca8c0a15e27481e20bc8d6a062a2f623063a3067a4158a6c89e8e589a643fd0fe44959735ac83365f0a29a65ca3be66659738a696b22c899720ca999e296a3a26638bb2293999225aa41d62ad8aa8e5641f3408a5e662889e233a3964469126336910243f915627b89a62f78d7e3528f7e37c629b5ac83365f082ca8a6490f2ed889e243a395901c24a39441fb07e83218fdc26e01163e7396a3df3bb8f41826c3220b8881565cd6b265ca0998ebc5ee080639f31f88bd65ce3ae5ac8b220ca99720cd97c22ea999e07a810e662a2c22dd8bca663889e8e5912633690f245589122f788ce3df8f86664a39e66859735ac829a65c63af65c82925ac5c0f4cd8a8565cd6b2703999a65ca3ae5f0a3bf8ef933a66563bf2c8a3bd65cdc0e66696b22c882060cd97c28e299962ea999e3e68e322f799724569952451a2fd871e12687185d58f6c96a27c63cf0b582f58efd99e8edcbaa3e68e322f7a1562a363af0cd96b1703dc0e8e8caae665638b0b28bc60bc635309b8201703d99e))) (q (q (ReplayFast.packedGroup 6 0x2e8689f1f48875a26e6ee14768731c2887d520ce86a1c546f5208a2a28c946d520d48228b9465708cb3a708689722388920428b422546893293a889a23e88e3e98f96534688f5148f8e51864fb289a4f9a22c896224a4fda21c02200c8122a20ca5e045687f9ab9c827a583f67bc654f2238892953687b0cd92eda1dcb4629c889239da87309a8b01a1bc3364c4686b0dd8479a19c7c621d686350e889e512685f528947e22794c525fc18a25f8a11a16cfaa92468572c28bdd918cbba9188a8d716ca46716648335f8cc237c629f2a888c13cdcf8a8a74ceb33aa4813cacf2a2d48f358edcb1e8ed672f04f8d3a9cb68533df887da13c33653965672cba5668e8684b182874d6dadb6a6ed4d9f36a8d9e30c684726fa1b5a10c58602f683f64098fe38c9905a0ec7629af68370cd9511a0cd5ee1e795d14f3d3ce4f48c31a0bc6121d3682b61083365d0681312b84b2005a811a09d7a20cd968d6e4db9264968230d7835a1d567233878c31453c0969c843470d1914da07c0a2045681b30384b5a05e63e33356570cf9655a04cbfe0e5680f0cf96596e6c66a6deccaa0f65b736e69b7a6e084ee6dc5b9ba039b9a13e9ba1a03c4f21419bb5a02cf9667a680731b8462a00c0760e567d3115a7d19ffcfe240f673f133a73d6dadb6a1069ba142dccb20f85093017a1e9178d0b642485e19fec76e21a67f71f488699fccc5a9fbc06204ca7eb97783719f9ccaa0f867e3028809a16a64f3125a4f19f7d83a227982d9f6d5461de95ed6e1db8661167d71eb9a5d9f4ccaa02883e19f3cd1e12367cb5fd83365ba67c732c83d99f0c0ae0f567bf3458d5968acf8668a5bab6e89bb60fb9ba99ecccaa9ec5bf302883dd6efc0a20f55bbb32a83dd6e4cf863e3991d032c08e0325b8f3e199211cad03a0d9456b1ca9b8e15485696e3db8e6ee472b6e49bf21539bbd1c9c7261ca67bb2c69ad19edc7961e2877e5fe65df97781519ecc3de00c8c319d4cff605443d30f4868d6ebc7ba1e898156e9c0929e15b871e79a9915ac52e15c856a6e1a7526e95b8f14b85561529b8e9d49bad9ebccb20f767ab19283a19e9c90a33467a3348848d9e7cc8e334679b025856e9e1679728aa3b99e4c6ee11b678f1bb8869870c00a870678b1b382b99e1cc9a0e9678304e90659dfc0ae1a4677b1bb84799ddc13e47a67733b88eda337a2ed9dbccd245090599dac09a06f676728a95599d8d5160cd94e15e7d79e0cd96899d7c2320bb675b32ca1490d9c0620d967572e18b6a0be67532f38bd604f8acb02b81cd194cb463b8464f1948aca193674f2cf8b46048674b04f857e12d674701988a286581559d0c056849618b314a73a8628d59990cc8e990673f04d9065990cc46990a73b018a1259cde1b622f807a11e673324ca1b5419cd2214f85ca419848d9c9c0969c9672f16384b59cac5ca87281599c9cc929c8c546172a1c387083a52f8cbe22fb8d599c7c13614c848d9c6c7de98067173608f459c4c8ce28b89f19c3c3360ce97390a8c09e0a8a6d59c2cda62388a0d8f9cf828f9670724f8c6a01e88c126acb0e26a67032c68a2e2f766ff2c6a6fb2ec8bdd9bdd1fa47f910e8be89ee2ae8bdd9bcdd727a1850e80566ef14a84b19bac07a31a893e22f5c2308d8aa9108c4227a99e621029c21108e6ea0fc842271066eb72983f67c766e7146871d9abe6ae107840610d9c119abe6ae10a83fa70b66af9ab9c159b8dea21419d8d79dde9e1419d89135c4d67ed9eb2131a011135c4d613284ee79d44d77a584d67e466df7449eb276c84f28045d139b79d7e13b9d119b7c50613e9e959b6cdae2988e019b5c07204866d318fa6cf07f860179be6ce79b9d461379d0179bc4ea79b66cf76d9eb61369fb979ee6ce138850679e66cf75684d674566cb0fe84067a15f877e19e8a135a0059b1c3fa1019e899b0c5820f666bf53c833654966bb7ab9dae13ca00d79bc50e79b66b7160a6b1891e2463ad66b334e84b1039c0e601166af1049e55452ccb245265bf3cea58a96f66ab3dc8f763a0a31d948cd069486337396a3359a9cbae2f766a31f9a3d59a7cbae28c8bdd06cc1b29a6c1aa01166973808a0637c66932f18aa59a3cdae2938dfd8e2c2d60be62f30cb8b9a2be8a1d091e6268e28eca0b28eba09182768bc668b2dd8b7a1d466872978d0625766830ed8cbd99fca5e86d637b3e08eee3aca37a3cf667b2be8276284a67725f804599ccfb299bc7e621d43032f182460c063d7989a3d599ae15e8d663d78f58d37989832e3ae827634d66678dd8f75998c1860648045997c2d20b3a65b03d80de01142ef0bb8b7a0c066573bc8f2d994c2ca0bb664f29581e936ecf6e36e8f71992ca4636b8dfd991c19e0786643334a63f450904198ec19a06091e998dcefe8ee66330b88eb998bcae22be895998aca5e61565d7043a5d5967ce5a96766270b6826e0c966233e19791987ca5e07a63530b6a351986c26e8d261c7311a1c5985ccd2033a6133f89185) (ReplayFast.packedGroup 6 0x9282060cd8b1e2eb8e5ea93a47e1ee98ba3bb91f28ee8cda2888a3228a98965d497724b592da065c8d625f8196011647f3978206261978a62aa5725d786961aa96a2043a47d2d9c2060cd8b1e2eb8b6609295068ed989628aa64a446920a4849502a85aa1b3eca3a52d9c2060cd8b1e2eb8256397824aa868b661ee98ba3bb91f247fa3ba336902a2889896078971e05a82c60c56a1b0cd8b1e0958e5e3ec887621f876e1f886961bba572a86971e19782c6429a2fa40aa6a60c58a2205a81e1942cfb29426527330a525a77cfb221f699f0bb8336a77970a0cdaa722c78bae081aa4e5c38eee0929702625830b263911a0c2a99da9cc2065bc82c63bc898e0929701263cb1e2eb898da77c2eea7ba9dda98ca2228c8a2aa986a6fa5f8eb1a77c336a7786c62c7aa3a0819796396824a2ebaa3a5e5a7f621a97265e196ea1db82c63bfa52a8eeaa6b47c8cda035aa67262a395a98d75a5de819706580e207969df1b183362c78bae081824a0888242a758b663968eee21a876ea77a3ba47c8a2228a8cda62595064b592daa97d772a96c1e2062c18a6654b672c78bae5ca978a0b18ef2263ca668ed9896a2d898e89a8b65a95c52aa94cdea0786a4f3ecaa29a92ca4e2856a472f1a99b867a999a90cc7239446571ab8e5e45190a284b865638885da18d63a736ba3a579fdfc67e884ee79f6a3f2f18ba1879cbce235a1e5a8ec7da3ec8875a8dc7621209fa5a8cc3ba0116a2f04f85b1a8ac7ce21d6a2730086012adcbc62ad664b28c94f98e9c3429928b9625e8cf28e96a231f39931946c89a2a0a519a87d7268979795a86d6960e796e1a81e3d22a1aa065a76a178a9a6be897a835a84c69621f6a0f2c78fb21f3993236baa0e9a98a2a5406a0f397915a4518eb21a598b5a82c2924486a07226a5d5a80c8da32f69ff3ec9681a7ec76e8f969f71eaa3b9a74cef2a7466db9b68df1a7cc2ce09c69ef1b1a341a7ace2285569e738ca155a78cfb21f38871a77cf428f983363bf9725a76c7ae8cd69d71f698b593cc5b293c85ada74c76297669cf28a9631a72c2d617a98a20bf641f38c8d5290769c7548833653b694b291a949a70e49686169bf067a139a6eceee8ee69b72d09549a6cc10a8d7c2328d769af31da5c1a6ac8d625f69a7028811d264e2763368bbe2c48e322a18992035615728c889e8558bdda68e92695c699f8a9a3e58cee33a8c149932648f258cecb328ce699b86d8ab5a65c35218b699328881e9a12c2d61f1a84a21a698fa49a395a62c4821cc69871eba635a60c2368e79c3e0ab690fa5d88b9698c7861de9a619ede7b6a439829894c7ea894697f1a18f25339cce633da31da5ec232a4d657f0b5a57da5dc2420bb69732248a722c0696f0b482f985ae16a11e639f7088b3a8e7a931a5ac5f6a5a5cef7628a8273b696b09782018fccade8fc69670d783561a36963802a01ea57ca8279060038008842214a021800e002211a081a36e8da2108836214a005a36e8da7fa884681a68db20e882e7f968ab042a8daa2a690f1dea90da56c95e254a95731a88c5a54c7fa36ca4b1a53c33a54e40d72998bb643840d30348002035678b09aa789a52cdb692b69478a98f9144cc2c644c68b72c4a8b5a50c6fa92653034c09306011532b4ca932e011693f09980ea0ab693b0b5a295a4dc1124dd693308da199a4bc2321be82b1a48c77e1d7a92184cc7f684c692b8eda92708182ed91acbc60b5a469a48ce5a2ed8e32898691f2ef889e28263e38f88a85a46c27a2008ec9a45e2a644b8b563d0658f2eda58d09dc27607d8045a44c37611c690f1dc877e604690b0ce94dda41c19203781d59ecc3569ec618b143a1899c9c4069c9637b396a379967cb1e96741432dc814189ccb0e89c490f2c3890d477cc6247751c33ea91c1a1ac6eea1a5baf1e29bad9c7c4ce9c768ff09b83212bbc7fe2bb65ab2c7a5a98e8cb2e8e863632f2a3613e4cf92a3f68eb2f4a8e9a15cbaaa15629f31fa29d3cdceee3cd66c332ca6c1938cbca8bd64731fca4e1469c27a91c43432f491a501bc34201b51770199175276c5822766903098a349a3fcefe1df8f4199dc5fa43b4f433968f41286ca1a28588e699d62c73a08e7a8c7a27e3dc61e729ba1e5282ce328b18a8527bca2e23389ed050c14228251db39691da88f50f725a90f5a3ec63e18b8e1a39468f70b88321919c88e2f1a465a3cc96a9c468efa3b8fa23e69451a3bd45a3e994c9a3aca722248b4639b8b01a39e07a76589a281b66030b2a601a38c2ca9c652fb0cd92f9a37cfb621f68db3058c069ab8d0da35c88e2258bca29689c9448cb0a2ee8e323e691222a360bf82fa0e22689dbda34c2d61f3a4dda33c23285c68cb47ca8c789d8f25708cbc670868c39d792dda2fc70e39b8fae19468bb3c58ba1a2dce3291868b33bf8eee50868af29589c9a1fc33648466af297a895459e6aea1f9166798841a71068ab22388922d0895998be62e85668a70d89e6e1429e79a28c73a)) (q (ReplayFast.packedGroup 6 0xcea46a5ce8e3291c82ee5d182063bb830a96c41db0ce855a0cd898e2958306076a8ca0bb820609090263bc92ae2f2a57a2e697724b6a57a2e18b921a58e924b5a84a85780dea41886a21fa64e07588263d58b4a02ca20d4abcef25bf97621aa9122a2d96921d88d4aa6696b9409d2ae5c792b25bc971a8ed86aa95e8a225a2aa9a85741db0ce855a0cd898e29586969fda8ca0bb820609081da3bc90262f2a57aad88b9a0b484ae4ba97738eda8b6288a2494bacef20b196e25b087a61d884827ea87321f6a2864ba9789409d6de5d887a6625911a8a9a3e6ad141db4ab971e4ac971a8ed8bca95e8a222e682d285789ca27491d23528c76a2d88c23bb80e25ca81da1f68e869df455b0ce8336156ab1a91a90265cc9762a7bab49409c55a0cd833a0c1816e2efa46a2c7973a38ca1565cbaa6e91c97463c9ce5a3bbab4d156c33a0cd898e295a8ca2c78bb2ad0ab5e2f2a57a0bb8b9a081855a38ca3b696498962888e5e89a89d25bc91e23528ef23c9455b95e82d22e682c22f2855a2ec971e4b692d65c0a15e40986ee037a9065dc81d6a1a83768598469409d696409ab565d457731bba906a8d50271e7825633197c2a9991ba472978a409a2fa0c5a70205aaa4a5dc6b4bad496fdad0cbb20ce83362638a56a3286c60bba7f6081ab4a2f2a57a2e682d2ad8aa3638ca3b66258a2289a89d24788d4a3c98ef2ad06b6395eab372e6ab61a8dd6e25c7aa365b04a575c497323bc8b1e2f2a8ca5ce8a56ad987620bb832a081ab36288a3b5ad9e9264486b6335ca361a8dc4aea8d6b5f5bfab525d86a6f38c8bbe5bd8e5e95c8a0a90482062658a2a8f3aa6e5cd8b723bb83425d16b5b2f2a57a156a15ead5c0e29936b53397a9a1ad3ca0a9048996a9b6b4b5d88e32967ab47a75976dad0d71e38ca59ea759729295d7125cc973a3bc8bca2958e320bb82069188d4a55fa579263c336a32833a0c1816e5c4973a0b18ef2a49898da47c1e207a81860268045954cb129544b272c9a91d5f0cb265f06b3f29681e9acece32aae6b370bba9760be824a2e689d22728d76230696b590961a22796290b9c2e6a5a598b66289c9accc0fe08e82a9acbce328ba59ef2f2a9391e3c78e67b6b2b29681e1ac9c49e1d56b2302b81b9928ca2692864a708198972ee989522ce2922ce823670882d20b388b201180f29296b1f29689cdac6c2d695e6b1735c89d1ac4cbb2904cb1e9046acf36caacdac3ca5e38055df28a95dd8f6ca2a8f66b0b373a4b1ac1dc228e7823601e82a99f5c7ba9f56b0369986aa63c65232c48bb62a14113044a521abfce8a2a26afb3a187f292c6af731d88b5a4fcb4208d88aea4f9c22223aaf5a56c8d6292a959abde15e8a465db2ef87669766af32efa2e9abbc96643853372c49335abacfca3fc6ae7233890dab8c3ae11c6adb36d8a158f8e1b6ab688bd260cd422604f2b8f88f29941c7fa9416adf2b0a2ddab6cc7614762531b283ae8946ad735fa4adab4cfee3f66acf3a188063de6acb3a188069576ac73a18f69ab0cd0637d6abf1319ebd6a6ceee3bc9a9985ee17a0af6abb39786a23ac40d725a80d5a74cbbea746ab70d180924116ab318f8c72a3e6aaf38c8f2daaac9962a16aa747aa9faaa8c2d22e86a9f4439125a92cdaea926a9b03781e9aa5c3e62388cb22874e8f3058c263a3a971a2ecc263078896a2e6a9311aa16611e49532568de6254646f2c4a46daa3ca1e3778a11264c2c63bc8991aa2c09a06e6a871f8a55daa0c10a9876a7f24c892e85a636f021a36da9ecd2e12f6a7722e88b686d807a31a8479a9ccdd23da6a673968efe1eba37da98c2ce1806a33161a129a87c37618f66d39b48631a85cc6211e6a0f092a19d8cecbc6092a339a81c3d60f680b688a69fb05284bda6acd2e12e699f0d4835a146684ba1286be1ab98e1a66c37614a58972c49895a45cef2a2d68cb09282eda12d6961aa9701a0ccade2b886896f2cae22b7868ea59aa3161ece163c5586fa0c87ae1ee95b9613c09a0454efb3bb8ef95c9cef23bb98ed4bace5a47ca5294b9e68a8f352e32f18622a6651373a18f753bee8ca8f94ef725a8a2a360a6f63d248df237895d065ca2228c8a2a06548d38ee91f6288a32e2344e3734b84b1325c6c621a4b67a7e8869065d84e065986d2d8ca2228a819661e48d36f281e905bc2eea6783362d9913654382060cd8b1e2eb8256397aa4e4ba92e25e587ba0928222090978662a975a29792e62f7a3ba45491564568b623ba8efa3bd90268a9a9163369146a1283163d2aa065ba816e3258d8238d88d14b9d2e64bb8a2aa98977aa6a804544dc2eea678b6608183362c78256397aa0e5e5aa1629987ba2eb9726a8782c63bf91f247fa3ba44d8cdaa996a170929785a83c24a0818fb221d887e1db87e21a586ee5a792ee4b997865ba839e62a865e5d690a68e9a2fa5dea47f28aa6a52d9c2060cd8b1e2eb8b66092a47ea83951262e91f25418cda6256a0fa838e32541647f0908222) (ReplayFast.packedGroup 6 0x9980ea8566c330cf950593de4f63de6c2f35a8c31b0ace4a3188ed5668ca2a9a999a24546c2717190823f2a799b08c4b61f184b9b07ce6e3dd6c1b15f8caa8526c1731a88c1b04c92e22d6c0f2b88672b016aff09a8b42abf50db25290d9b02cd722736c073b983e202d8b01b00c93e6335a23b008fa23e69a21b00da523e99a25826e09a2086bff32683ee4536bfb3e6ab11afdcfa68916bf300980160476bef145a805afacf9a3e39795af9cf8e3e69651af8c026005811579ec2a60bb5cfb79b9e7a14484e673e6bdf8029eaa0fb9f2d9ffc6769f465eb016a7fe033592300980160f784960e5591b41690720e9800a12359132e78331633cc6a34357271f7a5e94d5e75e5a6935a4d5833e0cd8b2264097aa55998a60b2a8e263998ceaf7991e2eca97695ea3d69a899121db87ca6489726399a3ba3bd8a229919919af7cf7e9d7969a0cf99020cd97aa6478f8699b99218daccda8da6bdb0b68321083c1f20835f030fd841a7c06bd7a4294f5af4dcca241a0c1af3d88e3e198899ffe7fe01b62472c7a245af2c13e12f6bc711e846e02883e5911c7fe0b8a44664c8afe9cb8331af0c13e12b636b8daa58daefc2c6095879e0c56bbb2f2896e28fab15aedc08e7dac04e0335cff15085527da450b1429cfda8bc4b2a8b84b9aecc2e23c2a3129cb87519eac3fe9ea6baf34f84b9aeacbd60b2a51dae9e07a191a061ae8c22e0bb49f7440a2a627d46db1b698ad697e2a64408d826978f3dae7cd2e34a8751239ca0e28588e606e6b9b2d18ed9ad2c41e9ce415b04c81599bcc09615183a57a6c0a211181217a0de827a984067965d170b28eb9142c50a74584ee13c9db5745c50a76085069bc450b142850e13d9d7173fdd167a69cfe144a6f17a6c4fead25d177a69d1613e9eb543fe22a43f6b97399865dae4cd3e12c59a32eb99a1ae3ce663e5a3b95a2ce5e1aa9689ae2ce863de49f727e89f62b0a431ae1d6823a184be34f8f69ae0cafa0c86b7b3188d0d434c6da43463673ecab792d6cb5a0c549ff3d2a36627f6b7f3c28f69ad9c9062286b071cd91e99edce6e3eaa479945cd4212d5abb94586356a3da8e1eb877a6be5a8f6a387966ae5b076c18f963e89b616c1db023e19b056d9eb663e18fa26b75b0f6c38fa26d952af4aba7b5050cb9a05051df2cf91dd8fac7e28fa65af2c2a5ada7ecb0aac1648b39fa489963cb0e96368ff0b6a8fd87ccd42a7e61ef19e857a1cda1ee87c84bd940cb3e940666b0c0a66999ec26e99e626f2c3a26d934ce869346a8739b8faeaa16b7b1f8a3ea36ca55e3c18dfa35aa37591de4763dd6b773c89c8990fcada90f6b731d387561618821adbcdee37889cdadacd7229489d1ad9dada3e59b396d9db0a3e59b6592cc7fa92c6b5f36ca859ad2c5027406adf3e197416c3db0e3e19b09956c6a646b63eb3eca5598c2e2ba2cfa3e938ecb368c24bf738a8e3a2fd62e33eda2e1697ca2aab74cf333cab491e9c7a66976b571efa3e5ad3e57e0ca6b4b3388c31947ca729476b471389fa13cccbb23cc6517945862da9ccdeaa9c6b432eca23da65c35ea656b3325b8a15ac1cbaa2a16a9b25b8a3e2746227129a225a9bccd222890d645f6a674748691a92d1529a969f3088a9f18cec6c68ce4d772f28d7614a8c862756a3719882fd28ec96e28ea4ad949e526197632730c8f128c969833a187da3dd64ff25b8a3e93f6933293a4fda12c8d685a68233388955637c6be1ab98dd9e2d15e9c063638d891f19dfc6faacc65b32388b01445d1160c54ef72eb8ef508dc2360aa65934578bdd931d0ee89f637f442a3c224462c78b18f6d8d8e2861cc62cf28c9a158b2cc7623162b30cd972d8a7c2d6a08626b081829d85ee17a05184b5883c586146599725f99962845ba72e699891e3c0828a747871e1878d663d0be4164a43396a37d0b9ca42663421f08782e5698c1d607a816a28889f14abc79669850271009ba5246c35e0d6874505bc33a05b891a69a90266c08b1229983365d092ae6b6a20e641a24b08ca941883ce5e09597c21aa8cc646ea4c662c88ca233968a6bd9a2685ac1a236d91a14abc3360ce816eaa09741246c3360ce816e5d090266c0a16a6b68baa2c4945651682321b3a9424ab82aa6419aea0308cc628c889e2468bdd85ac10a2d0a789409c3360ce816e5d08b3a515945a2f188b2a4ca93ea609aea3889adaac1826a2eb8a321a5902669a577335c8529244c8ce28989115cec0ae0f8568b09587b28b2533731d8c722a952eb3db8f6a36c88114b5c3365cc52af8b39f713abd1f64518ead45bca2e6cf416f9d7816d409ce5e9044a578f9a2b262546632f28b9a198a15d156cb9a8d8430b2e682f9076e2fa9c0416f0ce855a1a58336076ab1a91a8b1e05b97325d88bb2a7b8a6638c96fe39786aa5a4886aa93898e1db976e5d28eee930a3ba23d88fa4cd416f0c1816e2ef81da91a8b1eac6833615686960ce973a38ca1565cb830a45b968e263c10e341a16a975430b)))) (q (q (q (ReplayFast.packedGroup 6 0xcaa94eb108f7e39b99e28ae99b64e6939e3b5ab9a442843e34096ca36b8db21c786b2674994616f9ff1b10ec62b11832aa5399e24e6939eb108ec24715ff328b9ff1b10ec62b11832aa538f7e39b99e2194ac41b1ac33e5b156330169631934cd9635147db1f69136368a4d1b19c7e621e6c633e8ac49b17cb363b86c5b37f8a5a35e6c572e7ac532dd82f9b13df1e1079eddb12c32ab11d9e2a14455f7b89e021579f81678d9e21bd832a3e899e21c0ac430cf96c9b0fc39e1e69ed61c89f297c2c39e7c26c3b4a683364bd6c3319aa7c5ad9c3365f46ad702088b9a62c33e0ca666f0cd96a9943c7de091645f1f9a3ea04a8b9e91759e3a628f7e678aad699ba50e5f66ad73e68f7e678a66e5f5a50f0cd86f294365f30cb8eba2bf8b9e97c6a1f0f6a7c20f58c160048d357c2c79a7c264af291a4ad943d6ca3e696c5406d01a0a759e36788f9a3e399e9678e50e678698b0ca8fa2a53cfa6678680b3e8a809a4fca2e28a99a5a3dc8f2abda4f99dbc08e24180ce9848cd585fc55e025a17e05d900641548e723981c53f3e76e0d143ab0248c9210483a9355cfce35567eb3248fbd9dfc07a93267136b9a69b3e89b51982caf63b46527092aa4591dc99a58364333068d798fbca8201a821307c8e0a084630b041a3098f0c2ca8a463ab9d7833e5db4d0b2cf8e761b98d09865e19696363a33ed88797dbc19a7db63838848d0d8c2cb468c25a63233896a698630b1c482b98adcb4639b8faa10f8ed12d3cf8e2c78a2e2d3a712440910e45491fa2f78b523d04b4f2c78e5a2d78b4e8ee62a32c7a24189be13a2f5803200f8e8ea4681c1890ce32396a381866e7023609152440a2a690c89ed865d11a440a4a17f3e60a91d4e3b3938e3903fc0fe0ad5e8b1409cbd71dcf961e48ef5718c24a8665a072cf8ee15fee9768f557e72cfa3ed15dcbae28a85755f8cbca0b2a4960bc48b322ca93e8e756471ea8d823bf8f4d257cb3e25756432f2830a275563f0d783561a05633310ab651d4c2e23c287fe1d44fbf3ef83a5588dfce2419c61585c80e06d8f7a2e58b9e2878afa0cc55ff2ee8e328ad55e33e1964d571cf8658255ab02b857e0f551cf2278b0e2ed8bde62a915a081a3c2473558f2458d2e88784b9558ea1a5f353771bfa4cd1e0c80e88b477b08c93751ddc77a1e097fa1dd97e11e0c7721e097e5552e19605854832f494814c3c2ca4c4930e857478709991ed1dec77a1e1553b04c850e314a7e9541c3560d685a94b9da065fa879e67c527309a8262204526f5a0ab929ac8f69480c6120bb5113227a26d366cd9a92b510b376843d433cc52143a739432c262a3d4863440a2a68b78ac23cf436309a86890c9e75e218836257f950649c926e0cd953a1f282ee09dc2e20c99d1609082760be813e9a2502f0d895fe1bd88629d79506432902e21cc7ca21c50cb0d88fb657f50c709092e542cc7e221d505f1f788751adc7aa1ad90b294a486321896460d895fe3eca75e541833699b9539218c8623e19641218d5e221895c689791f6428914639987a20d895fe41786961bb86f21bd9562541963e96aa3aa0948336956865e54e95aa10483fa10187de7a29c767458076613505f0d895fe41795aa430953a0cda75e54150c31f78869417d5e221895c689791f6428a32e4518e661e8836257fa75e54182522c8a55a558887e3ed963e19586ae8e88206949829d218c36257fa75e218950540bc33654e48630cd98a654e46b73bc8762a624577360896a9bda7150d8d64243095e20d8902e5918bb23e8833a54e827a1d7905e56a879249c926e0cf950684e90c658f8f9239691fe480a2628be90ce388a9f208c86ce55282aa15d8b42026886258586b69c0956258ca77e9a650c759090c2578836240b96462ec8fa20ce953a09ea13a0cf95061d7905e56a87923bb927249b8e761baa172447822e086809a01181aa58ca71647c91fe89da2fa8c2a70258550c340b9646a53833e5e6aad6541505fa5396420cf9506098a91a84c8362578502f0ce953a59082ca4698362578a23ab0c4b5b4429112404902e2d64b0739da2a1176c0ba0f7443f46a8f02a1643630d88bb23e895c61dc875e3bc871a20aa94e0cf9506098a22e08c82b2890a13a2b68b062d0963e58586a239791b6388843e56a881615d8862432a2fa2f7a70228c963293f962115dc5be16e9562a87958d10fc80e06d964658c8a2eae343633bc875e1a595c60cf95061c0963e39791b638886fa558a94e3e8877288b836221885be56a857620396450d8c26208ca22e1dc90c243198b28a99146417a25e5f09646585880e2d095aa0ab85be0e780c2193843e176836218e6ad7590a94e15da9cf098a24308c90771c0a24115de94e0cf9506098a13a05aa22e571878a3e5a48647e90762ec8eee3ce882a58f8fba2c786a2ae38a422888cc2b0e95aa20599eea4e96222dca9ce15d8a325854577a5e956216f839eab58575b0ec59e37f6c371fba22d856c27a3b240eb) (ReplayFast.packedGroup 6 0x65292d21ab996a661931e4cea9a252959875bb8042309993a180994a0cd92d165ad4b25bb8f9a52b594b2238c261bc9c2208c9ab964ee75e4b498a60cd931d5bbd4b264e96ee4c7593b64e941221cc6f63ed887164ecaae5298baa2c286f629c871a3bc96ee4c78bd662982ca4fb993a52da8ba39987a23e18bca8ee8a22953946d64ecfaeb1958d339d98cb2f5827aa5c56ef0cda75e4b456d7288a89651b4b832e38b822c056d32c6a39103ec0fa07a4d9334ba749363cd8e2fb8d915a1db0e3e98f9a6c453bf35ba1e1439cd1e9c7501b946a3953f3cb0e406a58d3acc51e372916538bc6223b44aef233889e25a89128e689f1193e75e64b864e1f794ea19387de1f995b61f787e664e864e56c864e1f795ae19387d61f7876e8f98e5a47d959e45186ae954933a0c94acf2338a66227912e2b390e64439a61193d6d29d787ca1f787e61db8aee4ef864e38b96d65bb8eb238c99853ace3e647d914647ca2762ec8b1e88fa3d23be87625a18d4aa6696a538bc64e2ec87e61f798ca2bb93be2c796d239787ca1db86ae38b9a123bc82ca4cea57a6939a3e8bf8e3228291beac48996a314e2f1ab82522ec8b1e397a3e63bb91f6290a3ba451a32e42886563ac865e0818e2e324829e24284123f3464f1f987de2bb93be5b48e5e9d787ca1db9a5a0b2a57a68e864e28a8a229919a452bbd8ca1f78aeea379a512bbe75e1f782ca2bb98ca21f8f7e63296d221f87de1f998d23999949634c2ca95e98ca1f287de1f9887e65a9a123bb98d165ac7de1f98ef2634994b3ed9a55634cbb21f7876e8ee8fb62889a369918a2a69058cb5b4a75e1f287de1f9876e1bd993a63296e66829a566948b223bfa25e3998bb247fa3ba8be8a2299182ca95e9a4291f9a35632c7de1f986f664e86ee1a596d29d787ca1db8e5e2c7994a63296ea68398d20948efe8978a4247da32e428996a19758cb1a5994a1db87de1f986f664ea2a29d798ca661d33a5b858cb1f787e61bd993a2c786965b48e5e1db994a8f991f63bb8a42428a32e8a8825219782521bb86961f7933a632996b0bb841289a594b2c796d239787de1f986f664e8696696933a69382ee081a56d64ed3be6958f8669453bf3e393bd64de38e8dc56d31f587de1f99a025b48f8667f56d31f787d65b499fa64bc6f6a3756d31f587de9d796d21f99a021db933a67d99fe8a896cb0a48a554efcf9a69653673e0a2414d8d3b628b93bd2bbcb222c2a35a5b8464f68e9a0e5ba8bae3bf99c1183dc1e1009e5d168c6f621f403b1aca75e00e860e168876e1f987de1f2994a4d996a664b8e660b28b223bfa9764e68bb28eea57a288993628a993aa6f819e99e45a3183803a190864e2f5819a6f1a71a97f85a22e482de2b88afeb018c0e32c84ba16b45a30669bc69c685a216c82de8c6464f4d997f9183c03a9d7871e190852e193aa1e2bb99863ec839e5b29ee6989852e183936265a8eba77c82de14e84ae7b5596b0e7852e190819eaf09ed6b0f853e7c29f521808c1265a460f7c49ee67ca852e0b8a6324e68182824860e7d58f227d3ab9e12d8dce7b5853e7d459872bb864e00e87b63ec93a65fe4aef1c7864e190803a14baa1e0e786b27d6879a1ed8aee98199852bbcaee4dc97f95b2c6961a986aa8e896c5193c71e9d7876e1f987ca4d8864e1a986aa5b18fb6a84539301d81214d8c6b25ab9986094a55a42891f69219399193c7e61db871e0e7a75e1ac864e4e696ce09493625b299e619798b246ea5524ce99dd4d8c71e0e7852e1ac86424d886f63ed9f254d8e1420f5464f1f2876e1c7839e14ba75e1ac8642399a25e47d90a2193865e09382528af84ae4d896c61bd93929f0a1394e4c39e7b387227c353631c7839e399876e1aca25e47d90a2197a75e094939a8a8933a5b0403b9d7871e1ac929a09486a667a9392397a30a4d8839e00e876e1f987ca19793a296e936d00ee30a4d8871e0d683560d7803a4dbac3e7c2630b0d683568c2403b00e835e6f182e21f2a09167ac71e9d78fb64a686a60d6835667a839e4d8a30b06687de16859eb0d586b21bd9f25676c46a9528479674c2628c259c32c8a3b9660c33e5ab596b3068dc5651c7b63bd57db47e910e928469f1a786a25b156cb3998e5e67955970fc9ff54e7ce7634086e63b8539b4e6996a9d796ca4e797da0cf98a60ca539f9d783365b2539b9d796ca4e683365f6539b9d796ca4e7939a0cf832a565994667aa9769a859470b2a71a65186b239987b6a7a998289791fe8be933a95e99da670a8563bd8a2299199d1a7ac2ca9c699461acab1a1f2a632670819e3bd99d1473cbaa2c68a32a7a91cdb1dc6fe11d6c730668815b1bc26284c6c63203a601458c1b64585a6324480c26986c4b2029135875c3560d4846d43fe1d643f6c472169fe5b10d58628c9581a53ce723378ee1a13c7d26fc64e7380a4e637f680b094a5591acc6b2a02ac4921ec7de21e5ff31ed87a264b59e30cd96c166de84e54646b3b18ac46)) (q (ReplayFast.packedGroup 6 0xb18e560cda87e4bb92723bc8f9a6688a66a3292d967ae8d6a1f56475318e32536480320093fb395921ea35931a28a932e0bb8206092a3b64c848031808566395a75e99c98a60b28bd61c68a72a2e88022e98bc62f28b1e591864e21a88761a58f7e5208e5a67a93fa52687a29e559eb67a87a24fc8f264fa59eb396a2428ee8a2a522548352094d9591c80268496463e69481591ce5a3e096461ea91f647f91468be99ea15d93e967acb1e91f92ce67aa12d684c8024fe949a53687a23e38575520d3fe4bc94a25318e5e1ab8a2a38cab114fbd49a15d94d94d4c33e484477b042877aa2a4f2f9a9a85652246034fb8f2e4d48e56180948252c9a0d520e6ae2c78fa60cf833a49c929291fa40a454a9464bc529700f80322f5826288ba13a6848e8d45ad482acb46034fb8f2e4d485663959a3e180833e4aa47732cca691180c7721a88e5e2c78fa61c6804230986022238c1600c833e484a5d629792720f887164a5896a2eb8a2a91fa05a8919f1a6f0915245a84061c9a3c568fcf2e4d4856600f80322d0a6ae68382ca098a22e0c8a26e684c80e07054831a1a55151ccb4252053ef15993523cb9a3e9ab927949ce8d64b34f2f4d4856639593ee3cb94762c792724c5947251f8f9247fa2fa91f96d7519a8d649654731599476223947a2ec833e90292c249693e6708a8d639786a251c96d638ca41149cc16e4964f2f49c8e564fb8b1a91f9152440a8f205a93521599a123cb99867039a3f0cf92dd3cbcb1a91f9152440a8f205a915689d8bae68fa13a7038ae29199a463bc875e3cb8e320cf92d9691c33e4bb5a430cf92f168fcb1a91f9152440a8f205a8bae0cf833a4a49a3e8558e324cb5a3f2239c22703816e4c85a1349c8e564fb93521598b1a91f915689d8bae4a08ef21d78f2e49e8e224a0888e38c99f72ad832549cce564fb935215999f64988e5615993524fb99f6684803e00c81c24d4871a0cf9a0e74592120b292720c85a1339585664d493ee67d9a120cf9a0e1e09211684c71a3078bca3098f16aea9a0f0ce921d680dfc680884d283959f728b99f6a35949967fc33a4c659f73bc875e2eca6fe455a2763cba8d667ace22223949238c948a2adc24a2ad59c3296ac09661c33a4c953ef159a8ed4d4d25215994523959352a2393ee66199ea67053ef28a93ed67acbae2b19439670d4525188e5a3bfa88e2c7a3ba1e887aa67d535315999ea39594524d49312a3b816d4d4d35250ba8aa4ae942e514a8ee670944a67ecb3291959c3a35a40a50e93e228a99c14d4d3525148a2e516a8ee9bf915a45197c290293e167ad25267aa24a4ae59f74f89f6e4ec59eb4948566a35943a2eb888e975942e5148b2ea32944a516a8eea7959c3a15915a451a2fe516598705b9311652c80a888827a644530f3eaaac927ccb0a855456764b930e1599252518a8d6159a75e4aea86e1598e56504942e39ba75e4ae871a307803e305803290282ca3ea812a4ec84be0f9943a2238aae27c94494c7c88e2258bcaa2b530f9d785663958efe64b92ba4948b2265293124c793e239987a200880324c3a57a50e941251b8bae8ee8f86516596b3b2ac7284e531f2f5827a634931e2cf944a50b9f6e4ec8d82a3594ae50e594b9d7856664b83364ae593b3ed86f621e54b71b787d28e854a7a3593e9510e8a673e53efa359439200cefe3bc94d9159e75e159833e0ce9291159c33e39594b620098ca4bb8bb26328e6e1c6888e307803e2ab92da4fb91524408faa04a94a64a884be4b09212a3592ce928a8f222785667f553ef9c0a8564b08a22953480352d833e1c68e563078c265108ef22ec8f16a7392f21df82caaea8bc62f292da4b38b0a28a896a15da47eae3a3ba4a891524aa8ac220091024fb544352d8bd60cf94da4bba8764fea25e47fa2fa510888ea159c2252f54b73e8833e52d92ee632c262a3a54b73e58bd60cf882a1c692f2a1d826288ba13a205819a4a354b309e803e00ca91a070a13927cc96a2338a2622794ae35fa85a2dda36a44189f2159856e7b654af2278b16865a4a20a3a37d529c88e2248b3e33fa54e8ae895a1bfa885510ce5628b8a229539479504ca5e95353ef27c827a91452d3094a4be89751b739b8faa04a4e5746d92d2395833e510531f2cd8e76a5c526b0b5881946dd4b249a94ae64e888e70894a62c28e565108e320ce931e88b876e46d94b6890884257f51b739594420ce931e1ffa40a50493ee1d78ef239786a246d526b395944249a94b6a3a8262652526b52c8b46395944249a93ee39d98ca652526b3bb888e70894a62ea8b0a3959442225878aae38a2249aa21a5b5594b0ce931d64ece565108fa252c56ef2f582e29474e5752c96ee52b8f9a64e994a1a5996a5298e320bb8206967a57252d8e561f38f0a3ec8f6d3c9ce322ec8f9a2c78f2565ad93a2239c2291992d22b883368d2931d652d93a91aa9265bb94ae529993aa7894b69fe8a5564ed4b25bb94ae64e93ee39780423098602) (ReplayFast.packedGroup 6 0x3ba8aba2d48ac22b393ce1e493eea3592812b0c30e3968c263a48c063948e562b08b5e2b393c12d7dc762d5d48aa3583252b0c6020c38e322b0833e2d5a93a4a84b571fda602b1b92112d4c30e2ae8c263a48c0639488723ee8602512945a38c8ac24ec87f698092512aec9fa21c94625318aba8eaa8d64a34abb536830e3958a2a8ed82068f349fb21c8bca2ae830e3958e5a2d489fa5169c762b393d127ec602395830e2c78b5291f91528a989fa2b8909a8f94b53309830e3a48c0639488723ee8bca180949a50e948a38c8ac24ee8acf1fda60288b93512b0ce563078c1614b8d82371a12127ec8722f289fa2aed4625288602395830e2c7a47e4569146591aaba5e693fd27ecbca2e98b7621c86020c38b1e3958e5a27e943a512945a28aa47e3bb9152455a3ba697a2761db93b2907ab4d27ec30e3968ba62dd86022c78e5627e94be5228eee28aa47e71da3ba45593c21dba27695fa5da4e349fb0c3979a2f58e923a382620cf92ee4aa92ce1a88f2521cc2e2180888e22487fe3c296ee2e9a34e3ae8ae22bf816a912a31235f8dde375894e4d6830e2c7887251ba591200c8028c44873395946e62689fa2339465180c30e3a485663df8fa61809406a23886391288032bfa34d180c30e3e685665088f7e98145374fe830f20086020c3886214d8872506833ea7392f121cc53650688725184537159802200c942663292b22ae94061f98faeb0798b697ca63a1b7870a066914a4d293ae504940a04885352aed8ca21ec33e4ac4863395880252e86020c38aba1598ac2218887a36093ae066833e70392b121ecace28a8bae25aa6f62af8f4a71d878a4eb9f6e4f6486339585662b38a2a501887aa2c886121ecbd629c8c1635f8d824eb864e3ed819a97f887a16c8afe1c2ac0d2b3cf865084ac33ce880252e86020c38aba3958ac23dfa60651d4ac32d78e662d48ac228a8bae4048b220948bde8ee91522d5912e2339bc62b350132d48ac243e8b1a2338a2a2eb8bde8ee91524568b56440a8f2404816a09390ca90887f64a850fb43aac6e50492c143ad2a29ab93b52d7cac25e69bc64ea4b531db8ac228a8bae6f1a6328b692a205a8b222f79152440a8f22b3d4124ed4ac328a8bae36088623bb8abe3bda19a1db87b698c816a27d915251ea47e2cf8b22634a2da4aa4abf28a8bae2af8ac22f7915e8b74abb1598e565038b525e69bc64fa941a4ee94a236087b63998b5e2b38f4a47e91fe443a2fa2f78aba2c889fa4b3816a4324b5f3df8f9698194392d4d41251b4acf2d48bb24fb49a71f18869244c3364b6430f18094ba2008566395941251b89a62d7830e4c6930a3cf933236092fe5049316008804200f803224493022b393122dacfb6a194acf3998b1a2eb8f961e2a3ba3bb932d244d4124c5888e43e93120cf8f964a486ea70891ce4c8430f395856620094ba180941251b89a62d7888e0cd833a2b39aba2c6921e0c390fa4ae82d6a1d9c224478b6a512a862030a36a43a891143ecfb61b7a5350c3c3363cf9a6250483366ae8ace360830d2b3e75e4b3430f2c688ce0cd8ace3ed94926959152440a8f20c390faa1993a943ee2a6399a28e2d5912d2b3cb1a0ce833622392ba4f89c220958e662b394492d7d4126948f3e43e83366988b5e6aee75e4b05a639d792f12d7c3365249a5645491028a989f627b83122d78f45695cb1a9a9a6fe52654933e1a75e4bb50fb504931a4c593322eba4a244091529c08f864cb49a750485663958d7e69489a64c693162eba4a244091529c094923df8c1e3059a55269c9a60ce9a6250e49a75048bae395896a35f946e22383360ce9a6250b92ba2c6a4a27089106440944aa1890fa3369152269a9fa2f78f1a5165a633078c163ed9a57896a8663715a534c28336487e75e4ac460352e86022004f3f39b8faaadf48632eb896a9bd88623cf91522af8bdd40bcb3e256460318085664919262694a25a4a38fb63958a2a223921ea1f92827088f863bba86640ba85648d9a5e4545a534949a0e180c566180924552ec802a359282a359a5652e9a0e49454bba359a564879a52395a25a4a394ba48fa87e1f0826a2c154bb3e18bb262e91fe8bea70252e9259695da52a35860300f8032180803e00c935249487ca98c993a0705a53a35856649154bb294a54d524d32e3e8931151dd4763e58fa253654775168f86518541b39b8faa9124803200a8d649e535b3c28bd22258a720b5a4d5200e75e5248e56159941a200935a51d53f72a09e4d4d6ce5628a92de49e85665068c1e30580320cd833e4c994521f298a66f193f64f283e69e3935a0e7aa4e2978dc67d29cfe7bb4803200a46a52e48035329492a4998aa8658f7ea3b8f8635faa225344603432ac6e070456720086021598e56694932649e98a64fd94ca3bca8d6a3894924f2879a99c94d23e18575694c8021598336a305a4f2238fb21f998b697da3322a986262aa5a3f3968b1e3bf8f8ea7d5a1318782ed200cb1e9d78802))) (q (q (ReplayFast.packedGroup 6 0x10c8a355acc66a164a7c15a1c4466fc43a30ff864632683a1585c3fe19183a141ccd225658c8e41c90be361559714fa7a154ec53e348a18212350df4378ffa0595507413902552ecc929bc54b301ea2c9529cc460fe8c9233454a303394930028151409c54a40953eb4fa9b0d520c7fe3ee546f02380cd519cc6690154272e48b6e0be4a373a88ccd1d2c8a21d28a35508cfee0554d8b326a79a6638d89506c9ea503e79a501d05640181794ffc902266955a341960d134d3fe501940e13f84d2751540f75684ca76d54074ff850213384fa7ee53ff4ff940674e84e675c540714484ea7e053ff7609f96138a0154feca6ea8f53eb3a493e94fbc03200f81b94facf8e5a153db3e89b354f5cbca6624f672bd8f6628353d33a08e7a4ef53cf240a4754f2c13e06e53b776793b676853c3204aac620753bb6b6889e6c053b72659d994ecc8f293253af84f88114eac9fa4d8c73ea28535b39fa1f54bfdcee75d52370b8a4dd43ac11a43a8a4e48d50eb43a8c1e3098c1630193ce48493d64d693b23e5811a22488962838d7e3bb92964f2a54e4eda6fe454a2a60ce8f363d192fe4ea876e1df827a2c193ad4a5cbb24a5535b48493d604688922258a0e35f90ea4f48bb23e1935a4f292972c7a2aa4a5535b48493d64f48eee3e190ea04688962248a1248d819e4bf8a0e35fa54e3ed93b69bf91528a998ba3d193aa1db86de21b50eb48d811a2258892284819e4bf888e0cd90ea8c08a324ee534b2bfac0d4b9c7764b9533f01895394c2c7feaec5303484a365282cbba28240cb01380c9315cc568fb52e33c1a4d14b3cfb2917526f3a1926d4accfb6a1c52a313cab4927ccbae27c4dc31348dc1366c596b0c497b25e8d994a5cf82909524701d9e992e2c4526e64983162ab05050cb8a050414b0528981487c14a9455213a22811947ee89204651cf3e096b1472d50693c46570948655457cd3aaa94a0b2c48a09443cfb694050fba9faa75432ca72a2e4efb3e08ef9426cbb68a650133e1ab413ebc10e9a14f531e5a7d53d2c24a4b84f2f32a8456a13a7d13c9ce7232a86513bacc0e0f94ebb3c3a4893adcbca2f188c53a3c59a9d64e57314a125370c53a04ea7cd355dea61049e592d7cb5e355a14610c842e7104d572d79c367b784367c74b5f2d78d5610084067294d572d79c6e1049ff52d7c3fe103840a7204b572d78b567a083fe1039e952d7cb5eb1384161099ef12d7de5a79584327984b570fb83fa56542dfaf084ae0b78eb922acc529d042af3138d5622a41032d081020ab4b532d49f761559df52d4c54a1519e2d2d3c5022b3cace15285467384acf74c85567344ac37489d8615b9cd52aedef6812856e7814aab55b8f8655a49fb163a775244d84260e8e3260f487b1f2819e98c477b37096151dcc80e37081b67f396163d4a4f5159cf9a3e394d9046c11a1dc430f1898869046c11a9d799ea159a46a0c3811a9d78566395877aa1e8e32244477ba1e8b1e3e6877a52292da91f915a451a12ea7b93f11dee9268ed8a2a0cd92cd1dcc30e3a4a8ee046816e0ce9251159c56649185660468772502a6ae0cd92b11dcc30e1598b1e046888e0cd92b21dc9422a359c222ec940ea7994151dcc30e1598f9a508453738ca379046c5360468779180c6968f2411b9d786020c385663958772046940a21e98a64f68e5e49189faa3893ad27ed4222eca19a693942521ece561dc8566046940a28b88ce4ac86020c38b1e5058a66a15915221e89f7397825244b48732a9862a2aa411b1f2a63221c979a1dc803e00c81c20c3802200c811a3a48c16301886a1bb83e234392264598606983839521cc7ca21d87721f2a78e98c816a21c979a0b8a71a1808fb221a8696a35830e2c78e5651b94823cb8e5a454915a27d91463608eb64cf8cc64ed48738d28ae29194773180830e395887227e877267e87ca98ca34a2b88aba3308b1e223886a98186963ecab6e5918e5a3ad91ca8bea47e5228e325264abb223889225381d2256477327e8e22223877227e830e0c98e324a049fb67e830e39589fa4bb92da2ae92ce28aa9292aee8d648449fb62986020c38e5627e93f252f8e5e1ab8bb29048a2a2d549fb0c398a61808e562ea8b1ea498a8e33691be455a12e91f94a648f4873180830e1598e564ac88725088bb267e94160b298a64f68e5e1aba41291b8a2a0819f72503487b62993d921cc5660c388725058e325084873388888e1dc477b14d856621c940621e856614d887250186020c38b1e395888e09882ca708a22e84e94161db816a2ea877a502a7022d3915a50991464699422ace93d91dec5360c38e922d0877a0c38e9252c929521cc6020c38e5621c89fa2ae9462396945a2eca4662b88b3250ba19a84c93b12aec9fa2239c222ae87f698093512aec9fa9198b322b888722f1888e7089a42aea8eea180830e2c78e563969a462ec8aba4d8909a8ee4abb8669c765b549fb21c86020c38e923958c1e3098c1630189fa5bb8fba) (ReplayFast.packedGroup 6 0xf4c4a21278c320118e8a0f45fd7215a069044cb420445fcf8c8a77139ace7239a93bd7f2cd9e225a5320465fc32b88afe3b45f9f297894d7e5ccfe2cf9c597ddc6e69335a8b3e59a897dbcfa25945a8b3e89a897d5cfa25e5436339d83617bbc0260f95eaf075a15203da65a8fdabd9176cb0288a85d9035e71603591f109fc27e47482eaac94cf72fe8cf6af1490f2338a26243423b82a883282040ff08e80fd795c4b6005839572bc09a5085b4f203877a989811a752477b203877a06d8afe0cb5b4b759a0216d1de028c59f816aedaba78059133dd8f722bf99110dacc8aa05836931ac89631a5b3f8c7a4916c6cb3e3b45b030fb9ead6b8ce7e1a25aa72d0810aa565a772368dc5651ce66651474f2e58b9a1d34f4f0b18efe1eb8f4d4cdd3368b15a33ae4a491531c6ea39dab99530d4c65308045674ca5a35c99c29c18e01643c7aa34c589f358ac2d617ca1e04657fb294aac15d8c70ea37548b0499cad521c49a148516f35c8df13d1cafe2b886fe3408edd1e0e4461d446571958fa23e69afd195db5e3e99b01076c6566b887826d381da3d19b49076c6566b8833a61787826d38f9669d8e666d28bb20cf81da5d84657627985e1e09b4e19597626299a763999b4a2ec8f86076c32688b876e09887826d381da6a98efe52294867d5a9c2a6f916e8ee4657627985e1e09b4e0769aa63bf948a5218b226299a7639987a2094992e6d19e5695986ae8cd8cc247d90a2ae5839a6d28bb28ee8326288a8e268ca80a64386ee19581e211d8222060a659076c1da5229486627985e0c987ca5fe41db6b883260ce985e1e09b4e6f19a320769b491e0c782617989f0cda75e5d847836749762098989e6b887826d1a22e2029a7639786a26d28bb208c8326a50a186a6f990e6c69b3e3318a2eafd59d37db989fa5d948a521a6a20c947831e0a2e66b847839029a7652294860cf97620c982627038b466748782a70989ea6f990e9f09a326c69b3e0e785be28b9eed7dbc33e6b85f5b36c880e3dc5f5752294862c68b226c6a9c25d8516f45b9b193d1df563d19a317d5c3267db9f55741c7ea1b4a9f2741a9ca889a2d13d1cf467d5c33a6174f470c981db0768d7e3608a166cf41db3e28eee52294862ec833e5d882627d5a9c2a6f8f466c69b3e07691fd7d5c76e1dfa2da6a95c370fe9c357d4c14a4d85f4b1f5a3d521ce1b621c5f2b79aa6e54dac03a4da5f27ab797457c7cdca2d55f1b26793b57a7d906642cf8664251a336b8a170678a4e28591a22e6ab8179dcb7a1d55d1b7469e7613b84f276f5e7779da01d746deba7a784fa7465f0b1319fc17bce7c26ef81d552ec4061518e3e52e5ee70248c929855edf30f8e9a3ef5edb2b68ade32f5ed77ef855677f5ecf016a76d77dc89677d5ec32dc8b7a0535ea78029d761389f897a6e1de1745e971129e95759de9a7f184fa7595e9b13384ca7705e9732a97397a0d0064215e7f79f9e82aafa0217a0e59a1329ea1283c8922258a0e0465da37a09e9675b84fe7685e9714484fa7fe5e837f99d96140a079465c5f64655e6322488960468a4e7988a0d79bcada9825e639cb8db64878a11796c13e0785e576d18f8e6d35e2f37e8c9e38059bfa4f99be28c99a977dc892756811977cddf29b884ee13e9d1d77cddc27af84f28084d9f36d811a3675d637e79d6276f84ce7f05d6313e84ca7585dc71519ed1767c1d6766c0260059d832978121756ca4e2845d4b6548d3574ec4aeaf081460c8469339d8691681c96a42658ef2fea3ad636ce6e68158d73c08e123de58c788a9bf13f3c2523f34f6f39b8f6d630d8da63098c61e898d5636d8da1ea879a63a58db63687b663b5d0717a83c61a059eb17e8e1d445c70e21f4f4f2838a1235f816a4458f4d676c0121bb838267652e738c89f11e9c78aae34777388901113ac64e88544df1dd92e6137879a1ec9815137c7a65ff44db13684de79c84ea74144df14384de75244db7719ec21369fc91a7d9ea1a7996503fc6fa03f5d332cf8e6e3eaa40141dc26241d5cffaf5833e0cd952948dc7fe48d5cfb163809a28181d25085cef31380662285ce33239ef9508c13e0704fdb5088fd9734cc4610aa125729c04eaad49830d689829c85c6f18a82ed710cb0a96a451f1479e6e1ac4dbf3c08f0636fa6651cbe0aa1cba065169c3560d685a54cdcf023c1a27e999472f1cb9fc531ac89204691fa4fb8dae2874aa74cd8df231a8c662a95bd72c78b0a6d75bc32bd8f756e6c01a04750d309a90d16c4c51a79a86b13efc09632485463ef4caf320a31d23bccae23b5b0f4529f456aedee215ba019698dc72104a0113bac0263ba5a5f161abc10adc6ce0ad5a5715fabc1694c52e1725a4f31aac11691c9326645a4315585c967ee1ca17259eb1ae869e5aa43a315283a1632cd162688d5929cc35a29d8a7263258d36e7841e6f558cb34ba38562dccb21609bf1626c40652e4d9b1108d99425cff642556ef150a7a95b5cc3a3564a373238c3e)) (q (ReplayFast.packedGroup 6 0x770822623ca0227328d5e8398a8e019a24e8dca0da10d8c429098ff287a8152788800a04d80ce7f18fe6145a72e450a79e83b642710d9182900e79e8e7cdd283b6373770822680888f27328a8e8938d5e379a0e5893c8f2357a0e631e8066226a0ce255899a0598ff23faa19241888a22f99a4e7f1a1c334b9b431458d79693c1369c7848e7d1852e14e8caa112a14a7884d5f019850226890de4a84a8f770a0220199ebe77c841a01ba5ea40f800a9d449ef0e5830301f82ed089ddc280882260c0a0c286d999201ea6ea7af9df28e7a0da0188b7e40f8ff687a89ee788a0ce074a44d0c0c2268089dc20c08a8e31e8d5e501c4c26d293cf34b8d79369c13262680965014d5f01d8d5e8338de6374a0da83b8da63fa8ff641890864f39e220269a4e694c1d20475a4f0fa84468dc85c94f3cc7a85385567f185ca14583ea0e54da73238076019a1ea788809a074811e0fa84467d1854a054a1c21724d5f019a40227b8ff23faa1924188d5e8368c4223f88a1357cdcaafba0ee346dfc604d95952a3c3027708066089a0226fa9bee7af9df23178a2e40f904240d8ff6450907e87a89ee788a0ce0748de63748a62836a0ee280841e9e78166172a73e227852e1549fc60c9a12a82a8bc64d84a2f7af8c5e019837127be40205943037708066089a022839850231389a20c0a0ce28b8da60748a4e0599e220bb8ff23fe8132081a1923f4a74645d98ca3578d5a2c68baaa15a0ee8ed8d1a4549156376910233689ee2a39b42388933f1878ed5369e0e6313a0221408066298933e788a1ea3fe8fd2632a0ee3768da636da0da5a1a3a14cfc076026a696118811d28bc3028339dc283982267af852a28b81d24cf9e2128be0e6268a02214095850c0ddc283989a2313a0221408066089a422059a0ee3fc8fea40ea1923ff92a228b88fe8368c9e0c08076118a75e49181227d1808a0269e2204c854605e4303770a02283985027af852a01b99be0fa83ee36d9bf27d14227693a0c20c09cca8089a4e830a1b67af841a77c888e4f39dc20139bea6fba0e614a88aa40f8ff687a8152788812e04d9fc60bba90e0d680822f1822699882bd693da4e8339cca8089dc2694a0e63798dd2836a3ca83b5a53833804e1408c4e26881663fc8ffa8648fd258c98ca8368dda83b5a4fa6493cf8089dc27329bea6fb9a4e4f3a0ce3798dd2836a0ee10da73e7f1a3ca830a1b6abd8c767af9df22f1a24e2df901e0bf90360b5907e694a1f18f2c4369cf9fc634b804e2418c429e79ee645f91867d190363f88b7eaed9ebe78885169d253cf8089dc26fa9bee4f3a0c286daaf631d9ebe77c8bc6893841ab10a3ce407851a87c852e172872a4205a4f7709cca013a0226fa9bee83985028f2a0ce298a426830a1b67af852a10688aa40f90363fd907e87a81521729e2204b813614ba6967f19a4e2f182bd909dcca140804e22689a2313960e059abd23fea0da3f48dda632a0ed8f2ddc2808a0e6140899eb10960e14a89028f2430b2dc8309907c8fe9076423059a1a29ef641f2668c429d14303abd83029326403267899a839a77e83063ef26789a2833a3d324ca0c10a5e0ee73e9e21085c29608563cb86da0c17b0c1827b063c73cf8da23658f0a8bba6764ef84a18efc5168ab63af18282ed644c80e36c991186fd04e86f63a39c99f458e6ca5e078639318785298e1ca5e8ef637fa5d81158dcc54a7d1636baf4a0d98d9e9f20114d3f34fabc98d3c4967b063339d79ca16c3c53214e853e6c361f334ba1f288784bd8c6e96e12f63171df95258a8e2a253d4f1734f8f158c4db0a05b9841599c16e59962f39f798318b7c972245ac221d35e671009e658b6cc0290c62c71eda4858aac6de94f62a355480c657c629b47d90a246b627f90e818e04861e73bb8ef26b04e7f2918e7e87949ff36089fd89bc7de5c981b68bc626b242a00d892dbf2077437f0df8cf56c3e0ee6c39e21891dc72803890280262431128df588fc11a88ac19e77d622734880923268562663c3a66638d857f2c0167f2622337781dd85fce5e45a5fcb25d998945acbba45a4a1b2838a1973bcc3a9ef52973e692954d9cbba85f534b2c493652bacaea4d25cd32249fc967ac05673452a32689ced3c3cf0e67a4b7f31192a125eca4625e41432df8141885cda23658dae0468c3187dc986a3d4277246827545acf9e45a61e3151ac2527dcb2e27d617f3e7ab2d04ec13a85f47db3ec87d939fcaf639fa42d362c56e3624b5b2d6a8f10adc26a0ad61df39e92e9872c80e36e45f717da35186aca5a86a4e8b2f38e8a96c61879e2a8f14f4cdae293ab7e4f48df97f2cc063099fc9860c80e36c819a64461578ddaa7136fc892225985d36ecdbe36e44a314a85220e3849e1288981851cde607a613f0468a4e2836123296ab15824cf963e8989181ae2ee4dd605b1608dc5812cdaea16597339ca3223c499715f6cd825f6a71571dcd822af9c752c3ca120464aef2c38a262bb5ff7046a661) (ReplayFast.packedGroup 6 0x32807a2619dc214088a6247a0ee13d9f461018c920dc9fc673ea72678844f701d80a211184f5247e0e601e80ca05886ba77088a68088502836898673b919a3f48ff6422891e7d1840615285c9247c07601e8986111874e788813205748a7032a0228dca3d11aec1620d480ca01e8c6ea01846214886ba3278dda34e89ce223a706b008c323908e3a2cda3221878ed91aee0ee37ea0e68089dc20328162a0184c2118807601e898625186ba7d18c9a1d39e2204c914e05783fe3fea0823f486229ef8c4a83c474f0269a511aec94602884f7296811d058e0e6808807a2619ebe13d816219de0da122ddc2018a1362df437334785329589919058e0e680881627af84f631480ca01e8986770852a27380629c181669088bc23fc8ffa83b89d240e8fd225d90ce35683ee3479f4694b9fc50a5cd1e4638dc1058e0e68089ebe13d807a2619dc214a80620a59f460dca0da1078b7e862903e3458d1e3fda0ee7f1816204ba52d0a5c06280884f631480ca01e89860fb8e5640c903e41090623fd8fd243982950dcc0ca7af806280884f6314807a26180a232aa7d211583de1c7852e105a08219a866682aa0660dc903240f90424188ff63f4848a0a5e1ea9ef82967f145fb0a9a6d5032e02201e898673280ca1ae84c2229a0ce7709d6634b85fa83684362428676788a72e9d2a0ee7d1854a729467701381323f6abb517edcca01ea02219d80ca1ae84c2229a0ce75985fa7d1874e372a0ed1d3c402024807a770804e2619026152904a415904e3fb8fe241e81567da85d204b8132240a2ae788a0c2161a18e117823917ecd2e31e835232a844a37299228639e56283a9aa15e8c3217e874e22ad8a227248a78e7807a77089be830a3ca22946bb0328676732a02201e8986247a0ce770804e0598ff23fa8ff64608fca3f7906242189ae26ea0da10d890a33585d67da88aa03486ba0249e228209f461108e8d26ec0ca01e8676732891e770804e26181663fc8fca3fa906237289af7709cca808a0ee4099f46346a0ee83385163649e22077ab3227a95890e9c3a614c9fc5247c07a26189be8309dc201681663fca19258c88a7379a0d9032c676732a02201e89868399dc201385020598ff23fa8ffa3fd91823f2a1923f790623f490862299fc6032a0ce2738be237e891e8368c3a10da7a5247ddc2140804e01e89860598ffa3f48fea3fc8fca3f790622299fc62f89bea6fb891e7d18092100a6f20339e2223c89fa91aa1b1247c352321888e34e8c9e30c8086160844a6de9922474935a12f85da2478ec23c348a71408d1e69396d683640cb2618502229a0ee6fa9bee376a0da30e843658c8be217285d68308cce26b89ba0329f469bc854278893aa82a40cb14b8a0678880ca15386ba82a8d9a8204a0732c8d3a28189fa452968237148a79ef902673b8c4e3129f46836a0c283c8caa112808624b98ce39393791cae02208e886e0ca4677732a02201e89867af80561069dc277c81661ca8ff1143c05697799e9123c92e86d43678089fc679fa7810d2cc4632494a645e917e41390360e9800284942270168c4251ba6129e7421719d8b0101eddc208988f20d2a0c21438c7608594b29baa0da01ea1c27f1813680883666d2906683b8142172908241e9182418848e2f98bee334436710c88a5050c53a14c9e227d184463a3407b7af9df20d2a0c2085a6ea8368c467708062089850e52c8bc601e8c7622388f26fba0221078b7e990903e410903683b8ff6450907e349a1ea05494a633485ca788812e04d9f46322852e02681427f1835647aa15e8c942170d2a0c21438c760d9a0228709d6673283660d2a0c28dba022085842e229cf4a82042177329dc2808834a83083668db804e143822623c88a64218216054812e04d85ca7f1852e8ef43677709cca013822623c9ebe8089df21068a8e7af836677048a701388a522ac04e87aaad251b450f0d2a0c2089850e24ca6ea380450f839834a830888e08988f27709cca013850e0d48086321a36e3ada0221408cca78888aa833892e836843630e9ee638948ab7329dc2089834a830a0e6143a02214088aa8db4e277d180ae092a1a5332c34a830a36e770804e085a1e922ac04e2678166085cff24028a7e3d2824a8208216794450f732804e23c9ebe143a02210688aa2a3d03e229cff63f894a10d2c22677090de808a3728398c7a50182262a388f24379dc2808a372839a3ee251a0da3108a2201988829009fc60d281364a88bae374a0ee14f8d22323959641c906a460a19245ca79e33288a63988432389a411900cc7a87063ef8089dc2833a3ee1309b4aa01a0da37fa41e9cb813278863ef266806655281662f98c423faa0da418abee6939fc58dcc8f2357624f04ca41d437ca8e770822623c9ebe31790de839a02277c954a83389468368b7e1079042450a401552c066266a4da05952a3019954a22850df7af806623ca3ee4a8850e4374a8f08988f27709cca8088a8e357a0e631e9406))))) (q (q (q (ReplayFast.packedGroup 6 0x1c15e00181652e3cae62e38f690efcf0a3c1a31e99983be0ed88111aec60e684807a2f88dfa1ae8a3e0468a5237c860e21f8c55398d5ae3e695b1315c07a38984623154e2731b8e2638e9642395c0862ab88c138ee3824fa4e272f28b9640789d601f824a2304c5731b8bca0d4807a1128d0231593ea2f48ce63daaac62bf8ae62bda37625c89d62e8936202182ca857a8422044dc33e39891366e492329901d348ddba1529d29346c44221f4ca718a8ed51aec6ba37c480720191352f9cada2b78b8332fa4ed05fc13e05f46bb18386ba01e891e1188dfa01d89461d38dbe28880c231b8cc20d48a2e10f88720bb82062178cca6c1a2726d94a2f2518d0e3288ca69d782ee0a8824a4fa8b4a2e0a2111aec60e1ae891f684887d1aec60e1ae8dfa297a1b684f8a2e01e83522f9843e2479a123464d1f3e88f966d54c8b3228a8282f4d1b7659da2725a07e81ea8e681b804e0598c4e3fe8fd2632491f86d8be221581d6b06891e7a74ccb6ba8f866bb4c8b7939cf22689e4921ccb362f188712f9cdfa1ae8a5e28b860e31b807a3438be6187901e88493e92f9c6ba37e8a5e1838c6e28b8d0e32aa1b601e82ee3228be618a885610b98f6092a83e82f4a2f341860e117887e28b43670d99f3e1519e1d28bcd02183844a117a1b628b8c8b3229c9528bcdfa28886ba293a13e183a1b61128c6e01e8be20d482ee081885633093ea3398f6a2b7a37639ea4069a48a2e3a79afe6b99af2ab99ad528bca2e83a9f421ac854a1269a21322dd96768a07ea399f0e0139026aba8165315c07a4cd93e91aec60e68486b90abc9a20198a820ab46bb21f86b92fbcbee72583fe70e4bef10b8bed2a3df427cb8a8278d46bb3158a8e183807a33f8be20d4a1b63128ec63b3861e2ac8c8a72c86baa5a4c8b3b1885e581a2a2494a2b65714c4b3129bfe72f9c9672c885626895f5312cc4a2158a06a398bee15e955a16f95a5315c07a1cbc72e1ca4c53765a07a357a06d312d55257d842ea394bef7c3a8e610095592f9dbfe72f9c3a7259cb20ff885626898f52f8c52213486b12a3c07a183845e340887e2a34b8baf995e25924a032f385862809362af24b7f988978d2a3c3761ac9da2215872928bddbe140a0e1281c83e7f549c73b88ada32f49bb04781262d1878526dcfca0dc49af10d84027cd491f2479c3a72c83fe725862218786061ae9cc67028c56724491f100842e7ce9f2e7c3805a313862218786067d09e367c182132a08f1a08448a72b68ed1228cfa63e8991d1cbcfa23e996491cad6063e696011aedcbe3c69cc50f1c3c68d9467768a9a25192c64a72e842e81d464b10d8432725453f7b5853e14e9e1d183c16201e44f715e8875106c41a70784367ac441b107841a72e448b15e8b89121c60e10683ee70e43a7113887d0dcc54a9e14367152855677b42bf9e6a20601b42972f282bd08ec8926174227241822505fc57eac84163142852a1ac41430d68f12aeb413755b95523e2956904bc14695e40cb023817901ec07a2619bea6fba022032816204ba0ce05f836601d8c7a0a5a0da04d84c20e583ea111845a7d1814283089c626d9d669cb9e226268546413907a174823a162936238d41433248c4223f8cd245e917e41390d662688a278880029cb83a504de0220a5a0da0d9817e05880ca01e898677083727f1814204d815e3fa8ff6418908612185ca0fa840610c9f4682080a242d8d9a199872d0dccc7a01d85169cb839678884468e8436777c9ebe8088296836807a26184890a5c17e372816105fc12e032817e1309df2a018dfd05fc12e83b817e37f8162032a02201e8986afb9fc63489dc26938136229906d05fe02201e89867af86767afa02283b8296788817eaff9f4505fe0227af8296788a0ee0328caa9f484566fc817e0d985ae105866a820417f83ba022788855604ba0ce27a807a261857a82a9dc204c815e3fa8ff63ff913e421817e36387961734297808a0ee01e89860a59f460fb854a770806267e81650a5e0ee032a02201e89860a59fc6770806213d412f05880ca808807a26189be8309dc2019837201d8c7a04b84c2759a8060e5a0da1119f46192a0ee9cb9e2204c86ba626464b03283720588c7a01d812e13083961119f460fa807a77089be8308066261864a78881329e686bbaba8155192c0ca0dc816231e807604b84c20e5845a82084467d1a02275981d204f887e8aba9aa161a25282a823a19295bd04bc1628e781620dc8c7a032807601e9dc226fa0c201989c226ca0222619bea6fb84f67f18d2e14583960fa84461169f461ca854a4d884ba04ba72913dc13654e4373058807a77c9dc226fa0c2019898684d8a2d0a5c456b064163032a02201e898683981620d480761aea0da30e84f677089ce140888e247a0ee0a59f461018c929c983727889fc602689fa0baa579247cc3a73ba4224668006229cff60574297839a0221118e8e32c9e226fc85827f19a020a544f783986ba8368c3a8088162) (ReplayFast.packedGroup 4 0x91289f9347c60e2478cc914ec53a77f853277b4ce317c868d14ec53a7714ccb4fa807928bcc9e31b8d0d280c58a21d492f4d88875228c46e32cabc51cade5e7799eb27b79eb91aecd3a32ca0591a6c72a16f88a1123c076a074213474868d01ac07a1838df201a82120abccfe340891e389421337c806a1838dfa1aea0168068d1601e848e80282123b1861e8079e4275c8f1a0ab421321f8dfa37c848e8029bb2805835275c8be2268816610fa492b078c1e225823a2dd8a0204641673478cc901ac60e2478df237e86ba805a01a345807a183806a28f8a522968e260468bca31ba01a6ec83520fa84621129c727b893ea0248f3a4cd8ce6057a2263da852e15b9f822b78afe2bda3767808d4207182ca3d7406b1838df237e86ba805807a0598c6e117861e01e869a1879e4201e892e8028c4e01a8622181a01e0849fe11a6d01e38e41677f9816637c8c6e37ea0164faa8ee1a68d0e32a9ee228b9c721028c5528bcc6e28b4c5722899063e699011a6cc6e0d48ce224ba31e3daaac639e869a807862a85b8e511a6ce9e3c69b0a647869a6a1416737ca0161189c72341a1b68029fe60d493eaa3b8ce63da8ade2bf82ba75c829a21689a25cc415f326998d)) (q (ReplayFast.packedGroup 3 0xe38dae0468da23658352885a3768c784a24cd4c530758db26888fda1ac835227e813e0bb8f0a18a838e260cdae0468da2365a376260933528bc69a01e806a1838d1e3f48db26888fda1ac8522368835231b8a2e38988f22f1a36e3b69bf23d78c5231583fe74a9f3a3579f2d128cdae0468da2128a4364ba4feb04f831e0734edb3b680693f6c5b6315469b01e806a1838d1e3f48db21a69a213f4c2ee0e18f8b36b811a0d4862a184a4c53d7cdae04683523c4c606188a4c53b6cdda07a4e2736b811a3688db22f4a2168c7933629d8e2538ed26e2764e277d4915d350c1c6) (ReplayFast.packedGroup 2 0x25d82fe18a8981183c4a201a807a1838be228093e9183cbcaaa68be234e8dc678b8a5a2e244a3128806a3478d9636c860e01e8be21a6887e0e38606a3484b11a6cdae04683523c4887d128c06a3478db2183807a3f4869a6888fda1ac852228b8e02ac38c5201d874e0bb862a0a8a13a))) (ReplayFast.packedGroup 0 0x983296872d1a6c3522f28e022748c6e2e58b9a)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,35990296589),(3,7154040715702963204),(14,3482842190580051500),(26,34422249532),(27,20075359784997),(30,67174460),(50,9505146761122825),(52,18151616032777),(53,605636478808724117937690),(57,1792384318899919327876),(58,27026076295),(60,3500503712831706249),(62,27970052741),(63,14866129955973),(64,13833189533829),(68,27835847321),(70,105667),(73,13766483845257),(74,17626476142239),(75,53827211),(77,8950047236489768),(78,3591766269508623),(80,4529722125584520842),(82,27702433451),(86,9434640309557764),(87,2273726967945645574),(88,61950081),(89,17482177905228),(91,13213634720287),(95,11773486375055),(98,3735817411837107844),(101,262913118029809314102583269918),(108,3735817413582200452),(113,14179607584911),(114,15146256009364),(118,28507678796),(126,10946568595086),(128,12252775786643),(131,18973426985476),(132,1163494810061402775557252),(133,2051487104609281724054),(135,49099411),(137,3912690118434313),(141,28636689032),(142,31996872334),(143,14659971525768),(145,7507628380734623),(150,7189647026187674630),(156,24602290323),(157,13357128957589),(159,1182384330036077824388740),(165,4006599298135447178),(168,13766483585673),(170,24736245896),(171,4620463176200571521),(173,14868009003144),(175,2002028985262557711),(183,6697835918612127),(185,7473339381654148),(186,6838640511356036),(187,148),(192,84613),(194,203),(195,32934034581),(200,21381065870),(201,55648340),(202,25814925356),(203,25543126158),(204,13078081645710),(208,34279888073),(209,20217631100425),(210,1894048285298019877),(216,8773990094824601),(217,8385307064951343),(218,4165555409319383077),(219,9024343486081720),(220,10351839843208710),(223,8069890065390249),(229,15691170269828),(232,10351840919839271),(233,17618134453897),(234,20217633197577),(239,317530389738324678150874547358),(241,3501244099297088644),(244,78678242767141770455531385930720388),(245,12530342776454),(246,15829952975015),(247,15828877659782),(248,15829951401606),(249,15829952974470),(262,8174062588158505),(264,4185825808144715817),(271,8989158037357730),(289,5851894030295593),(290,16037322249895),(291,5922472849383561),(296,9024273413863473),(299,12805221734026),(300,16105367754923),(301,16103756617354),(302,16105367230090),(303,16105367754378),(308,61953069),(309,15965778661421),(310,8316591373581357),(311,6768205737049151),(314,13284240077358),(317,17618136028839),(322,61949997),(323,3697387695772681),(327,16240656581180),(333,2292234987059063352),(334,5992769762910767),(335,8385581942858287),(342,31729202833),(343,5992769762910255),(345,34142487161),(346,8389230546721839),(349,2310319818868554799),(360,67236545),(361,31993716387),(374,2272956331814239162006),(375,21035958691349),(376,21799390178355),(377,21043474884114),(381,25140471955),(382,7049610108670598),(384,14863981638165),(387,9024687349725233),(402,8175436977693225),(403,25954172462),(404,9024343482921113),(405,17070934786644),(408,3754221039612924550),(413,8950048037830702),(416,13081444705446),(417,195449),(420,8773990094818454),(422,2365785338365437367973),(423,4473986226239861292),(428,45154860),(429,1182883855491456064026),(430,17486879217319),(438,28639063705),(440,27025822361),(455,23129511976),(457,7443189191593457203),(458,591052923035089322109063204),(459,33336402049),(465,25550480554),(466,1804295155426036228),(467,7367300248048260),(468,34274628767),(476,17551295594138),(477,26146317859388),(478,34279874207),(480,17626460674207),(481,4439367835569164935),(483,32935873173),(489,2292127438123074103),(502,8987709012274850),(512,34288006815),(513,17626474049199),(536,34426680991),(540,17139791663269),(542,14250884808337),(552,4313616686947848868),(553,9024343486091463),(554,3754221593941341874),(555,55939717),(556,7507624616862340),(557,15696548434117),(558,14595962014340),(559,15695473642116),(560,15696547383940),(561,15696548432516),(564,124382669483663388429583865652456468),(567,8177645701632135),(569,2198916658883004014218),(571,16451656322694),(579,3665026476184084),(580,4475043132611002398),(581,27295045803),(582,49903267),(583,67207845),(587,2365190192924039935659),(589,16383207117454),(596,8353566621796488),(597,15970888681608),(599,8776879538801800),(600,13839371951271),(606,61710025),(607,14321486209675),(608,17070535573633),(611,7473132682171025),(612,3848456388750651717151),(617,25953136815),(618,2093475991198667276),(619,8174189823676937),(621,13975830168358406),(622,1178142210354561658458756),(625,2365677498405652099238),(627,31730014916),(630,16448427742887),(635,30646816933),(636,8811684600393),(637,14539471753604633),(638,32126883471),(639,605636406539679310568974),(641,6697692411754545),(642,2310249386641492024),(643,62496963),(644,14321487285390),(645,31998164625),(646,4294759441364491396),(647,16383071587470),(653,12674429056479793),(654,31998188233),(656,1182883750150548782136),(661,4477021452532756),(668,16317849118379),(673,11970670340647492),(674,4439684908055106198),(675,4402420800562690086),(681,9023585283846357),(682,17477333484072),(683,127701),(684,16796599290004),(685,64072388),(686,4295741783590068271),(687,8812093808205),(688,8385307061804556),(689,105119),(690,7259960295104138),(691,8385307062066700),(698,8107686178672279),(699,2996110820121608),(705,17136700190358),(707,14320815146638),(713,1182847685960446284344),(723,4293277223831756333),(724,4295741783590068783),(725,15967658264617),(726,285722791715617888622357518),(727,15967658250281),(728,161240922006582804121165637130782),(729,13453717726362233),(730,33470903983),(735,8953893375766552),(736,620176496340948277501971618),(738,34156388481),(739,34426707155),(760,61953153),(761,1211282075089343940742306),(763,292648018289715880280447803945),(765,3728498226572526126114),(786,149835785402261127436113568626737),(789,17068244140584),(794,34276727966),(802,2254761081359643740732),(805,50691255),(808,8742729321386152),(809,9024341591280277),(811,4602519764505021090),(818,17626342457404),(821,24755145314344),(822,213845),(824,8672079110818966),(825,8989294794986146),(826,4494115958587740834),(828,8530729728574626),(829,8069890065388196),(830,9024343213699241),(834,17625659043497),(838,17618134453925),(840,8385296056213004),(844,26267917515835),(845,6838846670838916),(847,17273598858895),(848,1211282219449305015328911),(853,2143142813759340562441),(861,30789702829),(866,3912760045882895),(867,25168269057070),(868,16309646347919),(870,4620675176464478373),(871,16662251265698),(873,1894259597957144077),(878,4620673727438872226),(879,62490254),(880,8947705534542366),(903,17212950832818),(907,4620463863264015013),(909,16311526185131),(910,4620674480664041127),(911,20280848440360),(917,17141803879077),(920,17065821930030),(922,8777914221419170),(927,1088251064248307531203734),(930,8142461599575702),(931,32122162831),(939,6904026559683809368),(940,4311539844771811369),(941,30659676804),(942,32812922551),(946,49888918),(949,17625670340792),(953,26757124263),(954,16173550358155),(957,2310319543990647855),(958,2292234987869616190),(963,33081648827),(964,4602096378974653090),(965,17488499274923),(969,9024341457063577),(970,605617924788394745169980),(971,16037592256137),(972,13378874296031292),(973,26267918565943),(975,34290916539),(976,13449243308651070),(977,33484264087),(978,28641948325),(979,984165112332262958710294),(980,6768205724679711),(985,8989016565060799),(986,17626477227246),(987,17626477228734),(988,17626477223102),(989,17626476174526),(990,17557085609150),(994,17555604458133),(996,26267917517371),(1003,14870436729489),(1007,2165429058742013455),(1008,7081983121665035268),(1009,15102216357055510),(1010,203559),(1011,785376304132727777288),(1015,203529),(1016,207625),(1018,3717698288202096262),(1019,201485),(1021,207629),(1025,207631),(1026,203541),(1027,17143954770068),(1028,26130479638588),(1029,17144231334584),(1030,110514067033849570848403945710431252),(1031,128660),(1032,219929),(1033,20218437193225),(1034,219935),(1035,8776878598490248),(1038,203557),(1041,10384342939601924),(1043,199463),(1047,34410421919),(1048,199467),(1053,33461973652),(1059,201523),(1060,18422730857997),(1061,157453),(1062,1948551218563944980),(1064,215863),(1066,196407),(1068,34426684079),(1071,208751),(1072,25952345759),(1073,25550476421),(1074,8952115813512346),(1076,13838566896273),(1078,4439755275991592073),(1080,14680279306769434),(1082,51207214),(1083,34289608370),(1084,217929),(1085,1016519721563463126084),(1086,7473476685623465),(1087,2272956331818542517910),(1088,211791),(1090,8989157359977634),(1091,8775505150055105),(1092,1071787896534285455880),(1093,34425111193),(1095,33468265096),(1096,4406446549923860),(1098,219989),(1099,14539266403634198),(1100,7444350964144305695),(1101,17626474052791),(1102,567737355584182770225186),(1104,208745),(1105,215929),(1106,32125832847),(1112,27832180383),(1113,15965241806889),(1114,2256065243031828024),(1115,17624190786221),(1117,22279762250253),(1120,203625),(1122,12530075127439),(1124,187185),(1125,33604335251),(1127,6556823552086183),(1128,34279866001),(1129,34273574554),(1130,8989158574228642),(1131,5588935808879710742),(1132,4620675241012720785),(1133,34290884255),(1136,17556937720985),(1137,8989155074338978),(1138,1125715986284631447641220),(1139,503514036608344729301060630),(1140,6838365632402564),(1142,605636534121101682309176),(1143,9024342274187465),(1146,16448965138058),(1147,4439367835568378503),(1150,66946705),(1152,91813),(1156,66953411),(1159,27291900075),(1165,34274632863),(1169,13766353039497),(1178,8950050333473947),(1179,9024747328854187),(1180,13420737107992),(1189,8744182537296),(1195,8949636802314815),(1196,65372841),(1203,34276204191),(1204,1182882551197267160601),(1205,7190826466705439),(1208,17555203658922),(1209,4512205824629321),(1210,2365785726078572653726),(1214,13423424854041),(1215,8598475693645836),(1216,8986336099131042),(1218,8988945017814671),(1219,34290888367),(1223,27567425169),(1226,2851421384130754590),(1229,9024753373904034),(1230,109215),(1231,9024343214475925),(1234,4477021452532792),(1236,26212376641),(1237,33330098216),(1238,4457805617201508002),(1240,4006951489216804523),(1241,13378667591008827),(1242,1783395486920488067628),(1245,34425137321),(1252,7048441475699334),(1254,45152300),(1255,17625662975657),(1259,8703759729908894),(1260,16313948112969),(1261,4258729891365941260),(1262,3826102569230699072),(1263,8530935482505890),(1264,2365695228162574212254),(1266,6133853018201734),(1267,16317171194027),(1268,2365784209576485536913),(1269,7473408101683332),(1270,8739485518958657),(1274,34156413057),(1275,13423693340815),(1277,4256613390003505724),(1278,17209721459866),(1279,2152725694008227011081),(1283,1025201040409753293830),(1284,33473005201),(1286,1025255083605281739782),(1288,7259960828305030),(1289,211),(1296,31720032301),(1305,17075377132181),(1308,8986473002528409),(1309,34142519425),(1312,9059451877029535),(1313,31737077421),(1314,1210773814592765106876424),(1316,18422728756740),(1321,24753123380773),(1323,3876132708717081),(1324,16315023723145),(1325,33470901935),(1326,7224147856911),(1328,2346560696264755838036),(1329,17625670315673),(1345,26746787483145),(1362,3524013168285709),(1368,617503156483534605726013470),(1375,16247379040923),(1379,2310120247737564354731),(1386,12529940123279),(1393,8950044011330112),(1399,7260781821598266),(1407,2292234983697579068),(1413,5299825891608910887),(1416,1921998196476869644842),(1423,25549696675),(1424,61971140),(1425,8951425245180533),(1429,5921852606402590),(1433,1773739064046708359192),(1440,34426681015),(1441,15828877396617),(1442,10915477798539807),(1452,13150294462095),(1458,2292234983696790041),(1460,22553967759880),(1467,10351223251427879),(1481,14250881662618),(1486,15829951401615),(1496,65372825),(1500,53828260),(1510,49114783),(1511,6555859326891048),(1520,13238136257932841),(1526,1182883747260702948399),(1528,7226149641728657),(1529,8777841881485974),(1534,16386964689577),(1555,5921439236297348),(1563,8949636798643743),(1566,17488500085946),(1573,23381431069204),(1574,20217631886863),(1575,8530935485400226),(1576,29712021170),(1577,50687647),(1578,8807521751572),(1579,28636704409),(1580,211767),(1581,16446950297225),(1582,13449243309403679),(1583,64072345),(1584,4582214044959669800),(1585,2051487102957728377993),(1586,6561154026616150029),(1588,8177296161661481),(1589,17556413734078),(1590,9024756202443448),(1591,3681352412786881049),(1595,33350340308),(1602,4582424183068459048),(1603,26267917514287),(1604,17626457521806),(1608,4151345467640072843),(1611,127681),(1612,17626474052795),(1613,8600679573182632),(1614,33470897823),(1617,4512337624329775),(1618,17626459618958),(1620,3500961729889246852),(1626,4582425427141536913),(1628,308845357888066572226860500122),(1632,6556133376685100),(1633,17068644167745),(1634,3970641080187719812),(1636,14595962014345),(1637,984165112336873092096644),(1638,33191962760),(1639,17213353486002),(1640,2310141560949086746),(1645,11840996319276),(1647,7262026312229420),(1648,27566103185),(1652,9021795343868553),(1654,6803114156167301),(1656,7470927055968287),(1659,53835417),(1661,32800579668),(1663,14044987168833),(1664,9023439901849645),(1665,1948551218833166868),(1667,26213949505),(1668,94885),(1672,17068245713454),(1676,2365785690343636293803),(1679,4476742680999471),(1680,10703683565146127),(1681,14596634151561),(1685,12804953034383),(1687,13150429730447),(1688,8172128239112743),(1693,4584082394396855982),(1696,8951423499038292),(1698,17479208567350),(1699,4582918421183233567),(1702,8950049647425088),(1705,3826349694823768708),(1710,8385307064950831),(1713,17479745466938),(1720,8562883862291606),(1728,3752770632618889767),(1729,17483251647060),(1731,4618098378306510379),(1732,44648577),(1734,9024343486091465),(1743,2365785690349556040866),(1744,8354807197816485),(1745,8385581942857775),(1746,17615036643373),(1747,17546997218948),(1753,17481641034312),(1754,15346490701865),(1756,58542125),(1758,16036111405223),(1761,2346201817042747686455),(1763,4584394507905462312),(1764,8953895523252264),(1766,7048439057683078),(1769,3970641080187172484),(1770,15346766477353),(1771,6768202503454263),(1774,16035036089990),(1775,12530342776457),(1776,17626474057406),(1777,25144671889),(1778,1026546182058183462818948),(1781,33341634649),(1788,15828877659785),(1795,41759374),(1800,55937177),(1805,1700095637231528856072),(1807,15147331818117),(1808,33341648985),(1814,15971963998916),(1816,64073941),(1819,125605),(1821,4512337624334895),(1832,17068241531000),(1833,1894048284760873481),(1835,7259960828305033),(1844,26218415263),(1848,8385302110167078),(1854,16452051345033),(1855,25811300496),(1857,8774265375383202),(1860,15964957604397),(1861,49888910),(1862,32792176685),(1868,34290919625),(1870,6556273527832214),(1874,3501490389229839492),(1878,14252095644302),(1880,32793749549),(1881,17615036637741),(1888,3770930727850675332),(1894,7365099077834377),(1895,7365099077835915),(1896,31723647021),(1916,34402795565),(1917,51192462),(1941,4223403268374352037),(1942,27962188427),(1944,26217633425),(1945,2364179410627099641865),(1946,44648493),(1947,17625670340807),(1949,17209580414122),(1950,48575113),(1952,156431),(1954,4256187252598905352),(1957,16036109568655),(1958,24816333904936),(1961,13491852304429),(1963,1866621937734135915150),(1968,15209863127691),(1971,4229349467233801),(1974,16386434642598),(1975,2327981201389800975),(1977,1895035233885753860),(1979,15829952974475),(1980,12530342776465),(1984,9018623878515209),(1986,4401502559093938725),(1990,2180469704383663479352),(1991,8425376184879145),(1993,8950045085040664),(1994,22861137960),(2002,3501596492101919364),(2005,8947293218177560),(2006,17626477190815),(2009,12599194104974),(2010,9293627405898246),(2011,17474108324929),(2012,53818516),(2013,17625670315689),(2017,6696735035908141),(2021,33474581188),(2023,8177644761352337),(2032,17625670340759),(2034,7755158359740555),(2035,2365677075503835082914),(2044,3356812040319299116),(2045,3717134510257938052),(2048,34408038465),(2066,34291184335),(2074,4620463038356083362),(2084,17475987341854),(2086,4582425770742852750),(2120,15145852557969),(2122,16311526184591),(2123,13238136269205017),(2124,25144671894),(2126,41757838),(2127,62490257),(2128,41755271),(2129,31870755464),(2130,15828877659791),(2131,20493313791503),(2132,13904193068171),(2133,2356471823832537466018),(2134,49901215),(2135,13353362459780),(2136,2125489689979423114394),(2137,16036111404687),(2138,27835063953),(2140,33468265108),(2141,67207849),(2142,2310066204542032763051),(2143,2256062972603166775),(2144,17626457521809),(2145,4509932442653198),(2147,26486067365),(2148,203589),(2149,3876132708717076),(2150,2310319545736008239),(2151,32805065364),(2152,187149),(2154,16247378223755),(2155,4494186183313417382),(2156,28506688165),(2157,27432946341),(2158,33604335282),(2159,20278834386984),(2161,1893767016479738372),(2162,4620673727434933407),(2163,18494142045228),(2164,17625667169945),(2165,31186834083),(2166,18422730856970),(2167,2365785725872414223518),(2168,2001853407536631311),(2169,8953897938122360),(2170,18422729284100),(2171,25682597543),(2172,2310120247737564355755),(2173,2189765549419765469756),(2174,8178677569393288),(2175,104090),(2176,22857456779),(2178,6697699689193129),(2179,13148953593999),(2180,17626477220583),(2181,17556010027170),(2182,27971130564),(2183,4511425704497862283),(2184,17693021641864),(2185,4440864526978569),(2186,27834269329),(2187,49888921),(2188,17625670855352),(2189,17626476948152),(2190,34274623129),(2191,51199633),(2192,8390126315327141),(2193,7331836684695600),(2194,4150641986356716174),(2195,7226434788877),(2197,17137095488148),(2198,34290893499),(2199,26268053304887),(2200,1173624208233972661308),(2201,13353360888966),(2202,7325574753181705),(2203,16383069216415),(2204,1876493624525727752),(2205,213885),(2206,8177645703238280),(2207,571597133486611035138104969),(2208,6836921314907270),(2209,213819),(2210,17625668755657),(2211,13449243308617247),(2212,55915673),(2213,57750681),(2214,6903986900071895574),(2215,65631907),(2217,211839),(2218,17625656946351),(2219,16309915047562),(2220,7050088977301535),(2222,17625670849208),(2223,21380014731),(2224,112799),(2225,13449243309403695),(2226,16315023723140),(2227,3609647069418258478),(2228,25550483114),(2229,25952075418),(2230,32677140652),(2231,3700107408772781706),(2232,65372862),(2233,34290893471),(2234,6849983638758523451),(2235,8777776389260450),(2236,1959036859198928617502),(2237,15146256009355),(2238,220001),(2239,13237930102648345),(2240,27836909713),(2241,16797136956052),(2242,13286389923473),(2243,14252096437905),(2244,4474337106965100608),(2245,3356247166221057566),(2246,16109934304427),(2247,8989294401258658),(2248,8777913827689634),(2249,566865534806481813436712090),(2250,17625670340312),(2251,215833),(2252,33336409208),(2253,13449243308358715),(2254,16796194276023),(2255,181017),(2256,25953136823),(2257,53821075),(2258,25953123990),(2259,15210537884811),(2260,23932512403),(2261,67207833),(2262,109210),(2263,50672264),(2264,6903811391202546714),(2266,4619862280056640060),(2267,28507736741),(2269,8989020060222626),(2270,2292234987870138424),(2271,11565311005318),(2273,52777617),(2274,112827),(2275,32797451427),(2276,31723969173),(2277,11969020535539732),(2278,52765326),(2281,9024750557168802),(2282,17482160576577),(2283,94899),(2284,17625670340761),(2285,8606197260308),(2286,1182883749942779748414),(2288,55918233),(2289,2356454123339625880226),(2291,57767572),(2293,6838846670840452),(2294,22962928651278),(2295,13449243309435966),(2296,7191382287799428),(2297,26267918594622),(2298,34291155631),(2300,33200091796),(2301,6836922120737924),(2302,5588619561984085017),(2303,1792258112351080090756),(2304,31863166629),(2305,17075377129621),(2306,66940575),(2307,4477021460658232),(2308,2310108442728112184),(2309,7047339814490758),(2310,57753236),(2314,31595798214),(2317,33618519735),(2319,17625667178168),(2320,13449243309436014),(2321,9024747865200287),(2322,17626476148383),(2323,7047339143139972),(2325,7050432593597062),(2326,17548210693279),(2328,1182847721010469317140),(2330,109243),(2332,66942647),(2334,17625670832793),(2335,24206458789453),(2336,34421661289),(2337,13449243309407287),(2339,53821076),(2340,17626477228782),(2341,6836922121267857),(2342,12667106699409),(2343,17556947710136),(2344,22967089928777),(2345,23384653361749),(2346,14868151087752),(2347,31998186697),(2348,17556546614959),(2349,109209),(2350,13483735240969238),(2352,1182883853432964804127),(2353,4602273061315110050),(2354,16313948932740),(2355,17625670316201),(2360,27971127435),(2361,2365605299661534495906),(2362,8175443316134564),(2366,3753896878680609340),(2367,34279889606),(2369,34426681007),(2370,34276210351),(2371,7507628783387807),(2372,15968867011720),(2376,11971017158466116),(2377,32805066917),(2378,13449243307570735),(2381,17618139181239),(2382,3500820990655270020),(2384,7047339142091398),(2385,27552717960),(2388,6777926045398510136),(2389,33473004215),(2391,17626476149935),(2392,14327544116451372),(2393,2310319753499799065),(2394,2310319755110411801),(2396,2310249386641485844),(2397,2236207379969595496098),(2398,105114),(2400,17063676541048),(2401,17063676551288),(2402,8949357888204312),(2403,23376050819604),(2405,17479212528247),(2407,4476745903534100),(2408,8737564460603423),(2409,8737565274337324),(2411,45664479764),(2413,1182883608655535579198),(2415,8738251657244184),(2416,15696548432533),(2417,17475986585625),(2418,12802256303135),(2419,12803068983354),(2420,17479207285367),(2421,27029230225),(2424,2310249382204698132),(2425,5001617740946975),(2427,17626473549999),(2430,12805221992591),(2432,25547325073),(2433,34410428063),(2438,25953123987),(2439,52765320),(2441,49888915),(2442,7364410938003486),(2443,8176613294420616),(2444,25550470798),(2445,1182883607418046020667),(2447,185125),(2449,27971632785),(2450,7047339126856216),(2451,27567399560),(2452,81556),(2453,6849983638758520891),(2454,3500750621911618697),(2455,6837403560780425),(2456,3500961728144154244),(2458,28639315078),(2459,6415395885439007),(2460,66945695),(2462,1922197201079376878724),(2463,14389802781329),(2464,4439931887864602281),(2466,29712021162),(2467,17626472488593),(2470,8739760396867649),(2471,24206458788425),(2472,4600510672747176580),(2474,4620674419198098594),(2476,16448965138603),(2477,16448964613799),(2478,14315683870765),(2479,12803068993594),(2480,16448427479207),(2481,6696314800198183),(2482,11284102795815),(2483,16655125669525),(2484,8601641915870372),(2485,7048439730082438),(2486,4620674282298642576),(2487,31181557805),(2490,31326309001),(2491,8319617180718756),(2492,10351221367918095),(2493,6904025800270454346),(2494,24206468493392),(2496,24206459838025),(2497,31328406153),(2498,31058927306),(2499,14594338760735),(2500,8739768854966348),(2505,7222133280271),(2506,701860601838072763396),(2507,32123213455),(2508,14389802781321),(2509,4187376536704610473),(2510,10280714513697293),(2511,7634449879053),(2513,3523669570886154),(2515,8775843361131652),(2517,223),(2519,153),(2520,11566118412328),(2521,7189176126840360),(2522,7258857692533897),(2526,15968867010696),(2527,16313948932745),(2531,50691241),(2532,15968867011748),(2534,20218434833935),(2535,12674015933009960),(2539,16447352950406),(2540,4367733624648847527),(2541,34290881177),(2542,7472856571357248),(2544,12530342776463),(2545,16448428265639),(2546,11978435262510),(2548,31320526473),(2550,4582212391654687295),(2552,16378768200327),(2553,16036109831814),(2554,2165429058339360262),(2555,6877862960653),(2556,8046094065165),(2557,25952349871),(2558,50688063),(2559,17005032066697),(2560,15691170269833),(2561,31317904009),(2562,10915890115400217),(2563,6062590094759966),(2564,6556273527836837),(2566,15897598187146),(2568,15902169204872),(2569,6766965559427112),(2570,13215385843776),(2571,8809174864835733),(2572,14937676148402),(2573,17475185998879),(2574,3356247718274300461),(2577,16314620021413),(2578,27835850385),(2580,50688129),(2581,47278238288),(2582,34291184366),(2583,4583130353959238725),(2584,3826243522003241536),(2585,34410428079),(2586,15968868061832),(2587,13426109218841),(2588,34425111209),(2589,17140997254809),(2592,3772092912580758660),(2598,8319617180719780),(2599,34410426031),(2605,2310249455769659924),(2607,17556947698329),(2610,213),(2611,65367705),(2612,34276210354),(2613,53839505),(2614,49901633),(2615,65372856),(2616,25949978257),(2617,8317005546682424),(2619,33337213057),(2620,22962928652814),(2622,8741420821203092),(2623,41756302),(2624,25953123993),(2625,23532479111),(2626,10878116200984),(2627,28507738309),(2628,15966182657160),(2629,2310249385299310100),(2630,48062111),(2631,3753832705847534212),(2632,2292234983700726331),(2633,21),(2635,29035410070),(2636,17551302691985),(2637,27022144148),(2639,7191378908192300),(2642,27836125871),(2643,17625666924728),(2644,34290103983),(2645,16040145816196),(2647,5215338674550832),(2648,8598475693652016),(2649,16929735394966),(2651,112779),(2653,133),(2654,52777625),(2655,6795940444041697372),(2656,17626474054327),(2657,1182883607418046019103),(2658,25814915097),(2659,23376993233476),(2661,48318100),(2662,61954729),(2663,88739),(2665,7048441742037636),(2666,16311525660298),(2667,16315023723157),(2668,27028435601),(2669,52784793),(2670,1182883855495896014910),(2671,27824827537),(2672,7085412153373329),(2673,12528191086646),(2675,65355417),(2676,13378874284209709),(2677,34276208823),(2678,13449243308357151),(2679,66945720),(2683,50689719),(2684,93843),(2686,45664479812),(2687,34276210359),(2688,8671741968487078),(2689,4006810749039628455),(2690,2256100633561035289),(2691,64072393),(2693,8354457685674120),(2694,8986266843054754),(2696,17626474054331),(2697,15761772471954),(2698,34426684091),(2699,4295673070035752614),(2700,16312200418959),(2701,2032896069147661767302),(2702,66945719),(2704,17075377134292),(2705,16796194261652),(2706,28329627394125),(2707,66945723),(2708,34556158606),(2709,17684168254094),(2710,3754291408354747012),(2711,262947119105487586170766400536),(2712,16655125669531),(2713,1163494918183321801921668),(2714,1809793274754310063010836),(2715,970295056187289522180),(2716,17557085608657),(2718,16311526184586),(2720,52769425),(2721,34290893487),(2722,6132957785691273),(2723,17688741645454),(2724,3321064861379665544),(2725,3736100264967216262),(2727,174927),(2728,8811378329097355),(2730,3138040004188306711117),(2731,3507191623460580272700),(2732,8742039296493716),(2734,6777925769841639991),(2737,17626477223095),(2738,34426678959),(2739,34291150511),(2741,14595962014357),(2742,14321487273614),(2744,8175373521340552),(2747,14685849613542426),(2748,6849983638754591291),(2749,16315023724741),(2750,34288006839),(2751,8142873914863257),(2752,1848139587001627213881),(2754,9059940173184187),(2755,17623922348689),(2758,105147),(2759,31729223825),(2762,53813902),(2765,27560064657),(2767,53813896),(2769,4617676165975398925),(2772,4512205824618551),(2773,13449174320438815),(2774,14114521433233),(2775,34291184303),(2776,53828241),(2777,7470927861274649),(2778,15145852572333),(2779,34555140804),(2780,1201790395014625856402575),(2781,4400306915498024968),(2782,8742042127143080),(2783,17626476174523),(2785,4620674413153048202),(2786,17557083487415),(2788,17273598859435),(2790,9024343486066841),(2792,78469),(2793,4257884219280223783),(2795,17273598334602),(2797,9293627406424585),(2798,54368941),(2799,19661703626254),(2800,12805221734031),(2801,4187445528637297316),(2802,16105367754383),(2803,8953894181072926),(2807,6907566392113193),(2808,11565311006345),(2810,17475182064152),(2811,16317833628297),(2812,13766481745545),(2814,4406377435930680),(2821,16040144767620),(2822,16034633436815),(2823,17626476960958),(2824,8246431608559242),(2826,17625668504248),(2829,25146769049),(2830,11841668984876),(2833,12661714876464),(2834,17626474049183),(2836,128666),(2837,251),(2838,2365479023087820298385),(2839,9024343482935992),(2840,34271477393),(2842,8737564460614188),(2843,25144671897),(2845,17142332607624)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33537,get4 s33537 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33537 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x319a4d26bd55a26b9ee1698e00a266a00d696cbe638b8cad26bd55a26b5a4f1339c5568cddba751a14e73649af26b9c39057c15e555c91e6c449ef73c9daa2a09dbd158d55670e9f0e10b9ee1057c06a6c48c7a0d493ea3ce89ee0fa9a4e1cba13e6988dfe0748a5a6949a5a68c86b235e85621338d120575a630fa8f3a31e83521188ce668c8d1235986b21589a5a133815f7b49fbe0579c55696ddba74a9d468899bfd68cda327b849ef4fa806a6c48c7a0d4a8ee6949b1227b8069694cd6644de376b158f69158c56244d84ce69449ef31e89ed694ded21529fbd693c53a16a9a212e0e3762e05a337e0a01a8899c7168ad5a23e895b1339e376339446b1bb8469229c8a632f59fb3e8956967ac6b216e9551158dee27e08562806506b8039b027cc448741a9ee29b2a0110fdc3f61219ee1632ec56a165193313855614098ca46485cd663c66a21d54075018f8964cc5ae23851eb47aaa22a60919d47ac58247a453f14f9b45649ccb65ce464b192a0127f9843a71c441b1069e8671c842a80449db27687c29ad591f114887d646dc727809fe6802a0123a99ecd642e00a241a0110adcc6e1128396004807e0ada7e5641c44a2518076a6958cfb068dbe32a83568c79336ab1857a6de50434109149617c076028848eabf811d5b5e74e22d4f278748f260f95633193951d38fc54a38f9025578c46621f55c7b088875339cce63da415f024815d569d3ea36c9a2147bc56e9fa455f02791ed14ec53a157511733f911604955976e48f9a6e3557f5598f9a55a555b69884061009cb9555d55610083fe725555771c840a7f943f712183f67a1553b0249f69528cb362cfa1b151bcb7a55f54236ba8f9a6b94dc72f4807637189b9257cb3e257a27a69d540732d9eee12b51eb32ca6c247a83dd4f6cee22cf812547ac0265a091e94eacc6e3b5537b628a3894cfc0ae50852a32f8ac1e3154caf0d48cad46dcfa64f6519b6d39cfd463d1b673f5173835a14e7854e033809cc1457d15e45c517f391a21545ce0b22429cb1457c8fe2409cb9453c6d23b54c477369dee78590ce7794be32f88fa2642436b3118e920daa2ed0f6c3da0f58bfa004839544fdc6e3b5513776e9d2a1589d4540dd0364fa50e7b15aac5437c24a8db50d79d79cfd32bce6e9248ed690f8cbe32b50cf3248c46333a63e9ce4d3f3cf8d3e92450b7901a6d140bc3d60f68026a064f8b3daab7eae44f7364cab923dc4f5f3cf9a313c6e94e0f94e03715a14e7014d5f1c0a94d314ce7619a8ee12f8d9263e5990519dc6763e88f9669648e32e38bd244d8f762b7aa051a6ca1e40b8a61147c8e229841636d49b366d78aee6d6407b7b39c7101ac07a1a6806a40d8161128cc9233342af025a7e901ac07a058891e128806a376a00e805869a01e816233f8c5280289961478be20ab88720768dda4848d9633b8c9e357a01e9318612a574be30ab81650fdc3f671c469b1a6807a24781611a6c69a128a01601a807a058872e3d7a012380ab0e296a1b68028be23158c3a3c69d7278089a204ca746331a7113d7cbe2147816231b93ea8858e7a3768f5e1cb4f1b3a39cfa7b8841271c4ccb36c93e91a6e176128807a01a8cca1a681623c6a01e3208f8a0bb4f1b804a0163a68f1a6c2872e380a012ac38a5a6cda1b6802885a2419fe61169c711a6e0163768d0680381621189c7242d869a2f850b786da00a26589026c78f9a6c8451f0d4835a147508700980160485073390836d41bc49e8fd506b41a83ee1019eb141ade5e1079f35419dfb214c9f31410d68227e503f1f389f9395c4c212c48b738b8ee1128c07a12888b605882ae3808a525908c533218e55312c2ca73f4bef56d8f8656c48b7128806a01e81622f888b636c8da23148c4a896911647a89fa00980160f78dc604881d62fba6d9371ce6e74c86228ae4bef36b8dda33f8dc686d88722fb8326555955e93e9559312cc5201a88b601e81621288c4a40dc2ee3fec62a4cf4c4b36b811a39b8be2058835237691aa3d78dc633fa1b636b811a0d48c4a4708125371cdae046835233b8ec6181a4c5314c06a128807a0588be222d83523688d3a36b811a81a48b701e8162247807a2f88162128806a22d8e023feab0e0598ffe2918d3a3148dc6162903620f8981314cb3e3144fff2aba36d3fec07a01a84a222d8e022f8816286d88723ff8a4e05986ba3fe903282d9daa1408c8940de09e82989a276950336d9889e6c14c8b322a0b13ffc9823e88f965944ffb35f89fa0bba38a0818bc62179b666c1a1963f6dafa3e19af5322de0e9c99f2d22dcbe234e81620d48c9e3768cee33f887222d816651d8c328c88f5e3224fd36a398353d7c2ee078862a3c389f9322c9822159b06a398ec61878c8a6d98edb28ca0ad389e7b673f4d5f0d4a2ed347ce761b4a2b9314e94e188a32928be3f684e4a032178981274e3f60cc49835719605183e63273f44a301a807a128860e0588be21a689823658db22f288761f3a319) (ReplayFast.packedGroup 6 0x26b895e2f8847286d8cae07a8a011a2c72a01a806e3748d269cb868a0269b120d48c7a01d83964fa947635e8b0e4dd468b01b806a37289ae4faac762f8446f1ca816a01a806e3748dca167858e36d811a2718d6e35c93ea059846e030809a057835201d88b63678e6a116870691e8ee28ae8ed62319b062b89b6691386163228aee1a2819a1d192ae3f449c701b8db60468daa1ca858e14b806a349846e6c4835231e80760e5a06a569446f01b8db60468daa01a8dca34989ae271835211b8cca01b4caf6989d71322e0a2769899a82749c701a806e37289ae11c8be11cac06a01b8dd23728d2607e815e0d48c7a271851635c93ea14e81668c8867636787068db872a2cf8e2e8ae472b1ca903278349c701a815e31e835201b8dd207e8dca34993ea35e89c619d853a12d9e5600986fe4dd84762c3c62a44f49c74fa806a0578c7a0d4806e37481fa3498daa271807681a8395271c06e01a8dca4fa815e0d48d2637481fa36a89ae11be06a2f8415f01a806e372815e11b86fe4fa48ab80285467cb472b6c19b6640ca1f68029daa7cb8da682c47133e194551c1cb363908ed1117c2ca49a42bf1319fad07ec8922258b0d057c06e01a8dca1218be101bc15e01a806e07eaa220af90b284a42bf01a815e34b806e07eaa220af8d6e0d68dbe44d42bfa8b87e212c41fb057806a07e851631e806e34b835a158834a35e8dbe005839616a8dfe296872e1bf8cad07ec06e057806a07e813e1588d6e0d241fb0af83ea01a815e01b8d2e0d68dbe16a8dfe1178a5a07e8d6e44d41fb1ac8d7a07ea6dd117c06a057835a34b806e36f85aa11c8dfe1c18d6e35ca3763da845e8c747070d68d2e36f85aa0fa86b20d281469b7870607ecc7207e8e9a746470795e8d7916acc6233942bf01a82be35b806e057856236f835a34b9135158c3f6a3b851f34f8586b0743f734b835a8dda6aaadfaa310afc06a057806e34b835a1ac834a00f813e0af83f63158e9210f81fab1643f7121836737981e10d2e2ae941a9a90afcdbe057806e0d6872e10f848667e955107ee6de30d8c72746906a07e9ee28069e0202591ed07ec4f21ca406f01a815e0fd806e07e8dfe296a40107ec2be85d82be0fd815e01a806e31e8d2e0d693ea51da3220d2845a07e434bb1d93e90afc3f6057806a01b851631e8d2e0e5801601d89ae0afac228b895950afc3f601b815e01a851631e839601d89ae04d41fb271a06901bc3f601a815e34b806e35a8d721ac8dfe2968a5228f89b22709b7211a851e11c846e07e870607d95c507ec11a34b835a4faa3221c481f68aba9aa4d885b29da82e28c9a1322be8cbd07dc026950406f0fd815e0d6806a37f8486147847211b88aa130834a84f8a5e074a77e0af8366322856221785c63a4870a1b985aa420907e311867640e8fee04c849612485b201ba1da996881a78c81f607e42bf7b89e868069e020afa0090d2c8aa13083f6147846e37f8b8a1c287123a4834a2808d231219ee27a190ce804434b75c8d220d2867623c9cfe2178a6206d85a922ac06a0578d2e35e8c72147937622a506b75c9d2a7b79cd922ac3f611b85631bb93e9147c3f612195961688be10d2c48675c9d2a7409db23488349117ccbe249851d0fdc15e0fd856201aabee1458d2e3798a0e28e93ea2e2a54604fac22a6a886e117a18e181a2de22a4a3b1458c6234b835a3408cde8c8839630ca2ee0058f0ea6a456301a83f60578d2e3189b410fdc5620fd95e2057835a01a8d2e3798a0e318856228e911641a8cde30ca32221f8ec621d81e2883a12a1cf8736387506b5658bda41a51170fd85624458b8916add7276e9d2a16aa1e27364a3b15883f6578806a37985620578a3a79695595b5c7c21f484b1556cd2e5714a3b01a955a15883f60578bca8b08a3a0bb82a621f4a3b34babe2049ac228ab8a3a9da85b1556c06a31893ce0574787217ac45158d3ea0fd806a0578d2e0d68de63378a721589baa41a87865568d729ba8166af7899a16a555b01a8d2e3188d7a3798a0e0d689bb078a57a02686611e1ccfe6d98c623798a0e8c88d0204989ba2d1878601c955a35c8a32059555b3798a0e3188d7a44fcbcaa8d45ab75c9d2a0fb9d0111adb9e6ec84f26df43f711a83f601a8de607a8d022aa45633408be111ad3ea11a83f6565415f555815d08ec0765b5415f6c48562057806a31e835216a8e6e08ea13e10f9a5908ee4922e58e6e2e380763718462116a7b632b98da913823916adb121588076057835201a947616a809a44f81d237f8d0233f8cdea0181224ef8e6a1c08e46ae6513f026947601d8ffa22d80760268ffa116913d22dc07631e83520e5a74e39a88b53fecd0233f811d158c15e6c4856226bac763fe45ab14e85aa19d4ffb2f8a4922a3cffa4074563057806a6c48c7a0d48d023798cfe3378a0e6cf8be26d985621878ec63b3955a35c816686da2462ac9b0640c8a8e1009cb1556c61e2f886b2863a2462ac87021709b067c989ee)) (q (ReplayFast.packedGroup 6 0xd2c0620d28d021cb43671319c710d2d91e01b415f0cf98f1018c8aa057806e01a834a13d8dfe29680620d983da6c4926e40b43db31e83da35e8d2aab1434b22a8dbe057806e0d5806a018aaca0d9834a4cd857a6c4839600480760f8a546105cc0e35e434b2fe8c7a0f89b1200983490d9c8aa01b806a35b8dbe0d59a52018c06222a815e01b806a10583661078dfe2968a5e4fa8be224a894b31e839635e86d225246536939bfd0d9c41601888aa057806e01a8be20d98dfe297865224ac41a0288cc9194c06a01b815e22a8dbe01893ea0d9835639a81d60288239105c06222a815e01a84161078dfe29686526c48d2e4faac2a35e465301a8c7a0e580761928be1107c36601a441701888aa36f815e01b835601a8d724fa8be20598e6a8ae8416194864a3b892469df8b3640c841e802441701a80624fa88aa36f806e0d58e6a8ae8d72059815e2f88d6635b8caa37993be07790729ba903232ba06e1059eaa4918b467f3406301b815e018887e6639ef113dccaa379a249018c0621ac88aa057806e01a887e24a8dfe29684f631e839635e86c6252c01230383e124accaa3188de62f681de16ba8069f4a7fe29c9b7219c86de4368d0d018c8aa057806e01a887e0188dfe297892a13dc4f66c4492b8d59246075406335c8d6635b8dbe0d58caa3798bda30c81de16b8a769baa7d29ffabee8aa867234388f2252892a2c09ba26f99b8a6e09bd26f3806227a899a31787492f6cde63cb81dd27ecd2e1458c7a79549bb01b84f6555441f82c841e7aa48ab057806e01a8cb277d8dca37481de0289bf20f88db21609b1222da89e4fa45d78079f0a7ae407b01e9e01057c5d6057806d217ca3228a9acd131dc561319c1d0afdeaa0afa009175c5d61ac885e01b806a21f88aa111845679a8dfe34b8a5a35e8c0231cac2a4fa89ba49b8cf526ec3ae941a6d122ac06a21785d61ac83ea077a5463798a5e11ea1b631e93ce11bd91a14f846e24788aa3a988567a68c423358cce2418c8e730491f2479da9175c85e77d83ea01b835601a84c235b8d6635c85d61118456043a77e21f87861e0913626bcd724fa816639aac5e40c478376a9eaa82c878280245d701a885e01b8d7213083ea0778de6297847a86d851664685d621588ab81f9d969cf9fa5175c3ea6c481de1128a5e86d991a175908241e91823f7906268c8e0222a891e31089069e7abb6787491f82ea73e7eb48ab45c9fb5217cfd201a4783018a1c51a3ec2a6cf453b1609b1112cc4426c44487346806d071cd1a79a415f11381d501bc68e057806e36b8db221781c66c49cae01a806e0719b1237284861a3815e36c8d2627e853a12c8782a8a8e261cb453b01b806a37281c61219b1237489fa0d6885e1a3815e4848da236c8d261308d6e35c93be38ba3769e49a2a1cb8d3e3a487062478c4652c8da633988a9071c85e1a3815e01a806e374921236b8db2349835231ea2168dd933629d853a07187e626b8dc61cb453b057806e0d4806a31ea21629d8d2637492128dd885e01d868e36c89ae0e58dc6145853a39849af01a806e374815e0d48da2484885e1a38d26116887e26e485f1a3815e01a806e374921236b8db23728d2626b885e11c9b1248889fa350a72e35ba37527ec15e01b8db21a3954e36b955e01a8dd237289fa9ac87822f699ea97995152f6e25a55f49fb1308d729d98e2d217c06a01b8dd21a3815e4848dae36c8d260d48c7a8dd93362178d4207187e62f69a29217c06a31e806e37289ae1a3815e36c8d26217954e14e8516795485f057806e0d4806a3688dd2484868e349885e26ee06a1cb485f01b806a372a5111a3d066057806e36b8db240e809a1a389ba6c4468f27e806a31e868e41980760e5815e01b8dd24848dca40e809a22d85162174ce78939d2927ec15e01a806e3749212339887e0d48c7a3c449c71b7a9d51a3c15e01b8dae36c806a372903a1a384726c480de26ec9fa04f8862073468f271815e01a806e3749212349835231e9066043845a1a389ba35e468f01a806e37485161a3885f2f695a51a3c06e01a8dca31e8d72145815e0d48dd24848d268dda49e9338ae2185868e2178bdb2f68d21217c06a01b87860578db2374885e8b39a19217e00e7cca072817885e19199f1419c06a01b903f37481e9271c15e01a806e374887e2718ce540ec06a01b8fd337481e138be00e784a0c69c99f31143c1321434da71518c4534fe0127cd85467854d23419a00d339db1221d903e0784ccb17e82ed2c3ce6e6c6472b0d68d36826906e205468b8319cb6241a0ad057c15e1ca92b21ca806a057806e3748b8a1a2887e271c45a07a468b01a806e057868a1ca491f3489d711cac72a168815d1cac06a057806e372959624784851a2cdca9e445331339dad11bdfb61339db1057c06a01b8dd2372872a11b868a35b8d724fa947619d8166271809a057835214588b639a845a8ae8ee29cd8b3632b90327cb85327eb49c735c81664fa8dd23728d26) (ReplayFast.packedGroup 6 0x93380ae01e83a62cd8b3e2b78d023c9844621f83ea0d59b1234b8d9284a84c235c94b2105a44e05f802291283da82c836a7aa4417018806e01a9b1236484c20d581d237f8786410878251d89ad04dc6fe04d43db40c81650e9d39e3c6437b45786890afc51636441c740f806904de4ce3409c6e11e40b71949c7101ec06201b857e04d806e0188592166857e0d5806a26e807a02d845211093eaa3b8f7636e8ade2bd8c7631c8d6e25686b213582be17591b63a69ad502dc06201b859a16489ba01e835601a80b611e8c623798a0e36e93e902dc06e0d5806a31e93eaa3b933501ec6fe01b80621668592b0789ba01ea8da260407b01b806215f84b201b806215f8136068811a164835601a807a36e8c7aa85407b01b806201e857e04d80b64fa41371119b1102dc06e0188592166ac1e01e81a2046857e0fa80ae0d5813602d847a37f8a5a297816686d81c699a9031071c91e802413701b806215f84b102dc3ae15f9e966c4407b1648875018c07a04d806201b80b66fc9bbe32c8cba071837a68893ea14f8b8eae1abe251cabf10dec1c601b807a04d80b66fc8cb632e8cb20289bba6ef8062874823a049abe22cf9b12ae18c523b88be219d856a0de8215071c06e01e813602d9bf232c9bbe018a9822e29bf232d80a26ee9bbe1b78f264f640b701880b601e806e1119b1201a806e018813601e81c636f83a6028844e1158f26b0a835634b83668c8a45607d8ee212fa2ae2cdab7e35c9b0619d9b66059889e783a0ba155a0090e9c44e111886e6c480a211384563c984460d58d2e87b8366905862d071c06207180b702d872d071c06a37481fa01b807a1158136111844e2288cb234980620d59f764e7a43e071a4e66c4968217f86baa0c8a121cea1fd071c8a28748d0a07d84be6c440b701e83a601b407b018813607180b62e2807a01b872e39891ea14f43b72fe841502dc1c601b806a018813601e80b63cf83b668a853e439919d0edc35636f843e238a8be47a853e58c833653a40b736f83562aa8bee14f8d2e27e9b6a1068caa3189bba6dea7b229c935a00980b617684be3b08eb9071c07a04d806201b835601a8cb29f183de00c81c63728b8a55f872e1068c7a1f641c701b813601ea7c6018806a372a1d207183da6529cfd071c9c61b7864a2aa407b04d806201b806a071807a1cb8b8a398a982a88853e0ed9406145a77901ec1c636f8136018806e0d5806a01e8e6e924ab7e2e58d2a3c08ceaa1c9a2a37f853e3d784be35b8d720d293be0098016b128cbaaa5869a29888c62c38aa2407407b3a481c636f83ea04d806201b835601a8bee340853e37f841e11b8a0238da2ae4879bb66ec9e02806a01201e801615ca00a8018c763ad936111bcd0213085162809e0271c9d72804850e7a1441f34b870ab0a886e11ea3221458ee238d921e35e8ad22b589c24d841c7018806e0d5806a3498cb2071872e37481fa81a43db01a8dd23728d2604d80622579b662809c7289aa011071c136018806e01aa8722e283da1ac8e3a07143db372a8690edccaa11283e66c48026a9e421719c82150ded8d26ec434b35b8d660de413704d834a018872d0dec3560efa1550d2c13601890b22e2417b2b78aa504dc17a01b834a04d837a028a1d22d18d5e0f8437b01b80620d28136028a37d0d9ec2a8c8a2b90afc36613589060af41370ed837a0d2817a01b81361069b1215e92a104dc17a0d2837a0ed8dfe018806e01a81362a3ab5d04dc136260864a0f686b2252a18e1708a5271c990a6d943db1878d721458ffe16b866a1178ee60bf8b721a643b70d2aa8605e80622aa841a68486490dec34a05e806201b835601a8d2632c85963748db207ea2e204d841a1928c7a1878c328c88706260836235c8bca86381c90d8c1668db8cae20f8c890d2c06a01b8356018817a0d2836236f844e0ed868e0e98ed6b0a84460ec9b1234b857a30ca322390a47a8ae9b666c181f6915837a227816635c860ea6a437b280a0090d8c44614e434b01b80620d8a8720eb837ab0783490dec06a01b835605e83b60d88dfe36fa8720eb83ea15e9b1231e84426cf8ed6117837a1ac862a11b82fe26f8a9a43e437b01b84420fa80620d5806a35c8e6a0dea2ba8f88a026464363a1c806e0eb806236c85960d2c9822809a8a801878a7db417b01883da1cb806a3728dbe0d28c6201b8caa018835633f817a02881269f48ffa1ba94c601d9b1234b857a30c8e1a0d8417b018806a3798dca36f806e0d583da10f898233f9b660d28136318852e10786b21709e028069c72891a00e75c813227a808e013a18e05e9b124008d2e3fb8d7a2618155107c06a379806e0d58dca36f843e0f680622608cfe6d9834a04d8caa35c93be39a8a7610784c615e85166da84f63b18ece199867238790fe2e5aad913dd072281aaf689144c70599b6616b9b1219aa1b621ca24640c885681b441f6d9a7e6004a4ca280a2450f6c06a372834a318806e01885a22e298ce1f89931))) (q (q (ReplayFast.packedGroup 6 0x1bd8b361a58b7e8e2a46a8eba8d2628876e0cd9812601934a6024bbf0cd95212dfc6ee2cd86960bba46a8eb8206a348b7e56583365eaa5e25e94b7f2df8bbe0cd80fd2efc3365fc8ae66234b7f3e6833697898862b497ed2cdc6ee1a582ee8e282062f186f28eba8d262889ba1db8b365c1970e29597012cdcb36978969a59d96e62b597912cdd6725e296962b596e12c3e3aea344af33968b222ec866238c8aea282876a8deabfa3458996313a56242e4aeb3968eee3e08e32a5fa5512b9e80a1ed90aa9214ad7095a29a62e4ad3a0287b642891f68f9465b0e786592b2de8a71c415b05690961794aab140a00d2a6d8223e398292a2ca8a14a4a8f00a9b992a2c38e5218c3108fd53e548954208f951529cca22293a5b6360987508fc6aa95440ffaf38f9a37040e72ce823e03f80e5243e196920890d1e3e1b21e38631285c35e8e34a136b19abe3e19ac10d2c7de0d24a070d78c0a0d48c2a3948631280ce722a249632589651271ccfeac349bbafa8b7d26bc34257e496f3e19a6d1c4c71251743631ff8361258d5b2592990e57a491f8c2891d17cc5f26b8491f21c87de247905d252cbfe0e38d6ea26492b56c956aa0295cd247c34a066838aa9548033048c1aaf18de2a26436320083621d442f391182f1071cbb6444412707181250fec3fa43348e325da2dd231c1fa99e448728984850adc6ae0ad406b3e08069089c43608948b702a8fe9123c44612348ab2bc8ae921ccc2e73443d30d683d121bcae665c485736f91c9104c4127b9483f1049ca5201c4063ef47db3c38cea3b7479706d811a654478779aa9aa1424063018a0211e0cf7e01844c749b8812131470b28c95f11c1cdb628546673bf866503cc26208c868a1b3a9f20aaa3f2a5980f11bac33660346d736da26d03eca5e03ea91d1aecd72acfab2a296a27d166c33a166469b1dba6011a3c0f6676468b098996903cc26a03c46870cf833661146773ed937519cc2427dc40fb29780f904de13a04d9d1519ad50e0cf9605199ca228ee40f38afa23e03c46633bb8f86a828069192c6fe3928cf9166c33e59843bf3ea8e6e1bf859a1648d024ba8e4a92793363d883bd166cd02166460f08c901d17fde4680d8a8281345db2c2a7b90a8c2a207545d73eaa6b23d744d725b84d516bce4e2cd8ed1166c6ca3ea9376875a49e4c38e463928c6a16645a3391a435166e2160efa491164cfaa4dd45732cc810e3eb8d06258a91115ac29e8cf8bdd158c33e59e453f38c832508ed4ee1a8823914ed16a0c941932f28191147c24a7dc445339786ae95c42f39ac9d3a2bf8f89064ca5aaca81ea06486620bc8242114450f0c98e22a8344d736b84d63d9ab7d05ecdb21f885a63ec8db28fa87e29578dba2dd817913dc7e24c08db216944d736b9bc293f44872278bb612144c79ac8f7112cc89e5cb448723390f50efc3be2f9447b38c8bba9548686995431b4ab831902dcbba02d401f7dc801e2e680124f5446f0928325115c0a2048401f7dc8b9a198801e4f54453088a661072cbba6258a86081889a072441f640816e5e8441b599973d105c13e15f8ac90e9cefe8d8431b0c69b8669b436b582812704995290c6cf520c643639cba6310d2e626752431b6eb97fd0adce5e8fe423b397916a073e35a0c941c71e5a31504dc27a20541271eb95d502dcbbe076407b2eeaaad01bd8366118d825fa406b2ee8e322c491d9018c06e01880ae01a807a3a380b6071a7c26ee81360738dfe0749b120c6933e8748a4604941cf8528cb602b9bba9f08e8e08ea7564fa8b8e37f81d261741c701b806215f9b1201b806201e80b604d859201a81c6ab2992695741c731ea802359807602b83564fa947622da74e7a586d27f340b701b806201e8e8e02b81c602d9bba073841a3158be21479b11073c06e018807a3a380ae02d9bba9f081c607388e219a864a3668c55073c06e018807a02b80b66eea7c207193ea2f886d219240b701b8062164857e071807a3a3806a6c481ce20193ea4a88e7602d86d2347a2321929b66379a1b28918a0626040b707381c601b806201e8e8e201857e6c483ca4fa8e7616492a201a81a21b48d1e88c864a6d98de686ca246281834a1ac80b60319f262d182b50d2c1c651d806e0d5806a3598d724ef81c6059947601e806e0188e8e4a893ea0d5806a192836641c8de60f68362217a0ad073c06a018806e15f9b1231e8592071807a02b83565cea7e63058dba40d41c701b806201e813721f96b221d407b01b806201a813601e8446113887e0d2407b04d806e018806a071834a07381c601e806e018806a6c4a12a981817d073c1c604d807a018806e01a81ce0d2db120c6cd9235b93ea4108561073db1202ba12a04fa6060738a4e0c684521b5914a37f431b94daa91071c13607184861cb41c701b844a01a8c7a04d807a01880ae12193eaa3b81c637f8a5a0c68d7a3038d2aab183e50c6c35631e9336359834a8dd831ab14aa7104dc06a01b806204d844e) (ReplayFast.packedGroup 6 0xe798a62848a021c387c203fa7f621f863e1db89621968a6e2f188ae2cca96e290833654c954654792163bb91d215d892a54d4a432cc8a6e53f920a53a94f254491d23bc8576540892b2528e8a39f465b0c9892a0cd865a551492b24a94e9284c2ee2848d7214a9642092a1b1284e57a2e68bcaada4a030e780fea754963a6d839d237d62e27c961d234c3ea237439f234839d237c6a60319489234c0fea37470f03f88690e7e8ca0e7865f3df80fe21f465b5b29349143c0fe1f288690e7c39e572839e592a75e03f8a06234839e196950aa5d927a0d2870e143865e4d5465b0e783f79d7a5850e7c39e573839e23488de25880fe281a9760c995d248f834a1c3959e56e865a1ea96c90e7c8d22378962a5d80fe281a75e1ab83f64a0834a1c3839e197c80285d43f723488de25883268bf91ba8a986ae2b180fe430886a21f876e1f2880292195ee0fd865d258e75e5438ac69d780fe21a876e1f2892a1934803252837620090b6a3e492b08f951224a9a3e53c48df25888de2f649639d788d2543a58a71080fe544a7fa2ec8eee8ee8a22258a57a35c946d258cbb224ae3e647c8cda0c994fe38ca5222658ef9237cbbe0c986aead448d303fa9dd1e7ce323be472703b88dd18fc892225811a4fbaa8d07fc63e07f86311bacb3e28042b73968e323aba3e50a7cbae904423f2eb8baa07640ff0a780fe08fa8e20bba1421bc86eea5d861e97e81e276081d508fc6ee1bd823e55a823e03f829e1bca9760ada67262986f24ce86960e7d6521ba896242a892908fc0fe629829ea5d933a99c8696130823e0e787264d0934663998ea638834a63093491c9d8a61c9865e559472763087a221c935e0d2465f0c9934a55b465b0c995d256787aa4d2439f0a780fe99c8ac61bca976130823e0ad98a64ce86960e78b8a0fd95ca02d832696595d2570959e2828aea2659a3d0fdc3f6143d64e2b995ad0fdc25202d8e5e0c98c2e2998e328bf847a282934aafe91ba56d962e26298b21c986590e7c6961ba42b721c87de0d29d160d583520d685a66138eb108fc6f24cea6721a5882a28495e60c995ee2bc94f103fc6f61bb86f203f8cae1b186960a7823e1bc80fe0bb82060ad979e332824a1879c4202d852a35283f619742b708f80fe1bb82ee1bca3ae187862614a82b67ca423f03f86f21bba76103fc6c608f86f20fa86f60e782ee081829e1a58cca092a3ae1878626710852a14682b6143988a609967a6039892620986697480fe09487a28978baa96798aa98da56647c91f66158a223308cda8cb9019143dc4297283360b1978e5c289ba5da97865e5a5d2a76879e2eb8efea9aa6350e7c6c608f82ee08183ea0a78696130882a1bc8cca092a3ae187862671080b614a851a35282b60e7850e197cef203f865e29088d2602a8b660148d33bc82521e88e66234a485290d88ea2d9885197d676a2d9671143d662608982a6078a9a2bc439f0fa823e1bca3ae0bb8626187852a14682b63528cca09280b671082060a786960e783f70cd8ef226e83f61438c8a5c1450f1e78e66921a98647f8a2240a81e205aabbd0fdd792a2d97890e7ca120cd972231a96f10adcd6635ba99e0a791fa3ec933693183f61f881e20759d9a12f423f1bd823e550823e0cd8b7d08fc6f208f8f9a961423f33286f232c829e08fa5861b186f21a582b654894de551a56a1e8a5664d28e2233183267188b3254b42b71b186f23bc869661ba5960ad88762098ef22ec8b1e0cd951253f8a42a618cc22888a2a37f8db654042b71b186f2219a5961a58b1e0cd951253b8ad22cd8a4209591f60c990a23d2a6c6197423f33286c61bc8cb29618fb221d87e21db8cd60fa9522537951e397839e0ad98b246e97c284b823e143952d335cfb221d87e20cd94ea53f94ee5a2909e264a8ca0c94ccb0bb8d728e44cb31bc829e9af456b2ec8b2215a4caf5eb83365a74c8b3bc8336a2d970131ac336978971d314cbda5434c471ee934930bc7a21e695b52f9cc2e2f99f0279945372c4853530bcbe670983ee7134be77239f027a846eb54386ea5424b37544950e4d295092c3e38a8eb98a10a7c29e1f184929a28746182a3cd2b4d4de53ba28e544429f0a78ad21c3a23e4a04ad31bd8b360a786ee6298b0e1c3a23e43a922648f928e2b492792cdc29e2c386f6629a9021a5933a1c390ea4bc92da4aa87b64d292dd1c3c7ca09d82ed1bad4ee54494ea0c987b64d2429f1b18b361c386ea1c38b222cd86ee1a582522c383365fd97ae624a80a429902255082ee081829e03080c698a81e92f6c336550470f2cd870e1bc97091c3cb362c38be62f6a38a2f18ba60bb82060b5a57a1bb86960958c2e1c396ea5a797965da978639991ae2998b0a42790a63f18cda232a58e8e5975a2268b3e33f9f9d30bcc2e1bc89b930be38a2f18b720bb8206a6782d695e86f25ba92ee5e5976a5e1a976088994662a8c175de975a2fbca5e23599952f9cb362df4bdb1bc96792dfc6f25434b37)) (q (ReplayFast.packedGroup 6 0x2348a7e1ac939a19ca25e47d914607988ca00e88d699199a9235e5d6341810e9dea64e8db48cb4e697c664ba9b25f5a2fe59641e71aca25e47f902a47c8eee2888e662c28baa29982560cd82c6930abbe43888ca05a8966aca81e63d399be04296bd19cd97665fa6465ef8336aa096ad0d2d57a55d8e662c28baa29986b289787a247d91fe98d914642888d62778a2a046922a561831654682ca284957219c83490c5d02a09582c60c589e63f148d72ea8b0a39986b21e8a636288a25e47c8efe2348a6656295822358a4254682560b1aaee3d34a431aca25e47d90a245186d655c8a139d794e6a02871e4ac95928bf9399263e75e5ad48d32c28baa1aca75e234898e4e68e3227c8a02a15a7022698a8623d889a5aea3025af49a7396911a336a2a646f89a523dca2238c8a666258a860a188f64734a033969152456a2a645189a72d98696954498f2638a029d794e5263e75e53988d20b2a2d620a95761ab898e331871e1bb886a1db88ad263c6b21aba5662bc9399234e75e23c86b226389a63ed99b60b2a2d628492b21c795761bd88d1284e75e26394e5280c33654649a7564898f2c28baa1ac939a3bb898e64b97d60b2a2d6a3899666508e661eda3ba8668a2299199cd263e75e64ba5a1036cfb64e686b221da8de4ac87c21a5871e2b5a66d007cbca296ab3e7f280da8a0801d258e6261e59d1524ee976850827aa7ca3fd24ac5d67f19b0e808492364b8329192cfaa4dd8f3e192917d247c6fe80048af4d293990e9c7ae0e9a335200e2d217a86d216086811f6c6fe1f6468f2eca9b9199cdae3ee465b850a66918fe8ca0b9c63e5f4938e4e283260b9a40ab189962196832a9a8868e00e465b196833e5b042e719696c2a6283260b9865b0c9863e5f49c0e05a938e4e286b2a7097e206799ae076823e86199c918fe75e67842e75b082e6672ab66677a9764e3938a1ac834a8f5939a0b2993e1db8eee95e857607642e7677863e66b8b2aa5d938e4e286b20b9823e0768a322f791528a983365f4a3d64e69f4a1dba486658463f18f939a297910e19699d518fcbca9d7a2c218f465b9d796c2a5d938e4e28b1e2ec86b20cd97d2629a6a20d2a3d60b299de6a0993e1dba57a3bba3ba0768576288a646672463f67897d115cda0213284fe7f7456b248893a2c044d728f84d5128c40e12844530d6a5750adc4ca73a8a82753419713e84e278e8a827e240ff144a05102dc0fe0ad887e0bba75ea5d824a21a8f7e3ed8fb2710876e02d80d69fd98a6081830aa67ab6209282229d7823e143833606597f6619988a4cb8e5a29c8ef6114450f5e392ee5e597865da96ea39698aa3bd8c15035c0b60ad80fe21a876e9d7887e3ed82ee0929c42081a99ead88fb23df8222a5d823e0358336065850e24789a6068a58260981e23968665143c2b60bb80fe21f8f7e3eca99e02dab62092823e081886a1dba75ea5d822203583360658fb6710850e96097f660398664cb8e5a29c9946114c1e20629875065c206ad8824a53698921c3a142297a26603ec18207840d74bb97965c297865da98aa5d68a5e03e81e25ba818a651977902dc2b603f886a1dba75e21f8fb60bb824a71082060c2a99ead88fb23df8222a5d84529fd98a61f080d60cd856a3bb80b65fc98624c9987e15d896102dceee02d819515ad88e621933261a865a2d8a3b5035c56a3bb88ae15c97825c892de5d998aa0b197562fb80d515cceee02d8e5a24a456b4bc972a59f978a5db863e3bc82c629981e2668818a5df44530adab620bb824a02d80fe21a876e9d7887e3ed9c42081a99e3ec8f7e088a97615c891e26981a207881d62888bde454a2a6200833615a84529219809200c63e96fa3dd15cc2b6ad882ee09280fe21a876e9d7887e3ed9c42081830aa678fb23df8222a5d85720cd898e143e142143a23e89988020609d9e078498f11497f2618980a4c9987e6239946258d8aa61c8bee614445302d84523bb81973968a568ee81da4c88195114d812114988515ceb6202da75e15c97925b992de5d98eee96fa3ba3bd8a22a96977515ceb6202da75e96285723bb892b295a3ba07692da2888a2aa974573962970e5e2976e62aa5725d786aa15c96a1237c6be4d245730dd977215c898d22bd67629596711c3db566d898aa6ce46db2c8a6f9197e34ea5b456b030986a604988609498aa15a985a1a9810e5ec463f5ca978a5db967e3bc82c62998b0a62a99a25d78a4a5df41a30689ff50fddabe6b09aaa6829aa26ada1e65f643c74c7ab59035d6e603597750adc0fea3782b50e7d63e0f142b70ad839e62983f50f1c3c6a9942b7197839e62980fe9fd8a120adaa3a8d08c521b6896208f95b258a965258688ae57a42b718f8a120e780fe9fd98a6280870e1db87c20ad98ae2ec88de0cd953254b954654788ae54948df53e94fe53a951253c88af28c9a3d196d88661692e661a42b72ec8b1e0c98e322378eee396a3e60ad8efa8ee91f23368a8623f8996583463f) (ReplayFast.packedGroup 6 0x149925a18e81aa49e463b0c992e64984573a3580b67988c1e301856735e8329148c4e606a811a0088042224803e00c94ca52f9bd62ea85225368e5a4a0a8d684fa16a5268d7e43aa23e4ca87be0cda5b64bb8a326a99479149c11a223889628fa219148c11a225889214844e706a811a225889213994ca1598523a4c9281139c1aa04688962248f9a3e194d2a4c9279134c4d26d243170c58846214a0790c5e0162109ff906ac4e60c581aa88f992ea1b44e70c581aa47e84e64bc976251844e71398316224811a06aa16a43a91fa88f8a4e2f3888ea358522a1d9c225d888224f8943aa188a3283d87b24c4452306aa8d613983160468a4e3078c0649c92ba28c80b60078fb635e92ee3e18d5284644e70c581aa88f941250b93165d883364b0431706aa23e50483160ce93150c5c1aa47ea23e0c5833a4cc431706a831688fa8d667f43170cf889204681aa85a90ea1e48f962c6a13e35fa23e2f38bae28c833a96d9292399a8764c141bb2c6a69d06ac1aa9d7935249441ab02d8c1e00f81aa0caac228b841ab02d811a2f38c1e224803e301803235e8bca93f83163ed81aa06e82ca98190c9134dd66ad19d8d0cac4d2148801d0c5c11a28f8db628342e715c9a027e884e681441fb213878106ac11a28f81f903cc526510801d00ecb1e95e82ee081a3b69188a22352946d007c01e9d7803a66d81aa99c959900ec3169d7803a03c832a0cf833a5b1965a0d8a40a4ce96ae1a796aa0b9a17e4e640f3a3280f10d2c24a2ada19e8ceaa4622faa2618e40f34e6803aa5d83169d782e60d280f2a35a57a9a88b9a0bba5a6081a3b628883c64f5434b0c5a75e281ac3a1bb86c64da40f30b9a9769d786b203c834a18f89f238c93969a8a5a518fd3869a8863d0d2d6b64e083369a897c503ce75e71082e6a5d834a9a8863e9698e3203c463f5ae83365f2434b225811a4a7a30e4be40f329986b203c8336a93aa1a5ab96be3bc82c666840f3a5da6a22ec965a03caa3a5ee40f31ac8e5e1aba41228a956100ec3169d7801e1ac93a64e896ce67983360cf97de03c832a0b2865a4e6996e95e82e638c803a67189f223599b90c5e75e00783165b3833e24843171ac939a64b832a0cf833a4a7929a539965ab18836224e96a65ab875e3ea8929079c1a207541cb226a98d03cc01e4e993a2566893a5f740db0b29726046a50d007c63e0bb824203c80da5e6a75e0b5801e0ca8b0a1ac833e4a7929a5aa94e61e28e66850939a899a57a1a3a2be06096ba2888a2a23196bd036e75e036801ea038329044d5fe210934903ce75e4e6801e0ca80f21df81121d795feb1a41ab0ca833e53940f3007832a660957a03697be0078f3a03c4113036801e0ca8f3a0cf81125ef93724db96ae55e868a925a171044cefe9d7801e0ca833e0368b0a2ea8f3a4a7929a59694e60b2a97624ea57a5aa996a5ae87a62bea3f628a8a2225f96bd036c01e0ce8329007c8d2036801e0cd898d007c112a6d801d044c0da2c28baa1ac811206a8e5a07983165aba9daa6191f2288939a3368b0a1ac8e3226496ba2f281c90c5e9ee00741e70cd80d906ae5a20364113955801d036c01e629951a234801e62997c629f86b2434965a03691f6451939a95588d65f5871e39686be95440db4e6801e62988d25f190d2596882a1ac80da95597d639689a6625a52a0a48af1036c01e62997b623497c64bd8b0a1ac94b65f58a020f18111007c6b20c5801e454a2a6036939a62ea4861db887621a8a023ed86ee00e97d5036c01e454a2a60c586b203698ba4e640db546939a079a90200791528a983161aca2c603696a664e8a025b140db0c586b200791528a9a2c645691468bf957264e9591007c1e623486b2a15801e0cdab1a03697c6560887a66f40db1ac801e0cda85628881e62c280da48a922e54695868d2a61a1f29d1691f8afa562a42a1b581aa06c84b643140db0c5801e0cd81e62c280da04487ca9e38039044c6b25f297b691fa84a5f340db4e68a7e1ac8ae60d2401f07988d2036a902007951aa6c97c5007c3161ee80da23486b2a158b0a2ea8a7e04495824e0937e0079762669939a66c8e32269aaaa3be41130c587ba03681e667b80da044a9b2561411303686b2a158a222c2a47e044a9b256241130c58a7e044871e19c88ae443959122bc6aa22b4673ae89aa5036c8d207983161ac8b0a29f94e65adab1a5aea47e5afa84a21e939a5a9965a8b180da47da5a2428968a0d2c8d61c7431755d88d265581e61acaa824e696aa0c58a0264b99650c5eb1a6568b0a1aca47e0cd995e21e97b9079c34a079994e0c587ae1ea97baa3899290c5c34a079939a234995629f88d664ba9b21c7996623796a9079c1e639988d22c28baa29f8a661ac867289787a247d91fe98d91460c588ca0b2803a235a57aa4f46734e68eee39988d22c28baa1ac936e65d86728ee8a2a0f1997919cc7ba7fca8e25ef41e72348b0a2ea86b20798bde454a2a689799762978671079ca22)))) (q (q (q (ReplayFast.packedGroup 6 0x7437f0df801d30ce5fa0074c2f848801d02dc0b600743b713083b5252c94a00744c713084c5175c4c217546bb1ae801d309eb3600742f313082f1307c4c25b54c17130a801276c4c2276472b1ca801d238c4c22384143130814122cc8b20074c0745b801d224c89200743d30f4801d223c88e007427f09f801d2fbc4c28ab4bdb674801d2efc4c285e42df13082dd2e0c4c25634b7f1309a5d2d9c4c26954b63130a9a91dfc77e0074b37670801d2cce99a0074b2f130926d2cac4c2b084b1b13093092bcc4c29114ad7130abad2b4c4c2ae44a9baee801d2a2c4c2a8b4a87130abc129fc4c24874a4b5dc801d291cd760074a431308e35215c8560074a3b130a80528bc4c2a044a13130a6b1283c4c29cb4a071309935280c4c246249ef130a18d245c4c2245438b0e2801d145c516007449b126801d125c49600743770dd801d0e5c4c20e544af13084ad279cd6600749e335c801d274c4c235e44bb13084b912dc4c212d49bb35b801d0e3c38e007451b146801d124c492007449f127801d264c35e0d482321c0862d248c922007498f1e48edd25fc4fe77549672599d6a1329d3d259c4fa1389f7d17fe07a3a8a0d10adc9660ad84fa13f9dce7768a8273d41977588196a5889ee1339e3e2a09fad0adc5fe14492fd065c1960ad92fd259e96227b8502793a0b62a0a0e124ec78283943a70b183a524acd3a06440230088939196c022196445300884510e7c0220e749230088a8906cc02206c40e700880e50efc0220ef47db00887d905ec02205e48fb0088a3916ac02216a48f70088b810d9c0220d9472b0088729237c02289941430088141084c02208448d70088a2d234c02227448cb0089b3d22fc0227f348b3008a3c522bc02281a4897008a1c9224c0224f443d300883d1223c02239a487b0089ead09fc02209f486f008886d21cc02293147a3008989d1e7c0227414793008a3211e2c0224cd477f00893bd1ddc022996418b00881891d2c02222c443f008843d1c7c022442427700882751b6c02233c46d7008a65d1afc0228e946b30089bc91a7c02247442eb00882e91a2c02299a4673008a3d5199c02234d42470088245198c022925463f00891c118ec0224714537008a2ed0f1c02246a434b008a3750a5c0228c74287008a15d08fc02285841930088c31011c022011403b082803a3e38e9202d801e064a57a0bb8b922e182d20a5823e1879e6908fc0b695e8b922e181920b48296a32a9760078a060c28bca0f184d20ca8dea6624193008803e064403b9d7803a5e58ac6971403b9d780b6007803aac6972a3bc8762a3282ee5e28206448403b0cdab1a2f28f9aa32a2c260a98863bc8e3200e420b008a75e02d801e082976e5279b563e6823e61a98a669f8e5e1aba9764cea3d607687ca6ac876211e423f9d783365db420b082866618f820a19980226299a7aa389a3a1ed8f8e5258b2e396a9764cea3d6076823e1f28a666ab92d298da25e95988fa47d9b2242888d6a029915082c66619c834a4ce81da38c8a662ec8f822cb80b60078a0226986da96ba9fa23d8a2208282920a191ce14d8aea2788d4e1d2434b02d801ea5d868a8f991f247da276451863a1c6876219890120768e228d682ce0d2463b606863aa7b81da8bf98011a2c76e2ec8f822cb8e5a02d801e9e38c9663798021e8981a91a81da2998e32269a5aea7ea55214d8aea904820a46e8d4e23d89f6278874919cc336199e75e3a489ba5da868a1db886a19c81da38c89a696b8206994866519cc0221db886a9d792ca19c468b9d7976a8f991f289d869e1a281d91a7e75e5daa3e647c8cda38ca92696b468b008a9769d792ca02d801e99aa46a00a971a0d287621dd4673196866759b87ba1b196fd18fc336619463b91a933a0cd981915ccbba1e7452381085227fe452b7fe852a8104567810a0121449d7d14ac40e7bd43df15e83dd149c3b6ade43e32fe8bfe12e80260f844e702d84e5142c52a139c50a00741ab7e49d5613e9fb5046ce6e39d8815010cf0a8a7403f0d68352a679e6a0074033008835a94e4023a3281aa0468896139a8ee14980225169452512943a38c89f250b834292b8fba35f863d008c02243a811a224a16a21c9a0d008c1aa139a8ee00885724a0863a77d4023149811a008833a4c6a22a498402315c8b1e15981aa139a8ee04688961998a0e84fa4ae2888bde454a2a619c802214f81aa139a8ee1598b1e2838a222f7915a451915689daaf2aae803227c9416abe93f100cd40aabe93e5008c1aa139a8ee008804200f8032530964627c947d19cc7928f9466715c84e606a811a35f866636b833a18f8e324c8a23e0c9463f14981aa139a8ee3098c06394811a223a11618fa11e4a58a46a17463f22381aa139a8ee3098c06394a1162669de118ec11a008804200f8032067816e4ca457306a927a06a811a77d819e66145672ea8bb252f45233a8a04d139c522139857202d8c060468896307803e18ea94a12d8526159463b) (ReplayFast.packedGroup 6 0x48e89fe48c424f093920e0b7928a08b924e486865e09442df086926648682ca221824e4839c0e05a82de8f6925e0d8cbca8a542df486824e483a23a490822e493927e3e88bb20869266441910289d91528baa702388925662f9d320c98e3249d4253a739275093c22e0cf924d08bd27e0939242486822e49d82528b99289094d8a648e8a6a2218f869d7920e2c892d1093d21a08b9276629923a086926629a8886896a9022b1a34a4a2920e49f925e0938e662c88f8644b88d108bc0b62c782de09492420d8822d0b7d8a648e82ca4818a6a221923213a80da483832627d927e46ea2fd094cb1e094822f08b9289094c0b612098a648e879a14b87e649f82de1d89fa9086d21a0b29206086927619d928a1dc9232094924e02d98a61f9923a0d88ac619982de49081620c0879a13642530b28fa60cf920e88ea40a490923a1a88e5e49f875e11e825119dc21a49d8b1e48682ca29a88863e3867648c81b67039f66483923a4b49162490467708692763968f8e2c7921a0b2888208b924e0cf920e88b865e49087ee48e927e1a88a0a094465f0b28f9247ca27649f9366094e2920c9422f29a8886629923a9d78252483421b48682ca481865e493972648ca2e64a28676483a256703822e08681b119dd8a648e8a6a2218b22094c25249f8e661ed8f8692ea485197d21aa7385fb0cf920d0f8cf1211a41630f8816234b80b619789d231e8c7221a8c1e3b943e31bb83e10fdca6e02d8a422e0817a3c543e30fd88760fd80b619d816234b89d23738a8a1b183e10fdc0b605886762d8803600580262908d2e2748c620bb83f60d688663b7858a77c8dfe1e085fa07986f119dc0b60fd816234b89d231c9d1a0bb8676009813e2c388663b79df21e08f1e1d5a75e075896730b81e11d5e75e31446770588dc22c343f70588d2e38680b5058c72a71b80b61ca82ee38e83ea949a36e0588f2e85d806637a8de237383f619d84fa14c9fb632b9fbd19dc0667e39f9232b9f990fdc06613884ce14ca01a32ba01106ac1aa13884ce804416302d872a0bb8e3a19d83ea088861e01f86129499d6231e8966380834e3828e9e21f886a3df8fb237a8de2373876e2748dc63c68d1234a8c3e323913a49d948e533872a8db803e97581ea07880c21b5816a068818a1d583f60588ef24f1857652a4e9f3a78ea21348de23714f2f7a984ce13e9fad259c9667644f277a984ca7534f1b3c69d5d371dd563719db13c6dd861329db9308cc222744f136dd84ee6db4efb80385067a44ee718c87369b44caf2668cad3b7c0b61f287de2904ecf13b9d0914cdfb214ca00d1bcc0b61bc8eb13b1d5ae572964e58d99465894ebb0388b4a15742df0d882dd3ade8365514eb3a0e8c51199e62606c86653abe75eaf84e8b821a1021039f4d39fddd63a89dd939dcbca95ea38a0b484ad39ac09a3984ba30c083952b5cad62e84e630bba57a01c8285390ce3a0bb464b2f2864938ecc7a01f839538ddc8638bc5126fd4e2734b8e1b31e89d1380dd4275b84ca7654dc71329d7d2b4ca7e2b4a21e12b4dc334b8b2936fc4ee79c40ff01880fe76349a78f389a69294dbb379850936dcb720d04da73678df1366cf9671d4d9304f8bed35eca5e8a24d5f8afa8fe1dd4c2b30a8d5d229ce72229498f285898d1a3cf861a34d779bb80f1325c05a3254a272899a05200c7ea2004aeb2ee8ae9238c8e202d492b0d68929307cc1e02d49db27680b522dc58622d4b2b2ca80b51cade6a146464b0a182f9035c0d61ca43bf19283bd35cc77e2484d6f2dd9e75180c76e1804d67384a4052a3ca8e581875a57a4a8f1d987625754a1b026803124dc9362a38a19357c5363c346034d286022954d4f5808aea5824d431c088bd34fc222090803134dcb621454d2377484fe75e422b31e8229327c09241190250abcc3a0ab492b3278929347ca0e0784d1b0d28d0fac28789342c8fe310954933ec33e5b785be5a44cf711c91662f8496f25b9a69339cf8661145ab3728de216a4cd7575960a1ea95a1332c0b673f4c2f01ca8829b545fb01c85fa0a9a8812f6c7962354bd70d2a4b12c5c33e59c4af30cf965d2bbcfaa3db49732c58bb62bb889ea3c828eaa7a395243cf9a05b48d328aaa4921bc96a4268d4a24348370808045046cafe0468ec91aecbb2396a26220da40d17dcaf21d4456b12e82e223442db34e84b509cc5f609c8815087ca5a08781e108acc6e37d421f2f2819a0d48bd63328cd60068a7a0b6826e3398cf602d8c2e2cd8b9625c8c860caabca465821e17d87fe1ae822aacf8bda15a886e3ee4cf73328cd60068cf33398ceb29689ee2734ce731e83962784cd7060818e0d4804601fa419332c18206383520e0a3460114cc718a86168d44cb33ee93ea1344caf31088fe323aa6d325cc422418411322cf7e4faa5ee68849ff39989fd130e2d2127869d0f8c4c20f843631308361197c4c28b645271308525007c65e0074c6bad8801d1e1c4c21e14453114801d035c0d6)) (q (ReplayFast.packedGroup 6 0x1dbab8a13741c3146a1f214241b70d4835a03c411b3be9d7900dc0360bb82322b19cfd00dd5f604696021cb846e00d832692d8c4a8d640372c795be397801a2998e3227c95f206d8b720d095fa28aabfa1ab86aa00d806906dc01a8f382f657582c22e68ef266889ad046d5f6006924a2ab863e0c99cfe0b2ac52006924a18f806a812a85a57e8d7e3688d9652b853674c95f1007c01a492878200796022ab832618f9cfe0b2a57a57d82ee0068faa39b820662a95f274c86268ae4037a5e9551006d0d60468019007c46e0bb401b006a9ce580846e92381c1006c2ca56f8982582924aa5d826e06d87f6575801a89787962f691f2007a276581a9d200d41b7a5d826e58295be093806a2c88e6649295a206d82b20c781b25818a7a582a976093806a2c881ce3998982492868e2b995528d195f61c2897a7e597e61e48c7e32186fe07f42b3492a13a2318a221a3960509bd24a258866606d424f492876e1ed824d094caae073dcfe0b281ce73f806a5809606260960a11b811a92395be19795f5070d5f65829602396898292d83262ed960611b8e3227c95f22d081c254a825256f826a0ac86960b18d4e2658a09094c7ba4d2a9361aa9551070c262180a22d046d79a04641b756895fa56f82ca58289826518035046c01a57582ca492a40aa46827a582898233595a20c88efea5d81b257e857600de57a57d401ba7c80360b282220bd960656fa8fe006802a4928bca2f195f60c98b0a04695fa0709b4e094411b5818bca57d8bc60c98b76989a8fe06d811a20595f281296021cb92e5046e9f2989881609b8a7a04696020b2846e36d82f5046c11a5f942535828e66260924a28a9946094868d197ce661ab8e322ba8a0a26582c511bc46e0818e921cb960638c989633691be08c806a73fa12e0b295be469979aa46960a3358a5517ecf2e3c945bb2ff84b916dca820c9436b1b48691049c1269f68369103c40e9fa4573407a1b913dc5363b544eb2e5a70a0a544db0a592e20d28f69120c75a1d9941d11acb3e11a41cb0cf81c911aced2a80853510ecee21898ed10f8cb46350401700583950b1ce5a2ea8f8e9044247103843a704423b3108c3e30ea11108bc3e211a84fa1419b9505ecd76036cd3a34980f101ac07a53d950e036950a01a951208e920aa42a40a20394ee0918eca1a88e5e0c98afe45aa95253c40db01e806a544918e08e407b01a951208e807a4b394dd01ec06a544823a02d950e01e876294294f101ec06a544823a942806a544823a53c807a05e832501ec0da54284ea2c7950e3bc8bb201a951208e8a6601e8e3247591e644ca2fa44a8bdea7e8a2226284f653f40db01a9512aa1823901ac06a08b94dd01ac23a12094f602d950e01a876253c87c64828ac603694fe21a832635486961bd8aea542422f08e848253d80b6543806a1d894f21f1886aa7ba46a1a586f653b8326311950901ac48253d823a543822e1f1a86621a8fb61a5950a01a84d908bd50e12094f602d857235494fe08b8ac6537422f543857253c822e47ca2863528eee1eb82c61cc847e0ca422f12094f608b823a89794ee52d98a6542a9da537457312094f608b823a543920a15c91d68a985b653ca25e53b87d221a86961b7950aa76806a53780da0c945b715c85b6540823a12094f6475a2a65438eee08ba9ee45894ee8a394dd16dc48253d8572479a2fa08b950e16d950a2c7a47e53fa46a2f289a60c945b708e84822da94f515cd50e3bb822e3cc4483072950d08ed50e08e951212081ca53d4483120992e54280b608e951253a950e0b5a35a0c985b653787be29585720818d528f38bca53f45b712082d6543a35a0c9992e542823a54494ea62987ca53b886a1ed86964d2448308e951264b950a396950e02d8eee08b94ea53c87aa1d88d321ad91f20b0a35a89d807a0c9423b16d823a120a2e653d448353a823a1208faa5438fa216f891e538448308e848253c950e3e88faa1d7a021120c27616d423b16d823a99c94f508ed50a16d823a09dc7fe09d82ed08ec5b653c82ca20a950e120823916dccca53a85fa16e85b653d94e23eca17517ed4de17e865e0ce94f5197d50e53c87623ec806117ed4de53aa90a53d85fa1eca9fe53b45fb896950a13a87ce3eca02913acf9a54344db91a8325120e40a73f41cb0cea75e53782ca072950a8d6832611ec11238c82df20b86b9072c33a9d794de0b28bb23bb82de1d7a57a53c94fe5e6a46a53b83263cd8b0a47c87a6336a64a28a8b3e33f95020729c590b7c33a9d794de0b2a57a9d782de53b8f3647fa2fa08b833a53782ca8d68326a158b0a3bb91f289d8f323368bb253f8996a6342dfa7ca75e0ce94de09ea13a48282de540a97606c42df0cea75e537a91a53a82ca366a57a53f42531db824f25895a108bcf9608b8f3a260422f08b86f6a14422f3ce8b89086e75e0868336483421b08b924e17e824e49082de4a2822e493927e3e8821a499921a221888a88b9c0eb0dac6e1db816a) (ReplayFast.packedGroup 6 0x2748bca901824e3ee44ef18a872a34b8c72274822e00f8bca13b864a90193ea093ce16093464b13b8f7e18a872a34b8c72274803e1e4824218988be14d8ada3b08daa32f83ce19244ef18a872a34b8c7239d89d1046c11a13b84fa743467f7e184ca36f46770b0816e8cc44db3df878a31e832903cc1b637c80f231b84d9199c2ca513a57a6b99602a5d86762888a2a1994677580944e85082ca8d69afe95e9ae619fa8564558cda0bb8206237a58e19d467f513960285082ca95e9ae68d69afe3df93ea4689af20bb8206237886e19dc1828e69ad5199daf2a6f819e231464f0e5861e4ea46378ac982d12ccfb612ca75ea0a44b30cea75e1584083020ac1510ae2f20cd84b29c34423687833e5b84247091842210a9c36706442b10a8d5517fdcaa72789a26fe454f7499f162689f210c4dd8e7399dca153831220e97e914fc0b60789cfd148df263e59f55143cd9e1e4a68206444a36a2896d0f9c4ba61e891688743c33c381910b1ca0e88840ff0b180fd0abc3b627482963658f690aacda21df423b5008762515420b1168c1501ec9162b5403b0f0820a0f0850a01e80b600e8c162ff823a1aa8eae2ca423b00e807a1aa83c202da75e1428c162ff820a2ca802604f89660bb420b1429a1221a403b1bb83ea01e86aa21a82aa111803a14b858608e810e02d807a28e83c220a9da208285660f982ee18a82ae3a89d8a144a01d0abc4a21449cd60ab9d210f9c0b601e8a3a0f0882a08285660789e067bd8096296a1b680d8c429fa9c6e148423b21a86aa00e85861f187de14b807a0aa844602d8a3a0fa83c2768823a02d882a08285660f980b69d78eb1128dee278082ae80543e78079ee2780a0163a882ad08edc6e0aa420b082850213f9db274a94ba736403b0aa9c6e00e420b08284fa7cea0d252e9e19082dcde74b94ba775403b01e82aa111886a1aa83c202d820a2848a8600e864e07dc1f62d39aba1448ac107dcb522ae403b02d86aa08284ae05182fa2e982aa8d68e768dba75e01e844628e886a1db83ea00e810e02d8f7e3ec8fb61a38692961403b02d86aa12b81460be8ba60bb820639d8a86284886a01e83c23df81f60788a2208e8fb600e853e2d38b5100ecfb23df803a973a7ca68f870d08eca2202d856608e80b61599da21db882a3df8fb23ed882671086420f9803a3a5a5ce98d870d0f9c6c242b914233384a2738420b1aa886a0aa807a01d873618d82221f280b629f8a3a0f081b639d820a0b68776011aa8a03b80a62878a6237d42bb13ea035082c6aa04fa38a2e980b639d83c2768886a0aa807a01da75e1ce873618d8222081a35a1f087ce1f28a7e1118a3a1db81b63df8fb671082ba0438592377820a960870e143a5d20cd8a725fd420b3ed80b63df803a14f83e62ae8d52082833661843e70f98b5114fda2e69298aa68d43e735485022b39a3500ec0b6768803a3548e7e14884fa17fa0e10aec66696142ab0f0850901ec3c21429a1201e40bb2e880b501ec6aa21a807a02e81d607a813e2ca8bfe37b80b611d8ba102ec0b60f082ba768829a0aa80b90aee35e01a42ab0a680ea19d823713e9c0103ac4fe38b40bb2b29bfd01ec0b601e8c6e1128ba101ec6aa21a857a02d8e761aa886a0f089da37d86aa21a86ae07580b60f09da215e8a7e2768f7e3ec8fb601e82ba1f282362ca8c0e0f980ba2878a623b180ea199423700983e6aa58bfa2988ec619982aa98b823697042bb12b8eea395407b1aa886a02d857a1f084ae05182fa1aa886a15e80b61f084ae051867e1f586ae3ed8fb2075876e3df8ba601e82ba9618c528d6853e1a4407b1aa886a15e80b61f08a2e1f589da29f86ae3ed81d60f09da22b682ee287862a2a48a621b8807a3ac868e0a69cc51abc0b62df87c228046ab0f08329082e75e08297651a4e6be3ac8c529958ef2475a2a63d08eb51a3cc5214fa58519ddc860a69ff9199c07a1aba9c50f0c16295e82d602d8b922e18bca2e78b820f08de206a43c30bb816295e82d602d82d21e1830200f8b922e18bca2e78b82192861e3908c7a0b2830aa328cc23ec8dea373998a19983c1138df8e1389d7906ac1aa37146670ec866500ecfb200e43c3088872a18486ee0d4886a19280261c980ee1ac847620983c20b5823d199e7e211d4603480872a02d850a180865f95e8161180cb9e2e18b922de87422e045933478df5146cf5a208446f1b9a1ad109d68685281d50ead3b62669f1a8234247108842609143838c496050ccc09241183a90b8c59a605418f2c59839036c0da0d483820b8846e06381820118cc616442e30dd835239b87fe0b88b1a48d87520cc861634e8ae21f640db03686fe3ea8d02368a1d622b446fb1883760d4838228482ca88088d5107c13205d43232f1874a2ce9c3e08d42f731389a2356a1a200142c70b1850213ea0e50b1ddde13f9dc10b0c91260c982e27c98390accade2a9834909bdca205b9656107424f31c834a2f48b821fe8d0d07fd2d660c41cf))) (q (q (ReplayFast.packedGroup 6 0x15808e786a6f204c904a3fb800d023c076116862283880521d3984e25089320a9a0b67938ab216d405f1428076805800a0149bde6f88446028848ea6999062d088f224ca0d282d8c429e791424229a42786803209781ed015c04e76d805e4128fee0159e1a04c800d015c04e017904e41ea016152a07a0028056829883217140570148055017e0161528c9a81e800a01496ee9e6a0a678680571618316568404f11f850a8058a3a8348c8e013845a111a07a7ce8056786805e8388a3645e904e5bb83a2829a0621cd8b7d017c50a01d847e28ea0d2116a07a1119f3a0159e1a04f809a00c854a323805218a9e4e185a0628d4961619193ca9da904a4168586277908e42fa0a68828d8e17788321eb97fd015c54a323800a1429bda62680964129052416904e423914242f907a28da0e218a9e4e185a06219181f217785e62fa8bf238388069e78d8a3618ea63aa88ce0e980563f191fe3e485d1015c28a096404f14280760e58c8227ba0b6002850a01495520c5805667d400f14281520018066261a73282d400b80583ea1428352014832a0139cbe002a07a10c83fe8349f3a28e80a2123a7d232a83de6fc826a17c8921002c50a0139cbe01d800a7869db60fa8052023861e1819e4e81881f20d3805e086813287a8ff2402800e083808a0a08115023c6220fa805218789ee0ad99f5013c00a786a01676d832a15583ea1428d7e014808e10b8436100804e81ea0d27ce8c6e32a848a648861e047839627b85c2188814200482b69f983261b1ab8a1b38251047de4e82983ea22a800a7869db604c850a0d48d7e01480b604784921268192181a0a6014821a818834e07c8fc240081760c1812663590ed047c60615c901e0cb81ce049400b0fa800a72fa0160c38329002c50a05f9db601483ea01d984e026811e2d09bde6f8a0160ca803209781ee7ce8406834893e82d89ce00241ef15f98c505fc0520fa850a01d984e026811e2d09bde6f88946249a0d2805832a10c840681e9f3a08595a905ac57e014817e859816a202801905ae0160c5883a122a0a5057c936557415b025856e50340d3025856e50640cf2f584b9024ce322ee8f29016c61e7934053024805a077805a02480520898e8e0568df5016c05a82d809272f8226297839a24ea0d23778906310a01683784369e791863f8803a05780d1016c092014822601680ce834815b0caac1a077405b0878a5e01640cf330805208980ce7868e8e37d40cf024816a077409301480a20898092297850a9d79391024c09201480a20d58226087a0ca37d8caa9ba9bba9f4a0b61909db6142832a266806601d822a28e83deb06849a064885617b9e1a38181ee056a061024c05202882269eb85820ca4053087805282d850aa32a36d014df3a024a0d20149cbe80580ce78681d276d832a1648d0a83240cf3108096151989a52e8806415882a401878276d816e1074093142839a7ce805272f821e8059db6002ca3a832889a266806624e8dd6837800a0ffa07a18880562ad81d9002c54a9ca85ca00289b64204057188861e4fda0e1014c052100a015014c21e014809223c805682d805b86d8509015cc96240a0d20e6a0c9014c05a015805282d9eb64379e4d024c0920338fe6450834683494a610483327ad8c3e8388622185aba50d1c93a375a0de327a015089c22614242ff20ea0a5089e016087832a0dd834672f83f683482261109f3a0bf85461529e1a283a0dd0fdc34672f83760ca9db680583ea0878d06112a1b67cea0b60e6a0ca0778902283953a83795063f5439b37b8939089c34672f83760caa0160878cc211d839a78681de297893a86d82c6089439b2838a022d98df65e68a4e10543470dd832a8058446118845a7cea0d20c594ba7868a0e0748df50bfc0c283483ea0e68c92325834611da0b6416a1b645088f21888cd230fa0e1089e0b6089a0dd087c50a0878cea0bf893a2969bde6f8832aac7946e0b1a5460218df65fe813eb058bc291a80790bfc35201d83f603782862f282fe86a88dd0fdc07633c421f0878b3630983760fd851a834851e9c1451b08783f6805832a2968cc237d851a786a72662d9f39146c35239a43f7805832a76d80b6296a0ca24e9cbe951804e0c383f68348df6242858e3a39f3a20f83321508642146a0a50fdc30e375ac1a8379f3a152a1be409430f10084367ceac1a834429736c8a11046c11a9ae424f31c862a1ca9b7208b8d2e274824e0a5861a23883f64d8830d0fdc62a1ca8d2e31c8bca27442970fd824e18a872a34b8c72274822e6dc803e2f282950f9c03a21f429734b8e5631c82960f987e21e243f7093862a1ca822e6dc8a9e18083f63858b81180c62a1ca8d2e31c89d2093864a26c8aa22a7860208b9b7224b464b2a78aa234b8c7227489ca18688e1180cdea18088e2272429734b8c722e083e60a58faa63b424f18a872a34b8c722748e7618a872a34b8c722748bca13b9df208b9b7200f824e3eaab1a0f9424f34b8c72) (ReplayFast.packedGroup 6 0x7b682a68c1a1b108ec03a12082390a9deda87e42a33d887890a7cd021bf898d0a3c03a1489b063f384a10a2c7828da427b00e8669053c0460ba849e053410b042811109ac956044425f1bf812508aea52142422705e8dca22841b78da8dea0de41130a7825e06d826a08a81fa9d7828a0a894fa0a391a22b1975208981125d28b0a09e97550a8c33e06d429f9d781b60cf92bd08ac28a08a81b50a4c99218f428b0ce81b509ac1b609a833e9d7975d09ac26a07e81b509ac26a2ab828a097c25e06d428b06d826a0cfa75e0a2975109ac1b609a833e9d797550a3c1b60cf833a53e865a59a428b06d833a2c28aae3ce833e072966a4afa9760a2819e5d2827a089427f0a385ea1b4873e168827e0f4428f1308b05093c7ea246879d06dc03a06d9ad6093982e57c890e6b6424f00e828e50a95f20a48022093429300e8ac66b2819e217428f00e95f200e8ac66b2828e468885d0a3c03a902824f6b6803a2b19aca50a865a6b481b66b59a663978f9a38ca3b60a782061a58292ac0a49a5cb41b700e942a06d824e3ea8e6e57ca1420bba2c22378b768af8182a168ae20788dda10e427b850a47e4558cda0bb8206237a5ae8af81823888f460a8424f00e827a69981b66b68bb250a9ade6d98eee39995f21968ac61769aca067822621799468ee869a685419f00e819e093870604d427b00e81b66b6a40a09e979aa46a15a6b79b666a69a161db95f200e8ac6a6f9aca15d82250a2cbca95e8a5a6e941b79d781b509ae75e0ce833e59a94fa4af865a5d4847a5d6425f0cfa75e5d6424f0678a4ea6f8afaa5d9d5a2318b968a74113044822b0cfa75e59a411308aa75e044933a093411338c825e0b78111097c33e5d7425b39786a288b876e3e78e32978934aafe820628aa48e8ea422b9d78229094ce5e1a8853908ac22a902833e5be422b0b286a2397827608a916a8d6824f0cf975108ac33e5c5422700e822a00e9b2e0939a9e6b38fa2089984a51a9b2a584865a5e69b2669c86a2ad4424f00e9ace3e88226612824e6ca8b1e584803a51a9ace1968ac66c99b164d98e32a4891e26cc9146902aaba69c424f00e822b6b38226612a9ce0cf974d089c03a0ce9acd076cde237981d9087c90676c421badd9c71085c076142420f0b5aa6107cc8ea0f38cbd07bc4961ca41db8309cca240a0cd073c1a6125a15106dc03a18d40db00e80d23df84a200f817e8b08b76036a49105fc03a0ef40fb3c28e6e22c8aed034c03a03ea75e05f80d25ff417f9d780fa0ce8af103ec03a9d780fa4f7833e4a940fb05f82ee850a75e30b80fa237417f07582ee050e142050415736e81e904cc03a3dba1ba0c640d30cd96f5032dd72142832a8048002018809637d8a0e0b19e02893a00a27b810e86d406300e80ca14085121428a5e86d80628028dee37788823138066159a01a0bb8c8e345862a80780d250c9aca6ba890671c81d278081320558ff23fda1922fd9175034c50a297a1b60188dee0bb862a8078566377a01a323a00a220803e034a142198865a076833e5da92c65d28e3238a890644e9c720faa6d5034c2ee0cf833a08c966d032c50a261899e034a67e025c0ca025800105dcc0a308416b00ea331058c03a435415f822a09626893b5056c03a73f415300ea829050c18223740d32688512140a00900ec03a0b580d2197850904ec2ea20d412f0938509049ced63b88e7214d411f38e832902ec52a3c8a04602e840e7ff40d368483e502edf7a7d084fe7bf40b735ba389023c4fa140800100ec08e00e80b631e80b902dc72a00e816202d812e2d8403b00e9a12139403ba1480b600e80fd032c0ca2aa9dad032c512348409780f84fa774408f00ea175017c976aa8405b1db874613740531788769013d8f263d98fe12198f9012cf02877401fa908e1638492e9003c1b637e8df21b68a61002cdb237e400324e803a24e8002837800a003a0a6007859e165858a8059e1a7ce9fba375a0d21018c920ce8139007c002837893a002800e8298f5a014a0160c58fba00795b607295b1007c5be1bf956a072956d003c83a805400b014801d000c04a000800e832800a1428d7e0148df637e8a3a1129cbe27b9db6adb93fe82d404b0029f3a805804e72f8e3e0bf805a0039f3a805800a0139cbe38f882a012800235f80520ca813e1618b7e29f88e637d8d025208df9016df3a003a0ca0029e1a034813276d404f00380021428d7e28e8df5012c50a00089ee82d800e832a0160028d7e37d822a28e839672f804a2408c9d000c0020139f39000ddb6002a01615285ca420907e3f28fee0dc8002524404f805804e02d800e002850a35f80520ca857e0168552829816a37d405b890954d013ddb6003a0ca002850a35f8052786813227a815a7ce804e72fa01615585ca7a080c9013c35201d8446057400f0039cbe014804e81e829a015e75e01a404f0039cbe14280529d7806a0a38059003c00e00e8939003c32a805800a142804e76d805e7ce8c9a)) (q (ReplayFast.packedGroup 6 0x21698a9016c2ee1a582420928232056822209e803e075818a0e68416101ab1a07a8a5e22e8b5e016840a31b8de63769d227be9eea7bd8ba20bd439b0bb86960888232090827a0ca872a38e80a90d0c406014427b075803e1e58341086c2ee1ca861202d40b30bb80ae0f58d3e19e80b5014c2ee1a5823200a81d606c8c32184862a0c0803e02c9c7270b9c8a71a88421918e0a0148722714813e34f85160849c86850821a09e40b31a582ee214831e0ff9c327128e0a006839a19080b203b439b70e9c3203480520088722084813e70a431f08c839a00683360ef80b30c780b1101c2ee1a580c207581b230c8612090802a00f80aa0ca813e34f82120eae142006421303b84c208441b32a1832a38e872902aec5627882ee013861214580b600a81d600f80aa0d882420888dea37484e60c781b229880b3850a2be23740ab0bb824a09089e28b2804e184862a00f80aa387877ea088a5e00640ab2b78af6254404f0bb82425098232088824a9d5802a075872a34f858602b80b202aa12a1cdab1a18c8c720138d662c08b4a09fe61e006404f1ca81d6161a12a1cd863231c8d2e352a75600f827e03e85361e4814633786ea32f81b21608b5e35f8dce800804d0dec346123a0010d8c1ea006405b1428b5e851815900ac1d60bb801a07a805a00a8d3e055c32a1ca8dea3798ca5016c02aa5da75e00f82860be8b76006a57a19c868a07aa8da07582ee2378d3e061832a1caa9ae184805a1099ef26ee8dd232e8cb6a0c895a3de848e165405b0bb872a184801a07aa8da0168a5e0d8402b006a8da07582ee85080ae00aa75e1848156459859100ac01a07580ae1a0937aa36802a004803e0bb81ea06884de2978a5a9d783630d89c9a7fa9f1210085910d8c1fe092878e00e8592809842e73343430798159075c1d6006433f7af88467a842d30b582d20bb87860c08e3a0e585ba0ca42f734582f50a0ddf238e80fd09cc28209c433b0cf81fd0c9e06e81c88fe81d41db803a01223fa00906dc1da06d42830cf825a354825109cc1fe3548151016c61218786820164263255837a044425b0ce8561094d66e0ce83b9072ca5e04441030e987620d3406b0dd8209006c01a058403708c8159006c056006864200d83aa01a801a015a23a8f0832608ca41a9238b7241d840e1a88e5e38c8252afe95da28c95de0d0811101ac01a0b280560a0833e072806a040836258b4103a73a3c20c9a22e0989c0e4a186420b2840e1a8a59697882520968b2608195ee58e8112040ac6e09c81b10a0cfa2015401b0a0a40a16880190a0c5a21014057015828209e440f10385a30cf80550eac33e01a415f0ea815d10acdf6283832900ec03a10a459f00e8665165c03a19d404f00e804d012c03a012442300e8421128c03a128405b00e8059007c03a007431300e831113bc03a13b42c300e82c10b8c03a0b8426f00e826d164c03aa09418f00e818d0e0c03a0e041ff00e81fd006c03a006403700e8035160c03a33d457f00e8fd915dc03a2a3456f00e8ce509cc03a09c455f00e8c89156c03a243455700e8cb1154c03a1c444c700e84c5152c03a1a1413700e8135151c03a4ee441b00e84190c6c03a0c6406f00e806d0f6c03a0f6454300e8be1117c03a117453b00e942114ac03a315416700e8165148c03a6c1451f00e8521146c03a19544df00e84dd139c03a4f044c300e93ad123c03a4fa448b00e9969121c03a688448300ea09911fc03aadc447b00e92e905bc03a05b447700ea70d112c03a46c444300e943d10ec03a4d3443700e92b510cc03a69a441f00e9831104c03a50d440f00e9601101c03a56f43f700e9af10fac03a5cd43e700e98350f7c03a51143d300e9af50f3c03a6c243bf00e97a10eec03a5cc43b300e973d0e9c03a5d043a300e97450e6c03a5a3437300e9a910d3c03a5c4434700e8fb90ccc03a207430f00e9ca10c1c03a20542ff00e9a250b7c03a5b642cf00e983d0b1c03a60e42a700e98150a7c03a5fa426700e9841097c03a611420b00e8715051c03a20840ef00e8811039c03a20640cf00e9a95017e57a2de8b922e18b9e033805e0398729017c0ce3588c7626f803e27b805e34094a209787920a78dce393853686c88da87e844632f405f00e80ce017a57a2e78b862e48b7a32c80e70b58b81033c03a017a57a51b850a2948c8602188c22ab8fba4fa80fd017c03e01789ee142803e01789ee95e8c7635880ce1ca405f0178d62142803a0178d96358a57a2e78b9a3518b7a2e18b92ac68ad205197fa021a1b215682ce0a1919a09980e5017c05e35a8c86142405f95e8b9e0d280ce03b8f6a885ab1a00ea57a2e78b862e48b7a1ca808601782ca0a192ea0ee86ca1a78ce103be57a03b80cf2e78b862e48b7a2ef814636c80cd03bc34a95e8b9e0ca872a16a8dce0218f7a08280ee11d82ca00e82d60a183b20ee881103bc72a0218b862e4828603b855e0bb8a9686c420b26fa57a2de861e0828442181862243b87a2) (ReplayFast.packedGroup 6 0x4440676429c71016dc721409bfd014c1de10a8c7634b89d100dc02600182ee00a8072081803e092822208c80360268a1a61388de048832a1ca821a0608d4a18a80520168cfe3b540530bb802a01c803e00d809a0888a1a0ca8d4a08c984e2378182092821a0098206014805b04f830e05b82e2a45818d014c02a0bb80720888036286872a092803e0268e628db823261381d20488b3e0148af63af894d014c02a0bb823201c803602681220888a1a1ca862a001901500dc2ee08c8036056802a0bb807200f80520a180e202882d20b581e200d8232092800631aa90e022806608a8faa37a8dee18a861286b845e0c684b2a36805a16440670bb8006078808a055824a014802a01c803e0a180e20b48c6aa4382d62e48b7a9d5ac56019850a36e81c23748d2e22381f213d408b01482d231a802a0bb807200f8286038803608c824a0098006027a002022409f0bb82320148b9200a807200f8286092a7563ae82d231a80e200d802600183463d5a8da022405307880360bb8232092a756009800600a82fa95e8b6e30b8a5e0148eba022a8da8008f560de408b10683360b0405300a82ee078823230b80a6028824a95e9a46009800600f81560148282019850a36e8dd234b888e32f84f5019c2ee0098282001a002055802a08c8c2e02780a200dac5600f862a18485160e38ed6667892a1c78cde35c84520cc83120da81328429e2680aa0fe464a105014c2ee00181e20558e9200a823230b80a20228a5e092a57a6918036b15822a3778faa37a8dee18a861286b805216ca8daa0b859205484de016ce8a07f803a8278f2283e405305180e614b84922819da230d827204f8316000859207f803a02e83fe7d840370bb823200a807200f88d6af8a39a42140270bb802a01c803e00d82ca0be823201488d60098966af8405308c822201c809a286984e7b088dd00dc02a00d809a3df80060bb8072b15803e08c88de34f811604881860ca872a086862a1848e3a31e89e60d9848e1e2887213940373df80060bb802a01cac5600f803605881e231a8a5e092823230b845602980522798de637489ba23d85421238ca62d540530448a22030820600f850a18a86120e380523308dda016a85a148a272059405b3df848e3288f69014cf7e37c8ed621c848d00dc2ee00d82d20be8bc695e802a0bb81e229780520bb802a0168f7e08c821a42182da2fb850a28e8df1016c232421878612b811d014c1123df8072030852e0148232421878618a8a3a38e864e15740533df8206941854212381660938232034828e1a9851d001c2ee00a8072030820600f869679e824a088861e182850a1ca8d2e286805200988d600182d21e184b695e815a4de805a03880661fe811277c828e059400700a82ee01c8222187872a286803e014802623580a6028850a34b9e7a02a849200189ba14f8f7e3798dd216c88f603986d212340070bb861e1ca80aa14b802a01c8222286803e014802623586260929e7a001815a019c02a0bb8072088861e1ca8a1a08a400702880b203e80067709d1e0199d3503eddfa77a9e22019c3ee2118591001c01a03880fa0cfa1ce87a800601989866649ec903ee7ee30d8c5a31788c284540b37829d8e7a8a7f281540ab00a82ee01c8222187872a286803e0148026027850a34b860a79e84be4de805a08280fa120405b8e28b6e0bb860a4de8072088861e1ca8a1a00f8026235824a9d59e7a1b4866e3ae8159014c02a0bb8072088861e1ca8a1a79e81168e68121003c9ba003402b00a81d600f82ee050801900ac02a075803e0bb822208c82420628159013c50aa8c872900ae75e00a81d600f82ee056804e088861e09081e606c8c31013c2d6056802a075ac560bb82221878242182821a142827a4de8416364804e08287f20d1848e2f9826d013c1d600f86d203e847d00ac052075803e0bb802a092822208c824200681a2016821aac680b2013850a18aa36e02a9fe67ff9ffa3c8813f096815102ac2ee08c80aa211a8e633e40ab0bb82320c781fe153840217f405b0bb803e0908222075801a068802a02aac560cc832a07a84c2a9c4053075803e0bb869600a822208c82420168052056839a06280ab00f813e161a12a10582121848509014c05a01482ee1a5802a075803e0868d3e02b804e142862a08c88520c7815210b83fe7129c3a3c89c45013c02a07585863648516013405b0bb81d60a6869601681d60bb8242088803e1e58341016c1d60bb8242088803e1e5805a00a40530bb86960908232088802a075827a014805b02b80b234f81b202a8329014c05a0bb822208c824209e81d6014829a101405301682ee0888232090827a07580520a6c21a0ea8d3d016c2ee1a5822208c824209e824a00a81d600f815a062839a105805a0149c7270b9bf6ac688420c781fe2d783f2a559c1671e89fa2689c85016c03e0bb869609082220758232056818a0e6841607a827a092802a08184060a6ab1a2978112016831e5a49696))))) (q (q (q (ReplayFast.packedGroup 6 0x3df801200f80aa001801601381fa3df80121e080aa00580b23e68432033805e86080bf9d7813d017c0aa1e0801200f80163df84861e6805e03b84c6136867d017c2f2017832902cc3721d883cd01acfa66af404f9d7806a14289ba1e2804e07540ab07e80a9018ca5a01840ab3df8012005886205a80163df8012218803e020808694184860b58f9a2c78432099a57a39782561ec817202780aa044aa8204f40ab2338b59021c3e60f4855a0fd4083941889236ba68e29386be13580b237e85262bda42a16a407736ba68e1128a4e37e8c6213a400701d86ca0014077005807600680121e08f7e00f80860208466116844e04380de1be86d602a8dfe07482eeb15a3ae1898f6a43b8afe3a0877e3579d127468e9a05a40ab0048f7e9a3872a34b811200f80162f48dd223b80629df814a0278a3204689ba0aa878a0d282a229d93fa2d2851a2c0889e22da10e78aa02e9c99f5d027c53a3e9a699020c0160204087005850a116808379e820901dc01600680123dfaaca860a5061e0803e79e820a11680de1ca82ee23780d2125405f2909a121ca402f97b817a37c401701781fa3df8012005807639ba2ba044a2361e0808200b83560d4823a285a99610d83de388820696b912643c8086875843a9b58245021ccc2340843a03196d21108a9a1048a3207140833df801201d863a0208cee10f8ec23728db221c920205e40830048f7e0208da263240833b58e4a13d8d9623240770108f3e3688e6e3658c2a0f184f5005c292004c0121238f7e02180160448cfe00689c635e8a5e4778d2625780620d9810e27480a9005c0120058a2228c81660068063018809e1ca850a292a4e22fb401702187823df884e01d8016006819e2b1865a15f816614882ee081886d01dc3369d7851d005e09203940133df848e004937600d40131e08f7e12380120058086020851e01d884a14b8e223928e463938d9e369852237f8c063528a22059801a1738a4e35e907e15f81123fb8a2625c909226a40832d187028ec8082049407701d808600580123df848e3a480be011879216b85220368c1236a88a632f8da637f8c0611a8e2290f8d4aabd8a2205983da04489aa188a0327ba83fa7a340db0058f7e123808602f801201188ae00d40bf02180122fe8c0226e8921021c5523e58fa253540773df848e004801601d83560f286d245384f6020ce4a01140770d580160048f7e12384a201d8ed690f8e4a3918e4e0118792367850e8ae8c0615083daa4386a67fb4077123805f1bf8035011cc1a2798da5005c48e3408035004c48e02f835a0048d2e0058c623798116274805e12e40170058f7e02f801234b835a12388ae00184f5005c01602f80123dfa75636a83b637f89c208bac568e28b81005c0be0048d2e0d68f7e123801623e8c7a021811e03887927f09e6e3058daa07c8cbe03e857a0af832d004c0be0d68f7e123850a020801634e858e1628daa129810201d8802011801215a40bf0ca8f7e123872a021937627b8e3a4038196148408713b82ed020cf7e123850a37c801612a8101005c35212381220058d0233788fa0208e462e88921020c122005848e23e80820e2807e02180bd020c122005848e340854233f811223e8cde33083523df8396125849a24887920f8851e03182ee08186121878e1e0db8b762e5852202089d6059a272288815e37e801a1a9858a0e780d9048cf7e123838e31e83923218386320864e02fd00e0ad8521005c3523df848e04780be34d801614540bf3df848e0d480be37c8daa68484f502fcc1a02f411f1bf937690f8e4614380bf34b8da5011c3523df848e12a810201183861bf88ae1e4a43e36aa681011c48e3df84aa040849201180fa004839631e8c8237c9fc279ba6c216380bd040c35231b810103ec4a612484aa0d48f7e01d8bfa3048daa3698dfe3898a3e29681be07540770d484f614d80e218786067f0839204e4047129849212a83523df848e01d8c1628e8bfa32080fa13d9fc219382ea01186060804117318810333780e103ec48e3df802e14d80121248a3a19384f61818571039c56e09940e314d87920f040d304f87621d980d2030c3360a9403b297803a03040d304f876604040c30c082ee088827900ec06286d835200da906116805a1a29da209c884200e82ba77340bb0cd83e9017cbca017a2f502ceb7e03b8f7502bc22a77c40a70ed81762748d2e08f40a304f81fa056a0021d980521b5810e8d6a57a044a90e09c800237a8de207688520c9409f0178a49018ca5a018409b02b81d5022c37600d406780b890680e406307a835295e86d600d405b0ce8251014c01a0148002016806609f81120d8878203fab1e0188dee0879da9019c01a9878052142805e86d4053014872a0d8827ea11827e044805202681aa019808a2418651022ddaa1339fad014c09a00680520278a5e02281121e09df286d81b5027c1de2838dfd014c09a0068dea098805e014409b8518019022c9be3798dea294828a) (ReplayFast.packedGroup 6 0xd84017005800f01f800600384d1005c07e9d7803e00280620218dea00d850a085806a016a7320a180160be889e2f1801d018e75e0028152018876200d806a0bb801a34f8091018c07e9d7800a09c803601f8002002a75e016a97600f806a0158286011a35a007889e3b6404701f93b100ec03a011806201baaca025406f011803a0d1ac56ab340630bb803a00f803602281ee030836236eaae1011c2ee00e80360eb8d021b9a4ea184862a11b403b002803a0a7a75e0cd82dd00ec03a01f800a10783369d783b900ec03e002806e00e817e00d403b01180362ccac5600d8e8627989baa9c803a0068376032404701e8046002806235480021d880b1011cdea01c8a32011407b01f8e8600f80422cb80060b98c7a0ab406f01e806e0bb407b0218073027803501bc206001803e002806e9d78bae06e8a3262a91528a9807209782c668f80ad01cc3360e8ab560e9406f01e8362081805ea33806e2f3800a01c803601a8286b15830a4fe8006020d8aa007406f002806e0f983369d783e901bc05e001800a01b808e15280820e8408f28a8bae25a8d822afa6f69108ef61ef826501bc00601b910245481b901ec08601e805e001800a06e9152440806e0f9803602380b901be8f2928817201b405f002816900ec03a017402b37a8de200a409701f85560d1800d011c07e011811a9008095024c21a024405f0178091032c71a30c40c71c684dd02ce47202440271c680ed008c02200580fe2418dee009407f01f80b100bcc5e9fb402b014802a132802d030c06a2374013046801223fa6dd02dc49e02440b300f80360d880a639840af91a809102ac47200d40a701a836100ec7f2024402f09a803a00b409f0158361020c082447409302780a69d780920d340a700280c1027e75e024c00a166408f1b98b46012a4a9006c1e200640870728019015c0560064083042801901fca5a006407b293801901dc0f6006406b0378019002c00a00640672c48091018c0060e0405f2468d19015c10e044404f1d98051012c106006404714c84e213e84ca75440430019df100ed62223f890a717402f7f69fd22409c6500ac956044802a00b806671f402f23f890a71e402b255802a044401300b80123b39d7500bddaa7aa84f2802402b80e9c82240a031008c022014401f11d818d005c016007808e8024027159808e25f9db1008ce3603a8235007c016023851280d401775d9dce13f9da9004c4fa1419e8d003c006004400b0b28ac685082fab1582ee0018bc6081800ab18803600f866223782760609ec28af81e20758afe288aa721428b32187846211180fe175829676881f6108800e2148842032400f167a3b60bf400b002819aa3f9bc6a46848a00182ee0c28ac600d803e075887a1dd81ce0038f460d1801377c8e2603f400f18a812d002c00a00f82ca00182ee0bea14209088de008862a0609ec202b80d5002c03e00d80060bba142002800e23783768af80fe3d18345003c03e0bb800a01f86720b286122b1800e0088305003cc7a02d80a6145400b0bba1421ca800a34f8229002c03e00182ee0c2a14277c800aa3f81360758072053400b1ca82ee8508d3d001c00600580123df8026ab2a506003800a0d48a16007a995002c02a00380260048f7e9418db21e0802e011800a0108f063da8ade2bf804a2e8a92e00e8575012c04200480263df8c0e941aaca003804a35c404700b802a3df8012009a506ab2800e01280460138192b15a211013c00e00980123dfa506ab287822798a3a01380d1011c02a00380260048f7e36ca506005878201080463c18f6a2b78afe01580b23e68ba2a4b813d015c7821d68069010c0120098f7e00aa506ab2800e0d2ac5611e402f3df8026004802a941aaca003804a00180169b48e52007862e083a35900acf7e0048026941aaca003804a14b8006005802a9b48c72319855d00ac02614b801631b8c7a157400f00980123df8db22e3a50600180162f482ca860880e04a9f5a1de99121698e7a3a08b762e58f0606981ae22582b2003807a13688deaac80f1003cf7e003402700981fa00b805e00580060048f7e00f82ee081801a0188042021a3860278a2a044886e0cd851a0c8802900bc02e00180123df8862015a45a01d8f0239e8f6a020803501dc00600480569168f7e00b886200580360df837642d862d015cf7e004802e218805620280769b382ed01dc0123df800600b8862015880a3c08e7a3da80769f180830dd822501dc0123c08f7e39e8f6a001802e21880562028016480822605e9f1e14a40570d7894a1e2402f005802e07e8f7e004807617d878202c8f9a015402f1e0801607e8f7e004807617d80b23e6802e1968ac600d82ee8e182f2027aad615185f901dc1fa01783369d78029010c0765a0808100bc04208e400f291800d007c04a0929466007802d017c016017826501ac0163e88069017cf9a0b3404f08c999a1838479001c006006402b00583a63e683b1001c04e00186ca00a404f)) (q (ReplayFast.packedGroup 3 0x28016006801e01380bd007c07e006803e002801600dac560c2a75e0258076015806a016827204f8bd20a187664fe801e2278065006c07e00f800a00d82ee081801a01d8056012806a01682860be8bc6020401b07582ee00d8376a5d822200a80321ca401701f803a002803e00582ee0018022142872aa5da8ca8b2802a2378d3e07b80b600680c60098dea7b1a0fe772802e789402b1428036029806a379809a02a402302280170088016014a75e00281521d880ad008c07e0108006005a36e00a80620088085018c0160d8402b01fa36e900802a003404301080161428dea) (ReplayFast.packedGroup 1 0x69d7807e007803634082ee008803e0028016006804e1d9800e09c8076015800237a8046004861e028402300280bd007c05e))) (ReplayFast.packedGroup 0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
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
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z317:=zu 6 0 [2,14,22] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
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
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z533:=zl 10 0 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z566:=zu 11 0 [10,9,15] (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z727:=zu 14 0 [15,12,30] (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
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
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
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
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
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
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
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
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1469:=zu 28 0 [29,30,12] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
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
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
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
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1946:=zu 37 0 [36,39,53] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2002:=zu 38 0 [39,34,54] (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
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
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2194:=zu 41 1 [43,45,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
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
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2752:=zu 53 0 [49,61,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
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
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3072:=zu 59 0 [51,43,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  intro h8 h16 h48 h70 h78 h88 h90 h94 h120 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u47 := (R u48 (R u45 (R u43 (zu 46 0 [47,44,42] (by decide)) 43) 45) 48)
  have u112 := (R u48 (m.sepC 47 (by decide)) 48)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33537 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 6 1 (by decide)),(R (zp false [23,27,63] [] 0 0 (by decide)) u88 88),bk1.1.1.1.1.2.1⟩,⟨Z995,(zp true [28,31] [16] 1 0 (by decide)),Z995,Z995⟩,⟨Z1615,(zp true [14,26,37] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z182,(zb 38 0 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),Z182⟩,⟨Z1111,(R (zp true [7,11,38] [] 0 0 (by decide)) u8 8),Z1111,Z1111⟩,⟨Z1850,(zp true [19,31,59] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R u120 Z2672 120),(R (R (zp false [5,17,29] [] 0 0 (by decide)) u70 70) u94 94),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z455,(zb 62 5 (by decide)),Z455,Z455⟩,⟨Z1306,(R (zp true [7,31,59] [] 0 0 (by decide)) u8 8),Z1306,Z1306⟩,⟨Z2026,(zp true [22,26,62] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R (zp false [6,23,29] [] 0 0 (by decide)) u88 88) u94 94),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(zp true [14,26] [16] 1 0 (by decide)),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨(R u90 Z1455 90),(zp true [11,26,41] [] 0 0 (by decide)),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2241 107),(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [18,23,63] [] 0 0 (by decide)) u88 88),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 17 5 (by decide)),(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),bk65.1.2.1.1.1⟩,⟨Z1017,(zp true [31,38] [32] 0 1 (by decide)),Z1017,Z1017⟩,⟨(R u16 Z1637 16),(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 44 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1153,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u8 8) u126 126),Z1153,Z1153⟩,⟨Z1881,(zp true [21,22,59] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (zp true [7,28] [32] 0 0 (by decide)) u8 8),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1360,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u8 8) u126 126),Z1360,Z1360⟩,⟨Z2079,(zp true [22,38,59] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨Z2975,(R (R (zp false [9,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z2975,Z2975⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [19,26] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1509,(R (zp true [11,31,61] [] 0 0 (by decide)) u126 126),Z1509,Z1509⟩,⟨bk107.2.1.1.2.2.1,(zp true [37,38,59] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R Z3234 u47 47),(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 23 2 (by decide)),(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),bk65.1.2.2.2.1.1⟩,⟨Z1044,(zp true [37,38] [32] 0 1 (by decide)),Z1044,Z1044⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z328,(zb 51 2 (by decide)),Z328,Z328⟩,⟨Z1187,(R (zp true [7,21,35] [] 0 0 (by decide)) u8 8),Z1187,Z1187⟩,⟨Z1939,(R (zp true [21,28,61] [] 0 0 (by decide)) u126 126),Z1939,Z1939⟩,⟨Z2807,(R (R (zp false [5,23,53] [] 0 0 (by decide)) u70 70) u88 88),Z2807,Z2807⟩⟩,⟨⟨Z565,(R (R (zp true [7,61] [32] 0 1 (by decide)) u8 8) u126 126),Z565,Z565⟩,⟨Z1407,(zp true [11,19,21] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨Z2175,(zp true [26,41,62] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [17,23,27] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u90 Z923 90),(zp true [21,35] [32] 0 1 (by decide)),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1577,(zp true [11,41,59] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk109.2.1.1.2.2.2,(R (R (zp false [5,29] [46] 0 1 (by decide)) u70 70) u94 94),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3265,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z141,(zb 31 0 (by decide)),(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),Z141⟩,⟨Z1095,(zp true [41,62] [16] 1 0 (by decide)),Z1095,Z1095⟩,⟨Z1781,(zp true [19,22,26] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨Z2628,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z2628,Z2628⟩⟩,⟨⟨Z349,(zb 59 2 (by decide)),Z349,Z349⟩,⟨Z1212,(R (zp true [7,26,37] [] 0 0 (by decide)) u8 8),Z1212,Z1212⟩,⟨Z1983,(R (zp true [21,37,61] [] 0 0 (by decide)) u126 126),Z1983,Z1983⟩,⟨Z2833,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u70 70) u94 94),Z2833,Z2833⟩⟩,⟨⟨Z618,(zp true [11,35] [32] 0 1 (by decide)),Z618,Z618⟩,⟨(R Z1435 u26 26),(zp true [11,21,41] [] 0 0 (by decide)),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk43.1.2.1.2.2.2,(zp true [28,59,62] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3092,(zp false [17,30,53] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨Z972,(zp true [22,41] [32] 0 1 (by decide)),Z972,Z972⟩,⟨Z1599,(zp true [14,21,31] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk109.2.1.2.2.1,(zp false [27,39] [40] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3319,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 10 3 (by decide)),(R (R (zp false [23,29,51] [] 0 0 (by decide)) u88 88) u94 94),bk65.1.1.1.1.2.1⟩,⟨Z999,(zp true [28,38] [32] 0 1 (by decide)),Z999,Z999⟩,⟨Z1619,(zp true [14,26,62] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨bk113.1.1.2.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z187,(zb 38 5 (by decide)),(zp false [33,53,57] [] 0 0 (by decide)),Z187⟩,⟨Z1115,(R (zp true [7,11,62] [] 0 0 (by decide)) u8 8),Z1115,Z1115⟩,⟨Z1859,(zp true [19,37,59] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2681,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),Z2681,Z2681⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (zp true [7,11] [32] 0 1 (by decide)) u8 8),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1341 90),(R (zp true [7,35,38] [] 0 0 (by decide)) u8 8),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2044,(zp true [22,28,62] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z732 16),(zp true [14,31] [32] 0 1 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1459,(zp true [11,28,31] [] 0 0 (by decide)),Z1459,Z1459⟩,⟨bk43.2.1.2.2.1.1,(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk109.2.2.1.2.1,(zp false [18,27,30] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 18 3 (by decide)),(R (zp false [23,53,63] [] 0 0 (by decide)) u88 88),bk1.1.2.1.2.2.1⟩,⟨Z1024,(zp true [31,59] [32] 0 1 (by decide)),Z1024,Z1024⟩,⟨(R u16 Z1642 16),(zp true [14,35,59] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(zb 47 0 (by decide)),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1157,(R (zp true [7,19,31] [] 0 0 (by decide)) u8 8),Z1157,Z1157⟩,⟨Z1885,(zp true [21,26,31] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2754,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),Z2754,Z2754⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,31] [32] 0 1 (by decide)) u8 8),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1382,(R (R (zp true [7,61,62] [] 0 0 (by decide)) u8 8) u126 126),Z1382,Z1382⟩,⟨(R u120 Z2087 120),(R (zp true [22,59,61] [] 0 0 (by decide)) u126 126),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R Z2993 u126 126),(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [19,31] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R Z1516 u94 94),(zp true [11,35,41] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk45.2.1.1.1.1,(R (zp true [37,59,61] [] 0 0 (by decide)) u126 126),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3238,(zp false [18,30,54] [] 0 0 (by decide)),Z3238,Z3238⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 24 2 (by decide)),(zp false [27,33,63] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1070,(zp true [37,59] [32] 0 1 (by decide)),Z1070,Z1070⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z332,(zb 53 1 (by decide)),Z332,Z332⟩,⟨Z1191,(R (zp true [7,21,59] [] 0 0 (by decide)) u8 8),Z1191,Z1191⟩,⟨Z1949,(zp true [21,31,38] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨(R Z2812 u56 56),(R (R (zp false [5,24,29] [] 0 0 (by decide)) u70 70) u94 94),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R u16 Z577 16),(zp true [11,14] [32] 0 1 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1411,(zp true [11,19,37] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨Z2194,(zp true [28,31,59] [] 0 0 (by decide)),Z2194,Z2194⟩,⟨Z3052,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),Z3052,Z3052⟩⟩,⟨⟨(R u90 Z929 90),(zp true [21,59] [16] 1 0 (by decide)),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1581,(zp true [11,59,62] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk109.1.2.1.2.2.1,(zp false [6,54] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3271,(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(m.conC 11 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R Z166 u8 8)⟩,⟨Z1099,(zp true [59,62] [32] 0 1 (by decide)),Z1099,Z1099⟩,⟨Z1807,(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),Z1807,Z1807⟩,⟨(R Z2651 u56 56),(R (zp false [5,6,18] [] 0 0 (by decide)) u70 70),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z386,(m.conC 1 (by decide)),Z386,Z386⟩,⟨(R (R Z1226 u8 8) u56 56),(R (zp true [7,26,62] [] 0 0 (by decide)) u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z1993 u70 70),(R (zp true [21,38,61] [] 0 0 (by decide)) u126 126),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u120 Z2869 120),(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [11,38] [32] 0 1 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u90 Z1443 90),(zp true [11,22,26] [] 0 0 (by decide)),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk107.1.2.2.2.2.1,(zp true [31,35,41] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3099,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z3099,Z3099⟩⟩,⟨⟨Z982,(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),Z982,Z982⟩,⟨Z1603,(zp true [14,21,41] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3328,(zp false [20,33,51] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 11 4 (by decide)),(R (R (zp false [23,29,63] [] 0 0 (by decide)) u88 88) u94 94),bk65.1.1.1.1.2.2⟩,⟨Z1003,(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),Z1003,Z1003⟩,⟨Z1623,(zp true [14,28,59] [] 0 0 (by decide)),Z1623,Z1623⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z191,(zb 41 2 (by decide)),(zp false [54,57,63] [] 0 0 (by decide)),Z191⟩,⟨(R (R (R Z1145 u70 70) u88 88) u94 94),(R (zp true [7,14,26] [] 0 0 (by decide)) u8 8),(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R (R Z1145 u70 70) u88 88) u94 94)⟩,⟨Z1867,(zp true [19,59,62] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨bk49.2.2.1.2.1,(R (R (zp false [5,18,23] [] 0 0 (by decide)) u70 70) u88 88),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (zp true [7,19] [16] 1 0 (by decide)) u8 8),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1348 90),(R (zp true [7,37,41] [] 0 0 (by decide)) u8 8),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2049,(zp true [22,31,59] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2946,(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z772 u80 80),(zp true [14,41] [32] 0 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1471,(zp true [11,28,59] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨(R u48 bk43.2.1.2.2.1.2 48),(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),(R u48 bk43.2.1.2.2.1.2 48),(R u48 bk43.2.1.2.2.1.2 48)⟩,⟨Z3176,(zp false [18,27,53] [] 0 0 (by decide)),Z3176,Z3176⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 20 0 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.2.2⟩,⟨Z1031,(zp true [31,62] [32] 0 1 (by decide)),Z1031,Z1031⟩,⟨Z1647,(zp true [14,37,59] [] 0 0 (by decide)),Z1647,Z1647⟩,⟨bk113.1.2.2.1.1,(zp false [3,20,39] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R Z272 u14 14),(zb 47 4 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1161,(R (zp true [7,19,41] [] 0 0 (by decide)) u8 8),Z1161,Z1161⟩,⟨Z1889,(zp true [21,26,41] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R u120 Z2763 120),(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,37] [32] 0 1 (by decide)) u8 8),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1387,(zp true [11,14,28] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨(R Z2097 u112 112),(zp true [26,28,62] [] 0 0 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨bk43.2.2.2.1.1,(zp false [17,18,51] [] 0 0 (by decide)),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨Z883,(zp true [21,22] [16] 1 0 (by decide)),Z883,Z883⟩,⟨Z1528,(zp true [11,37,41] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk45.2.1.1.2.2.2,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3252,(zp false [18,33,53] [] 0 0 (by decide)),Z3252,Z3252⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 26 2 (by decide)),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.1⟩,⟨Z1077,(zp true [37,62] [32] 0 1 (by decide)),Z1077,Z1077⟩,⟨Z1754,(zp true [19,21,31] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.2.1.2.2.1,(zp false [3,27,39] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z336,(zb 54 0 (by decide)),Z336,Z336⟩,⟨(R Z1195 u88 88),(R (zp true [7,22,31] [] 0 0 (by decide)) u8 8),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1962,(zp true [21,31,62] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨(R u120 Z2818 120),(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z593,(zp true [11,22] [32] 0 1 (by decide)),Z593,Z593⟩,⟨Z1420,(zp true [11,19,62] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨Z2201,(zp true [28,35,59] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z3067,(R (zp false [17,23,63] [] 0 0 (by decide)) u88 88),Z3067,Z3067⟩⟩,⟨⟨Z958,(zp true [21,62] [16] 1 0 (by decide)),Z958,Z958⟩,⟨Z1585,(zp true [14,19,31] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨(R u109 Z2328 109),(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u48 Z3280 48),(R (zp false [20,23,63] [] 0 0 (by decide)) u88 88),(R u48 Z3280 48),(R u48 Z3280 48)⟩⟩⟩,⟨⟨⟨Z174,(zb 34 4 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z174⟩,⟨Z1103,(R (zp true [7,11,19] [] 0 0 (by decide)) u8 8),Z1103,Z1103⟩,⟨bk107.1.1.2.2.2.2,(zp true [19,26,41] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u120 Z2660 120),(R (zp false [5,6,54] [] 0 0 (by decide)) u70 70),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(zb 61 2 (by decide)),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R Z1276 u26 26),(R (zp true [7,28,41] [] 0 0 (by decide)) u8 8),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2002,(R (zp true [21,59,61] [] 0 0 (by decide)) u126 126),Z2002,Z2002⟩,⟨(R u120 Z2877 120),(R (zp false [5,57,63] [] 0 0 (by decide)) u70 70),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [11,61] [16] 0 0 (by decide)) u126 126),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1447,(zp true [11,22,41] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨bk107.1.2.2.2.1.1,(zp true [31,37,41] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3103,(R (R (zp false [18,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z3103,Z3103⟩⟩,⟨⟨Z986,(zp true [26,31] [32] 0 1 (by decide)),Z986,Z986⟩,⟨Z1607,(zp true [14,22,26] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3357,(R (R (zp false [23,24,29] [] 0 0 (by decide)) u88 88) u94 94),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 17 0 (by decide)),(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),bk65.1.1.2.1.1⟩,⟨Z1007,(zp true [31,37] [16] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1630,(zp true [14,31,37] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨(R u113 Z2521 113),(zp false [3,18,24] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 42 2 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1149,(R (zp true [7,14,37] [] 0 0 (by decide)) u8 8),Z1149,Z1149⟩,⟨Z1876,(zp true [21,22,31] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk113.2.2.2.1.1,(R (zp false [5,18,54] [] 0 0 (by decide)) u70 70),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (zp true [7,22] [32] 0 0 (by decide)) u8 8),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R u90 Z1355 90) u94 94),(R (zp true [7,38,41] [] 0 0 (by decide)) u8 8),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u48 Z2060 48),(zp true [22,37,41] [] 0 0 (by decide)),(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨Z2958,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z2958,Z2958⟩⟩,⟨⟨Z776,(zp true [14,62] [32] 0 1 (by decide)),Z776,Z776⟩,⟨Z1490,(zp true [11,31,37] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk107.2.1.2.1.2.1,(zp true [35,38,62] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3182,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z3182,Z3182⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 20 5 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.2.1⟩,⟨(R Z1038 u88 88),(zp true [35,41] [32] 0 1 (by decide)),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z1674 u80 80) u94 94),(zp true [14,38,59] [] 0 0 (by decide)),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z320,(zb 48 2 (by decide)),Z320,Z320⟩,⟨Z1168,(R (zp true [7,21,22] [] 0 0 (by decide)) u8 8),Z1168,Z1168⟩,⟨bk109.1.1.2.2.1,(zp true [21,28,31] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u120 Z2776 120),(R (R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u88 88) u94 94),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [7,41] [32] 0 1 (by decide)) u8 8),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1394,(zp true [11,14,41] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [26,35,38] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk107.2.2.2.1.2.2,(zp false [17,20,30] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R Z908 u26 26),(zp true [21,28] [32] 0 1 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1573,(zp true [11,38,41] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk109.1.2.2.2.1,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3261,(zp false [18,39,63] [] 0 0 (by decide)),Z3261,Z3261⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 28 1 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.2.1⟩,⟨Z1090,(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),Z1090,Z1090⟩,⟨Z1775,(zp true [19,21,41] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z344,(zb 57 4 (by decide)),Z344,Z344⟩,⟨(R Z1199 u88 88),(R (R (zp true [7,22,61] [] 0 0 (by decide)) u8 8) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1972,(zp true [21,35,59] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨(R u120 Z2822 120),(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u94 94),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z614 u80 80),(zp true [11,28] [32] 0 1 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1430,(zp true [11,21,31] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨Z2205,(zp true [28,37,62] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨Z3075,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z3075,Z3075⟩⟩,⟨⟨Z968,(zp true [22,31] [32] 0 1 (by decide)),Z968,Z968⟩,⟨Z1589,(zp true [14,19,62] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R u48 bk45.2.2.1.1.2.2 48),(R (R (zp false [23,29] [40] 1 0 (by decide)) u88 88) u94 94),(R u48 bk45.2.2.1.1.2.2 48),(R u48 bk45.2.2.1.1.2.2 48)⟩,⟨(R u120 Z3299 120),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨Z178,(zb 35 3 (by decide)),(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),Z178⟩,⟨Z1107,(R (zp true [7,11,28] [] 0 0 (by decide)) u8 8),Z1107,Z1107⟩,⟨Z1837,(zp true [19,31,35] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨(R u120 Z2666 120),(R (R (zp false [5,9,29] [] 0 0 (by decide)) u70 70) u94 94),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 62 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u90 Z1284 90),(R (zp true [7,31,35] [] 0 0 (by decide)) u8 8),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2018 u47 47),(zp true [22,26,31] [] 0 0 (by decide)),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u120 (R Z2888 u88 88) 120),(zp false [6,18,30] [] 0 0 (by decide)),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(zp true [11,62] [32] 0 1 (by decide)),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u90 Z1451 90),(zp true [11,26,28] [] 0 0 (by decide)),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk107.2.1.1.1.2.1,(zp true [31,38,59] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk45.2.2.2.1.1,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z991,(zp true [26,41] [32] 0 1 (by decide)),Z991,Z991⟩,⟨Z1611,(zp true [14,22,59] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk49.1.1.2.2.2.2,(zp false [30,54] [46] 0 1 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3375,(R (zp false [23,27,39] [] 0 0 (by decide)) u88 88),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 6 4 (by decide)),(R (R (zp false [23,29,30] [] 0 0 (by decide)) u88 88) u94 94),bk1.1.1.1.2.1⟩,⟨Z996,(zp true [28,31] [32] 0 1 (by decide)),Z996,Z996⟩,⟨Z1616,(zp true [14,26,41] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z184,(zb 38 1 (by decide)),(zp false [30,53,63] [] 0 0 (by decide)),Z184⟩,⟨Z1112,(R (zp true [7,11,41] [] 0 0 (by decide)) u8 8),Z1112,Z1112⟩,⟨Z1853,(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),Z1853,Z1853⟩,⟨(R u120 Z2673 120),(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z459,(R (zp true [7] [16,32] 1 0 (by decide)) u8 8),Z459,Z459⟩,⟨(R u90 Z1335 90),(R (R (zp true [7,31,61] [] 0 0 (by decide)) u8 8) u126 126),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2032,(zp true [22,28,31] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2893,(R (zp false [6,23,53] [] 0 0 (by decide)) u88 88),Z2893,Z2893⟩⟩,⟨⟨Z724,(zp true [14,26] [32] 0 1 (by decide)),Z724,Z724⟩,⟨Z1456,(zp true [11,26,59] [] 0 0 (by decide)),Z1456,Z1456⟩,⟨Z2242,(zp true [31,41,62] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 18 0 (by decide)),(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),(R u65 Z34 65)⟩,⟨Z1018,(zp true [31,41] [16] 1 0 (by decide)),Z1018,Z1018⟩,⟨(R u16 Z1639 16),(zp true [14,31,62] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk49.1.2.1.2.1,(zp false [3,18,53] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 44 2 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1154,(R (zp true [7,14,62] [] 0 0 (by decide)) u8 8),Z1154,Z1154⟩,⟨Z1882,(R (zp true [21,22,61] [] 0 0 (by decide)) u126 126),Z1882,Z1882⟩,⟨Z2731,(R (R (zp false [5,20,29] [] 0 0 (by decide)) u70 70) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [7,28] [32] 0 1 (by decide)) u8 8),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1362,(R (zp true [7,41,62] [] 0 0 (by decide)) u8 8),Z1362,Z1362⟩,⟨(R u120 Z2081 120),(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u90 Z2976 90),(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [19,26] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1513 u94 94),(zp true [11,31,62] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk107.2.2.1.1.1,(zp true [37,41,59] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R Z3235 u47 47),(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 23 4 (by decide)),(zp false [27,30,53] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1063,(zp true [37,41] [16] 1 0 (by decide)),Z1063,Z1063⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [14,41,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.2.1.2.1,(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z329,(zb 51 4 (by decide)),Z329,Z329⟩,⟨Z1188,(R (zp true [7,21,37] [] 0 0 (by decide)) u8 8),Z1188,Z1188⟩,⟨Z1943,(zp true [21,28,62] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R Z2809 u56 56),(R (R (zp false [5,23,54] [] 0 0 (by decide)) u70 70) u88 88),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u16 Z566 16),(R (zp true [7,62] [16] 1 0 (by decide)) u8 8),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1408,(zp true [11,19,22] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨Z2176,(R (zp true [26,59,61] [] 0 0 (by decide)) u126 126),Z2176,Z2176⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u90 Z924 90),(zp true [21,37] [32] 0 1 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1578,(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),Z1578,Z1578⟩,⟨bk109.2.1.1.1.2,(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R u48 Z3267 48),(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),(R u48 Z3267 48),(R u48 Z3267 48)⟩⟩⟩,⟨⟨⟨Z161,(zb 31 2 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z161⟩,⟨Z1096,(zp true [41,62] [32] 0 1 (by decide)),Z1096,Z1096⟩,⟨Z1782,(zp true [19,22,28] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨Z2648,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z2648,Z2648⟩⟩,⟨⟨Z350,(m.conC 8 (by decide)),Z350,Z350⟩,⟨(R Z1223 u56 56),(R (zp true [7,26,41] [] 0 0 (by decide)) u8 8),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1986,(zp true [21,37,62] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨Z2839,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),Z2839,Z2839⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [11,37] [16] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u90 Z1440 90),(zp true [11,21,59] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3093,(zp false [17,30,63] [] 0 0 (by decide)),Z3093,Z3093⟩⟩,⟨⟨Z979,(zp true [22,59] [32] 0 0 (by decide)),Z979,Z979⟩,⟨Z1600,(zp true [14,21,35] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [27,63] [40] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3321,(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 11 0 (by decide)),(R (R (zp false [23,29,53] [] 0 0 (by decide)) u88 88) u94 94),bk65.1.1.1.2.1⟩,⟨Z1000,(zp true [28,41] [32] 0 1 (by decide)),Z1000,Z1000⟩,⟨Z1620,(zp true [14,28,31] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z188,(zb 39 1 (by decide)),(zp false [33,57,63] [] 0 0 (by decide)),Z188⟩,⟨Z1128,(R (zp true [7,14,19] [] 0 0 (by decide)) u8 8),Z1128,Z1128⟩,⟨Z1862,(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),Z1862,Z1862⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (zp true [7,14] [16] 1 0 (by decide)) u8 8),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1342 90),(R (zp true [7,35,41] [] 0 0 (by decide)) u8 8),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2046,(zp true [22,31,35] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z750 u47 47),(zp true [14,35] [32] 0 1 (by decide)),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1464,(zp true [11,28,35] [] 0 0 (by decide)),Z1464,Z1464⟩,⟨bk43.2.1.2.1.1,(zp true [35,37,38] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R Z3153 u126 126),(zp false [18,27,33] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 18 4 (by decide)),(R (zp false [23,57,63] [] 0 0 (by decide)) u88 88),bk1.1.2.1.1.2.2⟩,⟨Z1025,(R (zp true [31,61] [16] 1 0 (by decide)) u126 126),Z1025,Z1025⟩,⟨Z1643,(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),Z1643,Z1643⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(zb 47 1 (by decide)),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1158,(R (zp true [7,19,35] [] 0 0 (by decide)) u8 8),Z1158,Z1158⟩,⟨Z1886,(zp true [21,26,35] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R Z2755 u56 56),(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,35] [32] 0 0 (by decide)) u8 8),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1383,(zp true [11,14,19] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨Z2088,(zp true [22,59,62] [] 0 0 (by decide)),Z2088,Z2088⟩,⟨Z2999,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [19,59] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R Z1517 u94 94),(zp true [11,35,59] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk45.1.2.2.1.2.1,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3244,(zp false [18,30,57] [] 0 0 (by decide)),Z3244,Z3244⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 24 4 (by decide)),(zp false [27,39,53] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1071,(R (zp true [37,61] [16] 1 0 (by decide)) u126 126),Z1071,Z1071⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [19,21,22] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.2.1.1.1.2.2,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨Z333,(zb 53 2 (by decide)),Z333,Z333⟩,⟨Z1192,(R (R (zp true [7,21,61] [] 0 0 (by decide)) u8 8) u126 126),Z1192,Z1192⟩,⟨Z1955,(zp true [21,31,41] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨(R u120 Z2815 120),(R (R (zp false [5,27,29] [] 0 0 (by decide)) u70 70) u94 94),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z579,(zp true [11,19] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1413,(zp true [11,19,41] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨Z2196,(R (zp true [28,31,61] [] 0 0 (by decide)) u126 126),Z2196,Z2196⟩,⟨Z3061,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z3061,Z3061⟩⟩,⟨⟨Z932,(zp true [21,59] [32] 0 1 (by decide)),Z932,Z932⟩,⟨Z1582,(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),Z1582,Z1582⟩,⟨bk109.1.2.1.2.1,(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R u48 Z3274 48),(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),(R u48 Z3274 48),(R u48 Z3274 48)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(zb 33 1 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R Z167 u8 8)⟩,⟨Z1100,(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),Z1100,Z1100⟩,⟨bk107.1.1.2.1.2.2,(zp true [19,22,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R Z2653 u56 56),(R (R (zp false [5,6,23] [] 0 0 (by decide)) u70 70) u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(zb 61 0 (by decide)),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (zp true [7,28,31] [] 0 0 (by decide)) u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z1994 u70 70),(zp true [21,41,59] [] 0 0 (by decide)),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u120 Z2871 120),(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [11,41] [16] 1 0 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1444,(zp true [11,22,28] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨bk107.1.2.2.2.2.2,(zp true [31,35,59] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3100,(zp false [18,20,30] [] 0 0 (by decide)),Z3100,Z3100⟩⟩,⟨⟨Z983,(zp true [22,62] [32] 0 1 (by decide)),Z983,Z983⟩,⟨Z1604,(zp true [14,21,59] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3351,(zp false [20,33,63] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 14 0 (by decide)),(R (zp false [23,30,33] [] 0 0 (by decide)) u88 88),bk65.1.1.2.1.2.1⟩,⟨Z1004,(zp true [28,62] [32] 0 1 (by decide)),Z1004,Z1004⟩,⟨Z1624,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),Z1624,Z1624⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,17,63] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z192,(zb 41 3 (by decide)),Z192,Z192⟩,⟨(R (R Z1146 u70 70) u94 94),(R (zp true [7,14,28] [] 0 0 (by decide)) u8 8),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1870,(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),Z1870,Z1870⟩,⟨bk113.2.2.1.2.1,(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [7,19] [32] 0 1 (by decide)) u8 8),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1349 90),(R (zp true [7,37,59] [] 0 0 (by decide)) u8 8),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2050,(R (zp true [22,31,61] [] 0 0 (by decide)) u126 126),Z2050,Z2050⟩,⟨Z2949,(zp false [6,30,63] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨(R Z773 u80 80),(zp true [14,59] [32] 0 1 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1472,(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),Z1472,Z1472⟩,⟨bk43.2.1.1.2.2.2,(zp true [35,38,41] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3179,(zp false [18,27,63] [] 0 0 (by decide)),Z3179,Z3179⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 20 1 (by decide)),(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.1⟩,⟨Z1035,(zp true [35,37] [32] 0 1 (by decide)),Z1035,Z1035⟩,⟨Z1658,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Z1658,Z1658⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,20,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(m.conC 10 (by decide)),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1164,(R (zp true [7,19,59] [] 0 0 (by decide)) u8 8),Z1164,Z1164⟩,⟨Z1890,(zp true [21,26,59] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R u120 Z2764 120),(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [7,38] [32] 0 0 (by decide)) u8 8),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1388,(zp true [11,14,31] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [26,31,35] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,18,63] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z904 u26 26),(zp true [21,22] [32] 0 1 (by decide)),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1534,(zp true [11,37,59] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨(R (R u45 Z2312 45) u47 47),(R (zp true [59,61,62] [] 0 0 (by decide)) u126 126),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3255,(zp false [18,39,53] [] 0 0 (by decide)),Z3255,Z3255⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 26 4 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.2.1⟩,⟨Z1082,(zp true [38,41] [32] 0 1 (by decide)),Z1082,Z1082⟩,⟨Z1755,(zp true [19,21,35] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.2.1.2.1.2.1,(zp false [3,27,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z340,(m.conC 3 (by decide)),Z340,Z340⟩,⟨(R Z1196 u88 88),(R (zp true [7,22,37] [] 0 0 (by decide)) u8 8),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1964,(zp true [21,35,37] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R u120 Z2819 120),(R (R (zp false [5,29,30] [] 0 0 (by decide)) u70 70) u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z605,(zp true [11,26] [16] 1 0 (by decide)),Z605,Z605⟩,⟨Z1421,(zp true [11,21,22] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨Z2202,(zp true [28,37,41] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨Z3070,(zp false [17,27,51] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨Z959,(zp true [21,62] [32] 0 1 (by decide)),Z959,Z959⟩,⟨Z1586,(zp true [14,19,41] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨Z2329,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),Z2329,Z2329⟩,⟨(R u48 Z3283 48),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),(R u48 Z3283 48),(R u48 Z3283 48)⟩⟩⟩,⟨⟨⟨Z175,(zb 35 0 (by decide)),(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),Z175⟩,⟨Z1104,(R (zp true [7,11,21] [] 0 0 (by decide)) u8 8),Z1104,Z1104⟩,⟨bk107.1.1.2.2.2.1,(zp true [19,26,59] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u120 Z2661 120),(R (zp false [5,6,63] [] 0 0 (by decide)) u70 70),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zb 61 4 (by decide)),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1278 u26 26),(R (zp true [7,28,59] [] 0 0 (by decide)) u8 8),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2003,(zp true [21,59,62] [] 0 0 (by decide)),Z2003,Z2003⟩,⟨(R u120 Z2878 120),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1448,(zp true [11,22,59] [] 0 0 (by decide)),Z1448,Z1448⟩,⟨bk107.1.2.2.1.2.2,(zp true [31,37,59] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3104,(R (zp false [18,23,30] [] 0 0 (by decide)) u88 88),Z3104,Z3104⟩⟩,⟨⟨Z988,(zp true [26,35] [32] 0 1 (by decide)),Z988,Z988⟩,⟨Z1608,(zp true [14,22,28] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk49.1.1.1.2.1,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3359,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u94 94),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 17 1 (by decide)),(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),bk65.1.1.2.2.2.1⟩,⟨Z1008,(zp true [31,37] [16] 1 0 (by decide)),Z1008,Z1008⟩,⟨(R u16 Z1631 16),(zp true [14,31,38] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2522,(zp false [3,18,27] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 42 3 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1150,(R (zp true [7,14,38] [] 0 0 (by decide)) u8 8),Z1150,Z1150⟩,⟨Z1877,(zp true [21,22,37] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [5,18,63] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u78 Z498 78),(R (zp true [7,22] [32] 0 1 (by decide)) u8 8),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (zp true [7,38,59] [] 0 0 (by decide)) u8 8),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R (R Z2072 u8 8) u56 56),(zp true [22,37,59] [] 0 0 (by decide)),(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,⟨Z2960,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),Z2960,Z2960⟩⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(zp true [19,21] [16] 1 0 (by decide)),(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1503,(zp true [11,31,38] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk107.2.1.2.2.1.1,(R (zp true [35,59,61] [] 0 0 (by decide)) u126 126),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3184,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z3184,Z3184⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 22 3 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.2⟩,⟨(R Z1040 u88 88),(zp true [35,59] [32] 0 1 (by decide)),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R (R Z1675 u80 80) u88 88) u94 94),(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),(R (R (R Z1675 u80 80) u88 88) u94 94),(R (R (R Z1675 u80 80) u88 88) u94 94)⟩,⟨bk113.1.2.2.2.1,(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R Z321 u8 8),(zb 48 4 (by decide)),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1173,(R (zp true [7,21,26] [] 0 0 (by decide)) u8 8),Z1173,Z1173⟩,⟨bk109.1.1.2.1.2,(zp true [21,28,35] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2779,(R (R (zp false [5,23,33] [] 0 0 (by decide)) u70 70) u88 88),Z2779,Z2779⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,59] [32] 0 0 (by decide)) u8 8),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1395,(zp true [11,14,59] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [26,37,41] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk107.2.2.2.1.2.1,(zp false [17,20,51] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R u90 Z920 90),(zp true [21,31] [16] 1 0 (by decide)),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1574,(zp true [11,38,59] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk109.2.1.1.1.1,(R (R (zp false [5,23] [40] 1 0 (by decide)) u70 70) u88 88),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3262,(zp false [18,53,54] [] 0 0 (by decide)),Z3262,Z3262⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 29 2 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),bk65.2.1.1.1.2.1⟩,⟨Z1091,(zp true [38,62] [32] 0 1 (by decide)),Z1091,Z1091⟩,⟨Z1778,(zp true [19,21,59] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z346,(m.conC 2 (by decide)),Z346,Z346⟩,⟨Z1202,(R (zp true [7,22,62] [] 0 0 (by decide)) u8 8),Z1202,Z1202⟩,⟨Z1975,(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),Z1975,Z1975⟩,⟨(R u120 Z2823 120),(R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u94 94),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z615,(zp true [11,31] [16] 1 0 (by decide)),Z615,Z615⟩,⟨Z1431,(zp true [11,21,35] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨Z2206,(zp true [28,38,59] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨Z3077,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z3077,Z3077⟩⟩,⟨⟨Z969,(zp true [22,35] [32] 0 1 (by decide)),Z969,Z969⟩,⟨Z1590,(zp true [14,21,22] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk45.2.1.2.2.1,(R (R (zp false [23,29] [46] 0 1 (by decide)) u88 88) u94 94),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R u120 Z3308 120),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨Z179,(zb 37 0 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),Z179⟩,⟨Z1108,(R (zp true [7,11,31] [] 0 0 (by decide)) u8 8),Z1108,Z1108⟩,⟨Z1838,(zp true [19,31,37] [] 0 0 (by decide)),Z1838,Z1838⟩,⟨(R u120 Z2667 120),(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 62 2 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u90 Z1286 90),(R (zp true [7,31,37] [] 0 0 (by decide)) u8 8),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2020 u47 47),(zp true [22,26,41] [] 0 0 (by decide)),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u120 (R Z2889 u88 88) 120),(zp false [6,18,53] [] 0 0 (by decide)),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(zp true [14,21] [16] 1 0 (by decide)),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R u90 Z1452 90),(zp true [11,26,31] [] 0 0 (by decide)),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk107.1.2.1.2.2.2,(R (zp true [31,38,61] [] 0 0 (by decide)) u126 126),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk45.2.2.2.2.2.2,(R (zp false [18,23,53] [] 0 0 (by decide)) u88 88),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨Z992,(zp true [26,59] [32] 0 1 (by decide)),Z992,Z992⟩,⟨Z1612,(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),Z1612,Z1612⟩,⟨(R u49 Z2505 49),(R (R (zp false [3,5,23] [] 0 0 (by decide)) u70 70) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3378,(R (zp false [23,27,51] [] 0 0 (by decide)) u88 88),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 9 2 (by decide)),(R (R (zp false [23,29,33] [] 0 0 (by decide)) u88 88) u94 94),bk1.1.1.2.1.2.1⟩,⟨Z997,(zp true [28,35] [32] 0 1 (by decide)),Z997,Z997⟩,⟨Z1617,(zp true [14,26,59] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z185,(zb 38 2 (by decide)),(zp false [30,54,63] [] 0 0 (by decide)),Z185⟩,⟨Z1113,(R (zp true [7,11,59] [] 0 0 (by decide)) u8 8),Z1113,Z1113⟩,⟨Z1856,(zp true [19,31,62] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨Z2674,(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),Z2674,Z2674⟩⟩,⟨⟨Z474,(R (zp true [7,11] [16] 1 0 (by decide)) u8 8),Z474,Z474⟩,⟨(R u90 Z1336 90),(R (zp true [7,31,62] [] 0 0 (by decide)) u8 8),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2038,(zp true [22,28,59] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨bk49.2.2.2.1.1,(R (zp false [6,23,63] [] 0 0 (by decide)) u88 88),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z727 16),(zp true [14,28] [32] 0 1 (by decide)),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1457,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z1457,Z1457⟩,⟨(R u48 bk43.2.1.2.1.2.2 48),(R (zp true [31,59,61] [] 0 0 (by decide)) u126 126),(R u48 bk43.2.1.2.1.2.2 48),(R u48 bk43.2.1.2.1.2.2 48)⟩,⟨bk109.2.2.2.2.1,(zp false [18,24,30] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z35,(zb 18 1 (by decide)),(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),Z35⟩,⟨Z1019,(zp true [31,41] [32] 0 1 (by decide)),Z1019,Z1019⟩,⟨Z1640,(zp true [14,35,38] [] 0 0 (by decide)),Z1640,Z1640⟩,⟨bk49.1.2.2.2.1,(zp false [3,18,57] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 44 4 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1155,(R (zp true [7,19,21] [] 0 0 (by decide)) u8 8),Z1155,Z1155⟩,⟨Z1883,(zp true [21,22,62] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨Z2734,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),Z2734,Z2734⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (zp true [7,31] [16] 1 0 (by decide)) u8 8),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1365,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u8 8) u126 126),Z1365,Z1365⟩,⟨Z2082,(zp true [22,41,59] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨(R u90 Z2987 90),(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [19,28] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1514 u94 94),(zp true [11,35,37] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R Z2294 u112 112),(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨(R Z3236 u47 47),(zp false [18,30,39] [] 0 0 (by decide)),(R Z3236 u47 47),(R Z3236 u47 47)⟩⟩⟩,⟨⟨⟨Z88,(zb 23 5 (by decide)),(zp false [27,33,39] [] 0 0 (by decide)),Z88⟩,⟨Z1064,(zp true [37,41] [32] 0 1 (by decide)),Z1064,Z1064⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp true [14,59,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨Z2575,(R (zp false [3,23,57] [] 0 0 (by decide)) u88 88),Z2575,Z2575⟩⟩,⟨⟨Z330,(zb 51 5 (by decide)),Z330,Z330⟩,⟨Z1189,(R (zp true [7,21,38] [] 0 0 (by decide)) u8 8),Z1189,Z1189⟩,⟨Z1944,(zp true [21,31,35] [] 0 0 (by decide)),Z1944,Z1944⟩,⟨(R Z2810 u56 56),(R (R (zp false [5,23,57] [] 0 0 (by decide)) u70 70) u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z568,(R (zp true [7,62] [32] 0 0 (by decide)) u8 8),Z568,Z568⟩,⟨Z1409,(zp true [11,19,28] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨Z2177,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),Z2177,Z2177⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u90 Z926 90),(zp true [21,41] [16] 1 0 (by decide)),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1579,(zp true [11,41,62] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3268,(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(zb 31 4 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R Z162 u8 8)⟩,⟨Z1097,(R (zp true [59,61] [32] 0 1 (by decide)) u126 126),Z1097,Z1097⟩,⟨Z1784,(zp true [19,22,41] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨(R Z2649 u56 56),(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z351,(zb 59 4 (by decide)),Z351,Z351⟩,⟨(R (R Z1224 u8 8) u56 56),(R (zp true [7,26,59] [] 0 0 (by decide)) u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z1991 u70 70),(zp true [21,38,41] [] 0 0 (by decide)),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u120 Z2867 120),(R (zp false [5,30,63] [] 0 0 (by decide)) u70 70),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [11,37] [16] 1 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 Z1441 90),(R (zp true [11,21,61] [] 0 0 (by decide)) u126 126),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨bk43.2.1.1.2.1.2,(zp true [31,35,37] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3097,(zp false [17,33,63] [] 0 0 (by decide)),Z3097,Z3097⟩⟩,⟨⟨Z980,(zp true [22,59] [32] 0 1 (by decide)),Z980,Z980⟩,⟨Z1601,(zp true [14,21,37] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [27,63] [46] 0 1 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3322,(zp false [20,30,53] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 11 1 (by decide)),(R (R (zp false [23,29,54] [] 0 0 (by decide)) u88 88) u94 94),bk65.1.1.1.2.2.1⟩,⟨Z1001,(zp true [28,59] [32] 0 1 (by decide)),Z1001,Z1001⟩,⟨Z1621,(zp true [14,28,37] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨bk113.1.2.1.1.1,(zp false [3,17,27] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z189,(zb 41 0 (by decide)),(zp false [39,53,63] [] 0 0 (by decide)),Z189⟩,⟨(R (R (R Z1142 u70 70) u88 88) u94 94),(R (zp true [7,14,21] [] 0 0 (by decide)) u8 8),(R (R (R Z1142 u70 70) u88 88) u94 94),(R (R (R Z1142 u70 70) u88 88) u94 94)⟩,⟨Z1863,(zp true [19,38,59] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk49.2.2.1.1.1,(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩⟩,⟨⟨(R u78 Z486 78),(R (zp true [7,14] [32] 0 0 (by decide)) u8 8),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1343 90),(R (R (zp true [7,35,61] [] 0 0 (by decide)) u8 8) u126 126),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2047,(zp true [22,31,37] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z764,(zp true [14,37] [32] 0 1 (by decide)),Z764,Z764⟩,⟨Z1466,(zp true [11,28,37] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨(R u48 bk43.2.1.2.2.2.1 48),(zp true [35,37,41] [] 0 0 (by decide)),(R u48 bk43.2.1.2.2.2.1 48),(R u48 bk43.2.1.2.2.2.1 48)⟩,⟨Z3169,(zp false [18,27,39] [] 0 0 (by decide)),Z3169,Z3169⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 18 5 (by decide)),(zp false [24,27,39] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1029,(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),Z1029,Z1029⟩,⟨(R u16 Z1644 16),(zp true [14,35,62] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,20,30] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R Z270 u8 8),(zb 47 2 (by decide)),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1159,(R (zp true [7,19,37] [] 0 0 (by decide)) u8 8),Z1159,Z1159⟩,⟨Z1887,(zp true [21,26,37] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R Z2757 u56 56),(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z533,(R (zp true [7,35] [32] 0 1 (by decide)) u8 8),Z533,Z533⟩,⟨Z1384,(zp true [11,14,21] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨(R u120 Z2091 120),(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨bk43.2.2.2.2.1.2,(zp false [17,18,27] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [19,59] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1521,(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),Z1521,Z1521⟩,⟨bk45.1.2.1.2.2.2,(R (zp true [38,59,61] [] 0 0 (by decide)) u126 126),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3246,(zp false [18,30,63] [] 0 0 (by decide)),Z3246,Z3246⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 26 0 (by decide)),(zp false [27,39,63] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1072,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z1072,Z1072⟩,⟨Z1731,(zp true [19,21,26] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,27,30] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z334,(zb 53 4 (by decide)),Z334,Z334⟩,⟨Z1193,(R (zp true [7,21,62] [] 0 0 (by decide)) u8 8),Z1193,Z1193⟩,⟨Z1956,(zp true [21,31,59] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨(R u120 Z2816 120),(R (zp false [5,27,33] [] 0 0 (by decide)) u70 70),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u16 Z582 16),(zp true [11,21] [16] 1 0 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1418,(zp true [11,19,59] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨Z2198,(zp true [28,31,62] [] 0 0 (by decide)),Z2198,Z2198⟩,⟨Z3063,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),Z3063,Z3063⟩⟩,⟨⟨Z936,(R (zp true [21,61] [16] 1 0 (by decide)) u126 126),Z936,Z936⟩,⟨Z1583,(zp true [14,19,21] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk109.1.2.1.1.2,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R u48 Z3276 48),(R (zp false [20,23,54] [] 0 0 (by decide)) u88 88),(R u48 Z3276 48),(R u48 Z3276 48)⟩⟩⟩,⟨⟨⟨Z172,(zb 33 2 (by decide)),(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),Z172⟩,⟨Z1101,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),Z1101,Z1101⟩,⟨bk107.1.1.2.2.1.2,(zp true [19,26,28] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R Z2654 u56 56),(R (R (zp false [5,6,29] [] 0 0 (by decide)) u70 70) u94 94),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(zb 61 1 (by decide)),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1254,(R (zp true [7,28,37] [] 0 0 (by decide)) u8 8),Z1254,Z1254⟩,⟨(R Z1995 u70 70),(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u120 Z2872 120),(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [11,41] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1445,(zp true [11,22,31] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3101,(zp false [18,20,33] [] 0 0 (by decide)),Z3101,Z3101⟩⟩,⟨⟨Z984,(zp true [26,28] [32] 0 1 (by decide)),Z984,Z984⟩,⟨Z1605,(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),Z1605,Z1605⟩,⟨(R u48 (R u16 Z2455 16) 48),(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),(R u48 (R u16 Z2455 16) 48),(R u48 (R u16 Z2455 16) 48)⟩,⟨Z3352,(zp false [20,39,51] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 14 4 (by decide)),(R (zp false [23,30,63] [] 0 0 (by decide)) u88 88),bk65.1.1.2.1.2.2⟩,⟨Z1005,(zp true [31,35] [16] 1 0 (by decide)),Z1005,Z1005⟩,⟨Z1625,(zp true [14,28,62] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,18,20] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z193,(zb 41 4 (by decide)),Z193,Z193⟩,⟨(R (R (R Z1147 u70 70) u88 88) u94 94),(R (zp true [7,14,31] [] 0 0 (by decide)) u8 8),(R (R (R Z1147 u70 70) u88 88) u94 94),(R (R (R Z1147 u70 70) u88 88) u94 94)⟩,⟨Z1873,(zp true [21,22,26] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨bk113.2.2.1.1.2.2,(R (R (zp false [5,18,29] [] 0 0 (by decide)) u70 70) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R u90 Z495 90),(R (zp true [7,21] [16] 1 0 (by decide)) u8 8),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1353 90),(R (R (zp true [7,37,61] [] 0 0 (by decide)) u8 8) u126 126),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u48 Z2051 48),(zp true [22,31,62] [] 0 0 (by decide)),(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨Z2952,(zp false [6,33,39] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1473,(zp true [11,28,62] [] 0 0 (by decide)),Z1473,Z1473⟩,⟨bk43.2.1.1.2.2.1,(zp true [35,38,59] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3180,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z3180,Z3180⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 20 2 (by decide)),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),bk1.1.2.2.2.1.1⟩,⟨(R Z1036 u88 88),(zp true [35,38] [16] 1 0 (by decide)),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u94 94),(zp true [14,37,62] [] 0 0 (by decide)),(R (R (R Z1672 u80 80) u88 88) u94 94),(R (R (R Z1672 u80 80) u88 88) u94 94)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [3,23,24] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z300,(zb 47 5 (by decide)),Z300,Z300⟩,⟨Z1166,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u8 8) u126 126),Z1166,Z1166⟩,⟨bk45.1.1.2.2.1,(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u120 Z2772 120),(R (R (zp false [5,23,24] [] 0 0 (by decide)) u70 70) u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,38] [32] 0 1 (by decide)) u8 8),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1391,(zp true [11,14,35] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R Z905 u26 26),(zp true [21,26] [16] 1 0 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3258,(zp false [18,39,54] [] 0 0 (by decide)),Z3258,Z3258⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 26 5 (by decide)),(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.1⟩,⟨Z1083,(zp true [38,59] [32] 0 0 (by decide)),Z1083,Z1083⟩,⟨Z1756,(zp true [19,21,37] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.2.1.2.1.1,(zp false [3,27,53] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z341,(zb 54 5 (by decide)),Z341,Z341⟩,⟨(R Z1197 u88 88),(R (zp true [7,22,41] [] 0 0 (by decide)) u8 8),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1969,(zp true [21,35,38] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨(R u120 Z2820 120),(R (R (zp false [5,29,33] [] 0 0 (by decide)) u70 70) u94 94),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z612 u80 80),(zp true [11,26] [32] 0 1 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1422,(zp true [11,21,26] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨Z2203,(zp true [28,37,59] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨Z3072,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z3072,Z3072⟩⟩,⟨⟨Z960,(zp true [22,26] [32] 0 1 (by decide)),Z960,Z960⟩,⟨Z1587,(zp true [14,19,59] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨(R u48 bk45.2.2.1.1.2.1 48),(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),(R u48 bk45.2.2.1.1.2.1 48),(R u48 bk45.2.2.1.1.2.1 48)⟩,⟨(R u120 Z3295 120),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨Z176,(zb 35 1 (by decide)),(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),Z176⟩,⟨Z1105,(R (zp true [7,11,22] [] 0 0 (by decide)) u8 8),Z1105,Z1105⟩,⟨bk107.1.2.1.1.1,(zp true [19,26,62] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2663,(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),Z2663,Z2663⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(zb 62 0 (by decide)),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u90 Z1281 90),(R (R (zp true [7,28,61] [] 0 0 (by decide)) u8 8) u126 126),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2006,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),Z2006,Z2006⟩,⟨(R u120 Z2880 120),(zp false [6,17,63] [] 0 0 (by decide)),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [11,61] [32] 0 0 (by decide)) u126 126),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1449,(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),Z1449,Z1449⟩,⟨bk107.1.2.2.1.1,(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3105,(R (zp false [18,23,33] [] 0 0 (by decide)) u88 88),Z3105,Z3105⟩⟩,⟨⟨Z989,(zp true [26,37] [32] 0 1 (by decide)),Z989,Z989⟩,⟨Z1609,(zp true [14,22,31] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3372,(R (zp false [23,27,30] [] 0 0 (by decide)) u88 88),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 17 2 (by decide)),(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),bk65.1.1.2.2.1.1⟩,⟨Z1009,(zp true [31,37] [32] 0 1 (by decide)),Z1009,Z1009⟩,⟨(R u16 Z1633 16),(zp true [14,31,41] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 42 4 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1151,(R (zp true [7,14,41] [] 0 0 (by decide)) u8 8),Z1151,Z1151⟩,⟨Z1878,(zp true [21,22,38] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨bk113.2.2.1.2.2.1,(R (R (zp false [5,20,23] [] 0 0 (by decide)) u70 70) u88 88),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u90 Z499 90),(R (zp true [7,26] [32] 0 0 (by decide)) u8 8),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (zp true [7,38,62] [] 0 0 (by decide)) u8 8),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2076,(R (zp true [22,37,61] [] 0 0 (by decide)) u126 126),Z2076,Z2076⟩,⟨Z2963,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),Z2963,Z2963⟩⟩,⟨⟨(R u48 (R u16 Z787 16) 48),(zp true [19,21] [32] 0 1 (by decide)),(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨Z1506,(zp true [11,31,41] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk107.2.1.2.1.1,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3211,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 23 0 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.1⟩,⟨(R Z1041 u88 88),(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z1676 u80 80) u88 88),(zp true [14,38,62] [] 0 0 (by decide)),(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [3,23,33] [] 0 0 (by decide)) u88 88),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R Z323 u8 8),(zb 51 0 (by decide)),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1185,(R (zp true [7,21,28] [] 0 0 (by decide)) u8 8),Z1185,Z1185⟩,⟨bk109.1.1.2.2.2.2,(zp true [21,28,37] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2785 u126 126),(R (R (zp false [5,23,39] [] 0 0 (by decide)) u70 70) u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,59] [32] 0 1 (by decide)) u8 8),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1397,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),Z1397,Z1397⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.2.1.1,(zp false [17,20,53] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z921,(zp true [21,31] [32] 0 1 (by decide)),Z921,Z921⟩,⟨Z1575,(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),Z1575,Z1575⟩,⟨bk109.1.2.2.1.2,(R (R (zp false [5,23] [46] 0 1 (by decide)) u70 70) u88 88),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3263,(zp false [18,53,57] [] 0 0 (by decide)),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 29 5 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),bk65.2.1.1.1.2.2⟩,⟨Z1093,(zp true [41,59] [32] 0 1 (by decide)),Z1093,Z1093⟩,⟨Z1779,(R (zp true [19,21,61] [] 0 0 (by decide)) u126 126),Z1779,Z1779⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z347,(zb 59 0 (by decide)),Z347,Z347⟩,⟨Z1203,(R (zp true [7,26,28] [] 0 0 (by decide)) u8 8),Z1203,Z1203⟩,⟨Z1980,(zp true [21,35,62] [] 0 0 (by decide)),Z1980,Z1980⟩,⟨Z2828,(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),Z2828,Z2828⟩⟩,⟨⟨(R Z616 u80 80),(zp true [11,31] [32] 0 1 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1432,(zp true [11,21,37] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk43.1.2.2.2.1.2,(zp true [28,38,62] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3078,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z3078,Z3078⟩⟩,⟨⟨Z970,(zp true [22,37] [32] 0 1 (by decide)),Z970,Z970⟩,⟨Z1591,(zp true [14,21,26] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨(R (R Z3313 u112 112) u126 126),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R (R Z3313 u112 112) u126 126),(R (R Z3313 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨Z180,(zb 37 1 (by decide)),(zp false [30,33,57] [] 0 0 (by decide)),Z180⟩,⟨Z1109,(R (zp true [7,11,35] [] 0 0 (by decide)) u8 8),Z1109,Z1109⟩,⟨Z1843,(zp true [19,31,38] [] 0 0 (by decide)),Z1843,Z1843⟩,⟨Z2669,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),Z2669,Z2669⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 62 3 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u90 Z1287 90),(R (zp true [7,31,38] [] 0 0 (by decide)) u8 8),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2021 u47 47),(zp true [22,26,59] [] 0 0 (by decide)),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u120 (R Z2890 u88 88) 120),(zp false [6,18,63] [] 0 0 (by decide)),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(zp true [14,21] [32] 0 1 (by decide)),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨(R u90 Z1453 90),(zp true [11,26,35] [] 0 0 (by decide)),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨bk107.1.2.1.2.2.1,(zp true [31,38,62] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk45.2.2.2.2.2.1,(R (zp false [18,23,54] [] 0 0 (by decide)) u88 88),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨Z993,(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),Z993,Z993⟩,⟨Z1613,(zp true [14,26,28] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨bk113.1.1.1.2.1,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3380,(R (zp false [23,27,53] [] 0 0 (by decide)) u88 88),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 9 4 (by decide)),(R (R (zp false [23,29,39] [] 0 0 (by decide)) u88 88) u94 94),(R u1 Z18 1)⟩,⟨Z998,(zp true [28,37] [32] 0 1 (by decide)),Z998,Z998⟩,⟨Z1618,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1618,Z1618⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z186,(zb 38 3 (by decide)),(zp false [33,39,51] [] 0 0 (by decide)),Z186⟩,⟨Z1114,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u8 8) u126 126),Z1114,Z1114⟩,⟨Z1858,(zp true [19,37,41] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2678,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),Z2678,Z2678⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (zp true [7,11] [32] 0 0 (by decide)) u8 8),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1337 90),(R (zp true [7,35,37] [] 0 0 (by decide)) u8 8),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2043,(R (zp true [22,28,61] [] 0 0 (by decide)) u126 126),Z2043,Z2043⟩,⟨bk49.2.2.2.2.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk49.2.2.2.2.1,bk49.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z729 16),(zp true [14,31] [16] 1 0 (by decide)),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1458,(zp true [11,26,62] [] 0 0 (by decide)),Z1458,Z1458⟩,⟨bk43.2.1.2.1.2.1,(zp true [31,59,62] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 18 2 (by decide)),(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),bk1.1.2.1.2.1.2⟩,⟨Z1023,(zp true [31,59] [16] 1 0 (by decide)),Z1023,Z1023⟩,⟨(R u16 Z1641 16),(zp true [14,35,41] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,18,63] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R Z244 u70 70),(m.conC 4 (by decide)),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1156,(R (zp true [7,19,22] [] 0 0 (by decide)) u8 8),Z1156,Z1156⟩,⟨Z1884,(zp true [21,26,28] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2752,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),Z2752,Z2752⟩⟩,⟨⟨Z512,(R (zp true [7,31] [32] 0 0 (by decide)) u8 8),Z512,Z512⟩,⟨Z1381,(R (zp true [7,59,62] [] 0 0 (by decide)) u8 8),Z1381,Z1381⟩,⟨(R u120 Z2085 120),(zp true [22,41,62] [] 0 0 (by decide)),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u90 Z2988 90),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [19,31] [16] 1 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R Z1515 u94 94),(zp true [11,35,38] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk45.1.2.2.2.1,(zp true [37,41,62] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R Z3237 u47 47),(zp false [18,30,53] [] 0 0 (by decide)),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 24 1 (by decide)),(zp false [27,33,53] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1065,(zp true [37,59] [32] 0 0 (by decide)),Z1065,Z1065⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [14,59,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [3,23,63] [] 0 0 (by decide)) u88 88),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z331,(zb 53 0 (by decide)),Z331,Z331⟩,⟨Z1190,(R (zp true [7,21,41] [] 0 0 (by decide)) u8 8),Z1190,Z1190⟩,⟨Z1946,(zp true [21,31,37] [] 0 0 (by decide)),Z1946,Z1946⟩,⟨(R Z2811 u56 56),(R (R (zp false [5,23,63] [] 0 0 (by decide)) u70 70) u88 88),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [7,62] [32] 0 1 (by decide)) u8 8),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1410,(zp true [11,19,31] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨Z2178,(zp true [28,31,38] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z3047,(R (zp false [17,23,33] [] 0 0 (by decide)) u88 88),Z3047,Z3047⟩⟩,⟨⟨(R u90 Z927 90),(zp true [21,41] [32] 0 1 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1580,(R (zp true [11,59,61] [] 0 0 (by decide)) u126 126),Z1580,Z1580⟩,⟨bk109.1.2.2.1.1,(zp false [6,30] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u48 Z3270 48),(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),(R u48 Z3270 48),(R u48 Z3270 48)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(zb 31 5 (by decide)),(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),(R Z164 u8 8)⟩,⟨Z1098,(zp true [59,62] [32] 0 0 (by decide)),Z1098,Z1098⟩,⟨bk43.1.1.2.1.2.2,(zp true [19,22,59] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R Z2650 u56 56),(zp false [3,30,33] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z352,(m.conC 0 (by decide)),Z352,Z352⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R (zp true [7,26,61] [] 0 0 (by decide)) u8 8) u126 126),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z1992 u70 70),(zp true [21,38,59] [] 0 0 (by decide)),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u120 Z2868 120),(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [11,37] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 Z1442 90),(zp true [11,21,62] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R (R u43 Z2225 43) u47 47),(zp true [31,35,38] [] 0 0 (by decide)),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z3098,(zp false [18,20,27] [] 0 0 (by decide)),Z3098,Z3098⟩⟩,⟨⟨Z981,(R (zp true [22,61] [16] 1 0 (by decide)) u126 126),Z981,Z981⟩,⟨Z1602,(zp true [14,21,38] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3326,(zp false [20,33,39] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 11 2 (by decide)),(R (R (zp false [23,29,57] [] 0 0 (by decide)) u88 88) u94 94),bk65.1.1.1.1.1⟩,⟨Z1002,(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),Z1002,Z1002⟩,⟨Z1622,(zp true [14,28,41] [] 0 0 (by decide)),Z1622,Z1622⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z190,(zb 41 1 (by decide)),(zp false [39,57,63] [] 0 0 (by decide)),Z190⟩,⟨(R (R Z1143 u88 88) u94 94),(R (zp true [7,14,22] [] 0 0 (by decide)) u8 8),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1866,(R (zp true [19,59,61] [] 0 0 (by decide)) u126 126),Z1866,Z1866⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [5,17,63] [] 0 0 (by decide)) u70 70),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u90 Z488 90),(R (zp true [7,14] [32] 0 1 (by decide)) u8 8),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1347 90),(R (zp true [7,35,62] [] 0 0 (by decide)) u8 8),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2048,(zp true [22,31,41] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2942,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z767,(zp true [14,38] [32] 0 1 (by decide)),Z767,Z767⟩,⟨Z1469,(zp true [11,28,41] [] 0 0 (by decide)),Z1469,Z1469⟩,⟨(R u48 bk43.2.1.2.2.2.2 48),(zp true [35,37,59] [] 0 0 (by decide)),(R u48 bk43.2.1.2.2.2.2 48),(R u48 bk43.2.1.2.2.2.2 48)⟩,⟨Z3171,(zp false [18,27,51] [] 0 0 (by decide)),Z3171,Z3171⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 19 2 (by decide)),(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.2.1⟩,⟨Z1030,(zp true [31,62] [16] 1 0 (by decide)),Z1030,Z1030⟩,⟨(R u16 Z1645 16),(zp true [14,37,41] [] 0 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,20,33] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(zb 47 3 (by decide)),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1160,(R (zp true [7,19,38] [] 0 0 (by decide)) u8 8),Z1160,Z1160⟩,⟨Z1888,(zp true [21,26,38] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R Z2760 u56 56),(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,37] [32] 0 0 (by decide)) u8 8),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1385,(zp true [11,14,26] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨(R u120 Z2094 120),(zp true [26,28,31] [] 0 0 (by decide)),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [19,62] [16] 1 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1523,(zp true [11,35,62] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk45.1.2.1.2.2.1,(R (zp true [41,59,61] [] 0 0 (by decide)) u126 126),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3250,(zp false [18,33,39] [] 0 0 (by decide)),Z3250,Z3250⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 26 1 (by decide)),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.2.2⟩,⟨Z1076,(zp true [37,62] [16] 1 0 (by decide)),Z1076,Z1076⟩,⟨Z1742,(zp true [19,21,28] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,27,33] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z335,(zb 53 5 (by decide)),Z335,Z335⟩,⟨Z1194,(R (zp true [7,22,26] [] 0 0 (by decide)) u8 8),Z1194,Z1194⟩,⟨Z1959,(R (zp true [21,31,61] [] 0 0 (by decide)) u126 126),Z1959,Z1959⟩,⟨(R u120 Z2817 120),(R (zp false [5,27,39] [] 0 0 (by decide)) u70 70),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z589,(zp true [11,21] [32] 0 1 (by decide)),Z589,Z589⟩,⟨Z1419,(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),Z1419,Z1419⟩,⟨Z2200,(zp true [28,35,38] [] 0 0 (by decide)),Z2200,Z2200⟩,⟨Z3065,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),Z3065,Z3065⟩⟩,⟨⟨Z941,(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),Z941,Z941⟩,⟨Z1584,(zp true [14,19,28] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk109.2.1.2.1.1,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3277,(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z173,(zb 33 5 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z173⟩,⟨Z1102,(R (zp true [7,11,14] [] 0 0 (by decide)) u8 8),Z1102,Z1102⟩,⟨bk107.1.1.2.2.1.1,(zp true [19,26,37] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u120 Z2659 120),(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(m.conC 7 (by decide)),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R Z1275 u26 26),(R (zp true [7,28,38] [] 0 0 (by decide)) u8 8),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z1996,(zp true [21,41,62] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R u120 Z2874 120),(R (zp false [5,53,63] [] 0 0 (by decide)) u70 70),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [11,59] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1446,(zp true [11,22,37] [] 0 0 (by decide)),Z1446,Z1446⟩,⟨bk107.2.1.1.1.1,(zp true [31,35,62] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3102,(R (zp false [18,23,27] [] 0 0 (by decide)) u88 88),Z3102,Z3102⟩⟩,⟨⟨Z985,(zp true [26,31] [16] 1 0 (by decide)),Z985,Z985⟩,⟨Z1606,(zp true [14,21,62] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨(R u48 (R Z2456 u47 47) 48),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R u48 (R Z2456 u47 47) 48),(R u48 (R Z2456 u47 47) 48)⟩,⟨Z3353,(zp false [20,53,63] [] 0 0 (by decide)),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 14 5 (by decide)),(R (zp false [23,33,39] [] 0 0 (by decide)) u88 88),bk65.1.1.1.2.2.2⟩,⟨Z1006,(zp true [31,35] [32] 0 1 (by decide)),Z1006,Z1006⟩,⟨(R u16 Z1628 16),(zp true [14,31,35] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.1.1.1.1,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z194,(zb 42 0 (by decide)),Z194,Z194⟩,⟨Z1148,(R (zp true [7,14,35] [] 0 0 (by decide)) u8 8),Z1148,Z1148⟩,⟨Z1875,(zp true [21,22,28] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.2.1.1.1,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u78 Z496 78),(R (zp true [7,21] [32] 0 1 (by decide)) u8 8),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (zp true [7,37,62] [] 0 0 (by decide)) u8 8),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u48 Z2054 48),(zp true [22,35,59] [] 0 0 (by decide)),(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨Z2957,(zp false [6,53,54] [] 0 0 (by decide)),Z2957,Z2957⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1477,(zp true [11,31,35] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk43.2.2.1.1.1,(R (zp true [35,38,61] [] 0 0 (by decide)) u126 126),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3181,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z3181,Z3181⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 20 4 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.2.1⟩,⟨(R Z1037 u88 88),(zp true [35,38] [32] 0 1 (by decide)),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z1673 u88 88) u94 94),(zp true [14,38,41] [] 0 0 (by decide)),(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [3,23,27] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z317,(zb 48 1 (by decide)),Z317,Z317⟩,⟨Z1167,(R (zp true [7,19,62] [] 0 0 (by decide)) u8 8),Z1167,Z1167⟩,⟨bk109.1.1.2.1.1,(zp true [21,26,62] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u120 Z2773 120),(R (R (zp false [5,23,27] [] 0 0 (by decide)) u70 70) u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,41] [16] 1 0 (by decide)) u8 8),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1393,(zp true [11,14,37] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [26,31,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z906,(zp true [21,28] [16] 1 0 (by decide)),Z906,Z906⟩,⟨Z1572,(zp true [11,37,62] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3260,(zp false [18,39,57] [] 0 0 (by decide)),Z3260,Z3260⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 27 5 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.2⟩,⟨Z1089,(zp true [38,59] [32] 0 1 (by decide)),Z1089,Z1089⟩,⟨Z1772,(zp true [19,21,38] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.2.1.1.2.1,(zp false [3,27,63] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z343,(m.conC 9 (by decide)),Z343,Z343⟩,⟨(R Z1198 u88 88),(R (zp true [7,22,59] [] 0 0 (by decide)) u8 8),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1970,(zp true [21,35,41] [] 0 0 (by decide)),Z1970,Z1970⟩,⟨(R u120 Z2821 120),(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R Z613 u80 80),(zp true [11,28] [16] 1 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1423,(zp true [11,21,28] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨Z2204,(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),Z2204,Z2204⟩,⟨Z3073,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z3073,Z3073⟩⟩,⟨⟨Z967,(zp true [22,28] [32] 0 1 (by decide)),Z967,Z967⟩,⟨Z1588,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1588,Z1588⟩,⟨(R u48 bk45.2.2.1.1.1 48),(zp false [18,30] [46] 0 1 (by decide)),(R u48 bk45.2.2.1.1.1 48),(R u48 bk45.2.2.1.1.1 48)⟩,⟨Z3297,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z177,(zb 35 2 (by decide)),(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),Z177⟩,⟨Z1106,(R (zp true [7,11,26] [] 0 0 (by decide)) u8 8),Z1106,Z1106⟩,⟨Z1833,(zp true [19,28,62] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨(R u120 Z2665 120),(R (R (zp false [5,9,23] [] 0 0 (by decide)) u70 70) u88 88),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z406,(m.conC 6 (by decide)),Z406,Z406⟩,⟨(R u90 Z1283 90),(R (zp true [7,28,62] [] 0 0 (by decide)) u8 8),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z2017 u47 47),(zp true [22,26,28] [] 0 0 (by decide)),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u120 Z2883 120),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨(R u90 Z1450 90),(zp true [11,22,62] [] 0 0 (by decide)),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨bk107.2.1.1.2.1.1,(zp true [31,37,62] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z990,(zp true [26,38] [32] 0 1 (by decide)),Z990,Z990⟩,⟨Z1610,(zp true [14,22,41] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3373,(R (zp false [23,27,33] [] 0 0 (by decide)) u88 88),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 17 4 (by decide)),(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),bk65.1.1.2.2.1.2⟩,⟨Z1010,(zp true [31,38] [16] 1 0 (by decide)),Z1010,Z1010⟩,⟨Z1634,(zp true [14,31,59] [] 0 0 (by decide)),Z1634,Z1634⟩,⟨bk49.1.2.2.1.1,(zp false [3,18,30] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 44 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1152,(R (zp true [7,14,59] [] 0 0 (by decide)) u8 8),Z1152,Z1152⟩,⟨Z1879,(zp true [21,22,41] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u90 Z501 90),(R (zp true [7,26] [32] 0 1 (by decide)) u8 8),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (zp true [7,41,59] [] 0 0 (by decide)) u8 8),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u120 Z2078 120),(zp true [22,37,62] [] 0 0 (by decide)),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R Z2971 u26 26),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u48 (R u16 Z796 16) 48),(zp true [19,22] [32] 0 1 (by decide)),(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨Z1507,(zp true [11,31,59] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk107.2.1.1.2.2.2,(zp true [37,38,41] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R Z3232 u47 47),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),(R Z3232 u47 47),(R Z3232 u47 47)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 23 1 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.2.2⟩,⟨Z1042,(zp true [35,62] [32] 0 1 (by decide)),Z1042,Z1042⟩,⟨(R (R (R Z1677 u80 80) u88 88) u94 94),(zp true [14,41,59] [] 0 0 (by decide)),(R (R (R Z1677 u80 80) u88 88) u94 94),(R (R (R Z1677 u80 80) u88 88) u94 94)⟩,⟨bk113.2.1.1.1.1,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R Z324 u8 8),(zb 51 1 (by decide)),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1186,(R (zp true [7,21,31] [] 0 0 (by decide)) u8 8),Z1186,Z1186⟩,⟨bk109.1.1.2.2.2.1,(zp true [21,28,38] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2787,(R (R (zp false [5,23,51] [] 0 0 (by decide)) u70 70) u88 88),Z2787,Z2787⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [7,61] [32] 0 0 (by decide)) u8 8) u126 126),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1403,(zp true [11,14,62] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨Z2155,(zp true [26,37,62] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨bk107.2.2.1.2.2.2,(zp false [17,20,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z922,(zp true [21,35] [16] 1 0 (by decide)),Z922,Z922⟩,⟨Z1576,(zp true [11,38,62] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk109.2.1.1.2.1,(R (R (zp false [5,29] [40] 1 0 (by decide)) u70 70) u94 94),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3264,(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z139,(m.conC 5 (by decide)),(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),Z139⟩,⟨Z1094,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z1094,Z1094⟩,⟨Z1780,(zp true [19,21,62] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨Z2626,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z2626,Z2626⟩⟩,⟨⟨Z348,(zb 59 1 (by decide)),Z348,Z348⟩,⟨Z1206,(R (zp true [7,26,31] [] 0 0 (by decide)) u8 8),Z1206,Z1206⟩,⟨Z1981,(zp true [21,37,38] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨Z2831,(R (R (zp false [5,29,57] [] 0 0 (by decide)) u70 70) u94 94),Z2831,Z2831⟩⟩,⟨⟨(R Z617 u80 80),(zp true [11,35] [16] 1 0 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1433,(zp true [11,21,38] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk43.2.1.1.1.1,(R (zp true [28,59,61] [] 0 0 (by decide)) u126 126),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3083,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),Z3083,Z3083⟩⟩,⟨⟨Z971,(zp true [22,38] [32] 0 1 (by decide)),Z971,Z971⟩,⟨Z1592,(zp true [14,21,28] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3318,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z181,(zb 37 3 (by decide)),(zp false [30,33,63] [] 0 0 (by decide)),Z181⟩,⟨Z1110,(R (zp true [7,11,37] [] 0 0 (by decide)) u8 8),Z1110,Z1110⟩,⟨Z1849,(zp true [19,31,41] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨(R u120 Z2671 120),(R (R (zp false [5,17,23] [] 0 0 (by decide)) u70 70) u88 88),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 62 4 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1293,(R (zp true [7,31,41] [] 0 0 (by decide)) u8 8),Z1293,Z1293⟩,⟨(R Z2022 u47 47),(R (zp true [22,26,61] [] 0 0 (by decide)) u126 126),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(zp true [14,22] [32] 0 1 (by decide)),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R u90 Z1454 90),(zp true [11,26,37] [] 0 0 (by decide)),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨bk107.2.1.1.2.1.2,(zp true [31,41,59] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [18,23,57] [] 0 0 (by decide)) u88 88),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z994,(zp true [26,62] [32] 0 1 (by decide)),Z994,Z994⟩,⟨Z1614,(zp true [14,26,31] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp false [3,5,29] [] 0 0 (by decide)) u70 70) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3382,(R (zp false [23,27,57] [] 0 0 (by decide)) u88 88),Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
