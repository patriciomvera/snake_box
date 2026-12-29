import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s30036 : Store4 := (node (node (node (node (node (node (lf 4650039322884967428) (lf 205173) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 16015915) (lf 10878088920088) (lf 16015915) (lf 16015915)) (node (lf 14321218848908) (lf 8953905186140272) (lf 14321218848908) (lf 14321218848908)) (node (lf 17075330667) (lf 62472302) (lf 17075330667) (lf 17075330667))) (node (node (lf 3938827) (lf 15415080173592) (lf 3938827) (lf 3938827)) (node (lf 64320165) (lf 12528165343262) (lf 64320165) (lf 64320165)) (node (lf 6128983214411523140) (lf 114236) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 126583) (lf 13078997006374) (lf 126583) (lf 126583))) (node (node (lf 40184453) (lf 15419385626688) (lf 40184453) (lf 40184453)) (node (lf 17062723127) (lf 14183076237352) (lf 17062723127) (lf 17062723127)) (node (lf 38427) (lf 8176261622958088) (lf 38427) (lf 38427)) (node (lf 203659) (lf 14319173532732) (lf 203659) (lf 203659))) (node (node (lf 10069198377858070) (lf 12528165338128) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 20745735) (lf 8739768852584512) (lf 20745735) (lf 20745735)) (node (lf 62245573) (lf 32785885196) (lf 62245573) (lf 62245573)) (lf 202053))) (node (node (node (lf 5509637) (lf 215423) (lf 5509637) (lf 5509637)) (node (lf 28604965) (lf 15413589069848) (lf 28604965) (lf 28604965)) (node (lf 7825252091006094) (lf 28368257080) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 66969319) (lf 8174478674646052) (lf 66969319) (lf 66969319))) (node (node (lf 20191749) (lf 14178131155998) (lf 20191749) (lf 20191749)) (node (lf 24878337687) (lf 7050089782607902) (lf 24878337687) (lf 24878337687)) (node (lf 60999) (lf 5991119685426184) (lf 60999) (lf 60999)) (node (lf 127609) (lf 6697697913892906) (lf 127609) (lf 127609))) (node (node (lf 40185479) (lf 16519569137736) (lf 40185479) (lf 40185479)) (node (lf 17480567057566) (lf 15421642156072) (lf 17480567057566) (lf 17480567057566)) (node (lf 48719) (lf 14315162738700) (lf 48719) (lf 48719)) (node (lf 197903) (lf 27967135806) (lf 197903) (lf 197903))) (node (node (lf 30241275545) (lf 30089957392) (lf 30241275545) (lf 30241275545)) (node (lf 5912387943877872648) (lf 8953898743689280) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 60657319) (lf 27954552846) (lf 60657319) (lf 60657319)) (lf 215375))) (node (node (node (lf 51718789) (lf 26220194832) (lf 51718789) (lf 51718789)) (node (lf 62740111) (lf 7472301445513240) (lf 62740111) (lf 62740111)) (node (lf 15187876425) (lf 16247770109988) (lf 15187876425) (lf 15187876425)) (node (lf 32409244369) (lf 8316178236731428) (lf 32409244369) (lf 32409244369))) (node (node (lf 27824823943) (lf 27700010024) (lf 27824823943) (lf 27824823943)) (node (lf 8739115545) (lf 8950870523287582) (lf 8739115545) (lf 8739115545)) (node (lf 102039) (lf 8314800089090056) (lf 102039) (lf 102039)) (node (lf 8777846451450040) (lf 31720003626) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 21649239689) (lf 17482429013027) (lf 21649239689) (lf 21649239689)) (node (lf 25953923232) (lf 7895067696074806) (lf 25953923232) (lf 25953923232)) (node (lf 30257295520) (lf 6274519346467852) (lf 30257295520) (lf 30257295520)) (lf 210207)) (node (node (lf 10280713976038404) (lf 15418957791248) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 104011) (lf 8953350061613128) (lf 104011) (lf 104011)) (node (lf 33481411273) (lf 43073572) (lf 33481411273) (lf 33481411273)) (lf 211297))) (node (node (node (lf 9802355205) (lf 34142485520) (lf 9802355205) (lf 9802355205)) (node (lf 15179469329) (lf 8739763483875352) (lf 15179469329) (lf 15179469329)) (node (lf 32401365705) (lf 58545194) (lf 32401365705) (lf 32401365705)) (node (lf 16271074901) (lf 31718430756) (lf 16271074901) (lf 16271074901))) (node (node (lf 9575653213214728) (lf 14594749278262) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 16546355) (lf 14043220831272) (lf 16546355) (lf 16546355)) (node (lf 65385173) (lf 12112897269768) (lf 65385173) (lf 65385173)) (node (lf 65661164) (lf 31721576496) (lf 65661164) (lf 65661164))) (node (node (lf 81563) (lf 17488075881592) (lf 81563) (lf 81563)) (node (lf 5840188786643076100) (lf 8741141899952182) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 8530729332999330) (lf 8316175015505932) (lf 8530729332999330) (lf 8530729332999330)) (lf 210231)) (node (node (lf 7661178377) (lf 17482160576528) (lf 7661178377) (lf 7661178377)) (node (lf 14651005453) (lf 8740320487450702) (lf 14651005453) (lf 14651005453)) (node (lf 65920747) (lf 13081438616632) (lf 65920747) (lf 65920747)) (lf 212331)))) (node (node (node (node (lf 83589) (lf 213369) (lf 83589) (lf 83589)) (node (lf 11291149) (lf 7188490004479000) (lf 11291149) (lf 11291149)) (node (lf 106063) (lf 29972568076) (lf 106063) (lf 106063)) (node (lf 12885191691914318) (lf 6485353923890212) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 40704651) (lf 16513104905752) (lf 40704651) (lf 40704651)) (node (lf 32797451428) (lf 15414394376222) (lf 32797451428) (lf 32797451428)) (node (lf 16796599297220) (lf 60925544) (lf 16796599297220) (lf 16796599297220)) (node (lf 33353319) (lf 8319477040074790) (lf 33353319) (lf 33353319))) (node (node (lf 55913093) (lf 16518897262656) (lf 55913093) (lf 55913093)) (node (lf 33324575) (lf 17069305270312) (lf 33324575) (lf 33324575)) (node (lf 128735) (lf 8319473013542920) (lf 128735) (lf 128735)) (node (lf 208131) (lf 14319978842172) (lf 208131) (lf 208131))) (node (node (lf 25677872791) (lf 14177439071248) (lf 25677872791) (lf 25677872791)) (node (lf 52792967) (lf 8458431312731200) (lf 52792967) (lf 52792967)) (node (lf 60132005) (lf 5992632319232014) (lf 60132005) (lf 60132005)) (lf 201031))) (node (node (node (lf 18094597) (lf 26212320792) (lf 18094597) (lf 18094597)) (node (lf 50160299) (lf 6767926803721240) (lf 50160299) (lf 50160299)) (node (lf 107089) (lf 14522669618212) (lf 107089) (lf 107089)) (node (lf 15195757161) (lf 6486041118662692) (lf 15195757161) (lf 15195757161))) (node (node (lf 27417449604) (lf 15419376713758) (lf 27417449604) (lf 27417449604)) (node (lf 8668436978558118) (lf 7894514719031326) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 111315) (lf 11291504691208) (lf 111315) (lf 111315)) (node (lf 13237654830239832) (lf 24740655146) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 41758343) (lf 14183643782220) (lf 41758343) (lf 41758343)) (node (lf 11263474171670576) (lf 17072526508072) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 114383) (lf 6203738284902412) (lf 114383) (lf 114383)) (node (lf 220433) (lf 31189946436) (lf 220433) (lf 220433))) (node (node (lf 59081377) (lf 13218583964688) (lf 59081377) (lf 59081377)) (node (lf 31327621829) (lf 8458294947518536) (lf 31327621829) (lf 31327621829)) (node (lf 16270021221) (lf 22855832596) (lf 16270021221) (lf 16270021221)) (lf 211285))) (node (node (node (lf 18616839) (lf 27431573520) (lf 18616839) (lf 18616839)) (node (lf 16378902432910) (lf 8950045084254232) (lf 16378902432910) (lf 16378902432910)) (node (lf 15187876369) (lf 55397414) (lf 15187876369) (lf 15187876369)) (node (lf 32408720049) (lf 15964957603876) (lf 32408720049) (lf 32408720049))) (node (node (lf 10876100109) (lf 30115938344) (lf 10876100109) (lf 10876100109)) (node (lf 10985779033828392) (lf 8739901728136222) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 25473621) (lf 6203875186985992) (lf 25473621) (lf 25473621)) (node (lf 65147) (lf 13080339183664) (lf 65147) (lf 65147))) (node (node (lf 29167530633) (lf 17070927179860) (lf 29167530633) (lf 29167530633)) (node (lf 99907) (lf 7895342573983798) (lf 99907) (lf 99907)) (node (lf 118501) (lf 8174475453420556) (lf 118501) (lf 118501)) (lf 218399)) (node (node (lf 5299825683971458054) (lf 14045636759568) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 28089931) (lf 8458432923343948) (lf 28089931) (lf 28089931)) (node (lf 16524007557320) (lf 12254925841450) (lf 16524007557320) (lf 16524007557320)) (lf 218465))) (node (node (node (lf 9808650761) (lf 26212323352) (lf 9808650761) (lf 9808650761)) (node (lf 91699) (lf 8739900922829848) (lf 91699) (lf 91699)) (node (lf 15421268400328) (lf 16247773255728) (lf 15421268400328) (lf 15421268400328)) (node (lf 25579782195284) (lf 11704606938150) (lf 25579782195284) (lf 25579782195284))) (node (node (lf 39660179) (lf 16518894641206) (lf 39660179) (lf 39660179)) (node (lf 32274995) (lf 16517131430952) (lf 32274995) (lf 32274995)) (node (lf 59093657) (lf 12662653087752) (lf 59093657) (lf 59093657)) (node (lf 13449173917023294) (lf 13081412925496) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 41760395) (lf 20411592720) (lf 41760395) (lf 41760395)) (node (lf 28641168005) (lf 8953897401511990) (lf 28641168005) (lf 28641168005)) (node (lf 27576901) (lf 15961736378380) (lf 27576901) (lf 27576901)) (lf 210235)) (node (node (lf 6587435529) (lf 17070110579728) (lf 6587435529) (lf 6587435529)) (node (lf 5984022775292528652) (lf 8742244632813646) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 61707947) (lf 27959271484) (lf 61707947) (lf 61707947)) (lf 197999)))) (node (node (node (node (lf 83591) (lf 219513) (lf 83591) (lf 83591)) (node (lf 28595725) (lf 8736602387921944) (lf 28595725) (lf 28595725)) (node (lf 6020121941324106766) (lf 55384076) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 32409243343) (lf 8314941286140964) (lf 32409243343) (lf 32409243343))) (node (node (lf 44899979) (lf 17480959458328) (lf 44899979) (lf 44899979)) (node (lf 93751) (lf 6767927609027614) (lf 93751) (lf 93751)) (node (lf 45651) (lf 62504558) (lf 45651) (lf 45651)) (node (lf 65400551) (lf 12117460672554) (lf 65400551) (lf 65400551))) (node (node (lf 6565395) (lf 17480969944128) (lf 6565395) (lf 6565395)) (node (lf 34276212407) (lf 15420568410152) (lf 34276212407) (lf 34276212407)) (node (lf 128715) (lf 5780013988191244) (lf 128715) (lf 128715)) (node (lf 198921) (lf 54566972) (lf 198921) (lf 198921))) (node (node (lf 7824008820896918) (lf 17063668104208) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 9816541705) (lf 8458843629594688) (lf 9816541705) (lf 9816541705)) (node (lf 29150759) (lf 6696457205206030) (lf 29150759) (lf 29150759)) (lf 214345))) (node (node (node (lf 37032581) (lf 26222821411) (lf 37032581) (lf 37032581)) (node (lf 46485135) (lf 7471614250740760) (lf 46485135) (lf 46485135)) (node (lf 10892384785) (lf 14524548673572) (lf 10892384785) (lf 10892384785)) (node (lf 15195230801) (lf 8315628480913444) (lf 15195230801) (lf 15195230801))) (node (node (lf 10611335695) (lf 17480961031198) (lf 10611335695) (lf 10611335695)) (node (lf 8668436843023510) (lf 7895064474849310) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 111255) (lf 16376746007560) (lf 111255) (lf 111255)) (node (lf 13237654827085880) (lf 44595242) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 78361) (lf 16520106008652) (lf 78361) (lf 78361)) (node (lf 21998972989488) (lf 7050093003833398) (lf 21998972989488) (lf 21998972989488)) (node (lf 12391577405141072) (lf 7329638200133644) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 205077) (lf 32803711056) (lf 205077) (lf 205077))) (node (node (lf 20003) (lf 14592978742288) (lf 20003) (lf 20003)) (node (lf 31327621769) (lf 8739907365280840) (lf 31327621769) (lf 31327621769)) (node (lf 15194165801) (lf 11429486808100) (lf 15194165801) (lf 15194165801)) (lf 214359))) (node (node (node (lf 39654023) (lf 30107549712) (lf 39654023) (lf 39654023)) (node (lf 17064489) (lf 7895063669542936) (lf 17064489) (lf 17064489)) (node (lf 15192072721) (lf 29975148586) (lf 15192072721) (lf 15192072721)) (node (lf 16593399697584) (lf 8316590553594916) (lf 16593399697584) (lf 16593399697584))) (node (node (lf 6581131785) (lf 33337176104) (lf 6581131785) (lf 6581131785)) (node (lf 25952611993) (lf 8459663699918878) (lf 25952611993) (lf 25952611993)) (node (lf 25473609) (lf 8385306272746504) (lf 25473609) (lf 25473609)) (node (lf 128755) (lf 16378886649904) (lf 128755) (lf 128755))) (node (node (lf 7612490269928596) (lf 16522781974624) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 101059) (lf 7895480012938294) (lf 101059) (lf 101059)) (node (lf 117411) (lf 8174887770284044) (lf 117411) (lf 117411)) (lf 207141)) (node (node (lf 15829951136902) (lf 16519547359248) (lf 15829951136902) (lf 15829951136902)) (node (lf 61710027) (lf 8740320219015244) (lf 61710027) (lf 61710027)) (node (lf 29153899) (lf 14316510158890) (lf 29153899) (lf 29153899)) (lf 200035))) (node (node (node (lf 27017941639) (lf 13216056901656) (lf 27017941639) (lf 27017941639)) (node (lf 16654588003474) (lf 8740313239693336) (lf 16654588003474) (lf 16654588003474)) (node (lf 16522794080456) (lf 29980392508) (lf 16522794080456) (lf 16522794080456)) (node (lf 125683) (lf 6274935152992294) (lf 125683) (lf 125683))) (node (node (lf 11415071251) (lf 13770118172736) (lf 11415071251) (lf 11415071251)) (node (lf 11056284949308442) (lf 14044563013672) (lf 11056284949308442) (lf 11056284949308442)) (node (lf 47699) (lf 24731742216) (lf 47699) (lf 47699)) (node (lf 17557085609182) (lf 16242520913976) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 42281613) (lf 14039194284048) (lf 42281613) (lf 42281613)) (node (lf 8036082504795268) (lf 7895069038252096) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 30722629) (lf 7331424906542092) (lf 30722629) (lf 30722629)) (lf 211265)) (node (node (lf 14103628297) (lf 17070915889168) (lf 14103628297) (lf 14103628297)) (node (lf 31863445189) (lf 8741145926484052) (lf 31863445189) (lf 31863445189)) (node (lf 12814822679300172) (lf 49889342) (lf 12814822679300172) (lf 12814822679300172)) (lf 209263)))) (node (node (node (node (lf 99979) (lf 213919) (lf 99979) (lf 99979)) (node (lf 16015885) (lf 13764315336728) (lf 16015885) (lf 16015885)) (node (lf 32132931275) (lf 58530830) (lf 32132931275) (lf 32132931275)) (node (lf 63299279) (lf 6274522567693348) (lf 63299279) (lf 63299279))) (node (node (lf 72205) (lf 13216058474526) (lf 72205) (lf 72205)) (node (lf 5588619561984091158) (lf 7893827524258846) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 42567) (lf 8313150821636104) (lf 42567) (lf 42567)) (node (lf 66973415) (lf 8175029235770410) (lf 66973415) (lf 66973415))) (node (node (lf 8138259) (lf 14595423774792) (lf 8138259) (lf 8138259)) (node (lf 50163359) (lf 15420836846632) (lf 50163359) (lf 50163359)) (node (lf 25475669) (lf 10189288777740) (lf 25475669) (lf 25475669)) (node (lf 208137) (lf 62446652) (lf 208137) (lf 208137))) (node (node (lf 42286745) (lf 26862440464) (lf 42286745) (lf 42286745)) (node (lf 14112033289) (lf 8741143242129472) (lf 14112033289) (lf 14112033289)) (node (lf 61198023) (lf 16236883769358) (lf 61198023) (lf 61198023)) (lf 218445))) (node (node (node (lf 39131781) (lf 26213891088) (lf 39131781) (lf 39131781)) (node (lf 62743183) (lf 8949357889481752) (lf 62743183) (lf 62743183)) (node (lf 15192072783) (lf 15349987703844) (lf 15192072783) (lf 15192072783)) (node (lf 12955628752379952) (lf 8315765919867940) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 41754251) (lf 26222821416) (lf 41754251) (lf 41754251)) (node (lf 16257413687) (lf 7473126884546590) (lf 16257413687) (lf 16257413687)) (node (lf 114375) (lf 6203737748031496) (lf 114375) (lf 114375)) (node (lf 33481405113) (lf 26351274026) (lf 33481405113) (lf 33481405113))) (node (node (lf 9857679021583380) (lf 14596229081166) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 25954181793) (lf 7894517940256822) (lf 25954181793) (lf 25954181793)) (node (lf 24202299617360) (lf 5992769489751052) (lf 24202299617360) (lf 24202299617360)) (lf 214297)) (node (node (lf 85667) (lf 13769684058128) (lf 85667) (lf 85667)) (node (lf 8177095005538440) (lf 8951425916250184) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 33483510503) (lf 22053681188) (lf 33483510503) (lf 33483510503)) (lf 212315))) (node (node (node (lf 52252295) (lf 33337176080) (lf 52252295) (lf 52252295)) (node (lf 29655601) (lf 7262019845134360) (lf 29655601) (lf 29655601)) (node (lf 30253883081) (lf 15972893773866) (lf 30253883081) (lf 30253883081)) (node (lf 64349875) (lf 27960320036) (lf 64349875) (lf 64349875))) (node (node (lf 9573450028423176) (lf 13770115551286) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 65372857) (lf 8953344424468510) (lf 65372857) (lf 65372857)) (node (lf 23368217) (lf 8174474916549640) (lf 23368217) (lf 23368217)) (node (lf 65923821) (lf 8175854674803760) (lf 65923821) (lf 65923821))) (node (node (lf 79387) (lf 17074693664880) (lf 79387) (lf 79387)) (node (lf 11428729413) (lf 7895892329801782) (lf 11428729413) (lf 11428729413)) (node (lf 124651) (lf 23927481356) (lf 124651) (lf 124651)) (lf 202023)) (node (node (lf 14103629349) (lf 14595931543568) (lf 14103629349) (lf 14103629349)) (node (lf 10891859525) (lf 8952251086848076) (lf 10891859525) (lf 10891859525)) (node (lf 62773995) (lf 46219312) (lf 62773995) (lf 62773995)) (lf 201065))) (node (node (node (lf 26879528068) (lf 13770107686936) (lf 26879528068) (lf 26879528068)) (node (lf 47008405) (lf 8952244107526168) (lf 47008405) (lf 47008405)) (node (lf 108227) (lf 31733897276) (lf 108227) (lf 108227)) (node (lf 65399525) (lf 12666679619622) (lf 65399525) (lf 65399525))) (node (node (lf 18977856170500) (lf 14182435036224) (lf 18977856170500) (lf 18977856170500)) (node (lf 17071671) (lf 16518473613352) (lf 17071671) (lf 17071671)) (node (lf 42571) (lf 16785836374024) (lf 42571) (lf 42571)) (node (lf 8989227831901374) (lf 26354944056) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 40446092) (lf 16513104883728) (lf 40446092) (lf 40446092)) (node (lf 20746823) (lf 7262025213843520) (lf 20746823) (lf 20746823)) (node (lf 64344805) (lf 8319473550413836) (lf 64344805) (lf 64344805)) (lf 220481)) (node (node (lf 14107824649) (lf 17484844941328) (lf 14107824649) (lf 14107824649)) (node (lf 28105345677) (lf 8953901428043860) (lf 28105345677) (lf 28105345677)) (node (lf 63298253) (lf 54607952) (lf 63298253) (lf 63298253)) (lf 218023))))) (node (node (node (node (node (lf 69253) (lf 207221) (lf 69253) (lf 69253)) (node (lf 12867085) (lf 6414433812757528) (lf 12867085) (lf 12867085)) (node (lf 16245767640204) (lf 15347295998984) (lf 16245767640204) (lf 16245767640204)) (node (lf 17075330639) (lf 64045172) (lf 17075330639) (lf 17075330639))) (node (node (lf 11278859) (lf 15419375140888) (lf 11278859) (lf 11278859)) (node (lf 64320149) (lf 13215362732062) (lf 64320149) (lf 64320149)) (node (lf 6128138514200037396) (lf 16247776925758) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 33354359) (lf 15965226039334) (lf 33354359) (lf 33354359))) (node (node (lf 78485) (lf 16518473613347) (lf 78485) (lf 78485)) (node (lf 17062723103) (lf 14595394670632) (lf 17062723103) (lf 17062723103)) (node (lf 63003) (lf 26342361096) (lf 63003) (lf 63003)) (node (lf 204035) (lf 15968447265852) (lf 204035) (lf 204035))) (node (node (lf 10069198377858062) (lf 13215362726928) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 5876288089845695494) (lf 8950875086690368) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 62245541) (lf 12665895809038) (lf 62245541) (lf 62245541)) (lf 204101))) (node (node (node (lf 9703941) (lf 217471) (lf 9703941) (lf 9703941)) (node (lf 28592653) (lf 16513104891928) (lf 28592653) (lf 28592653)) (node (lf 8389164252632206) (lf 58540092) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 66969295) (lf 8315216164049956) (lf 66969295) (lf 66969295))) (node (node (lf 9434636550935556) (lf 14182426123294) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 33200369319) (lf 7190827272011806) (lf 33200369319) (lf 33200369319)) (node (lf 36375) (lf 8172550771186696) (lf 36375) (lf 36375)) (node (lf 16271600185) (lf 7331016616210474) (lf 16271600185) (lf 16271600185))) (node (node (lf 48050839) (lf 17069324955720) (lf 48050839) (lf 48050839)) (node (lf 98881) (lf 17070915889192) (lf 98881) (lf 98881)) (node (lf 65119) (lf 15964430192652) (lf 65119) (lf 65119)) (node (lf 211217) (lf 31725246526) (lf 211217) (lf 211217))) (node (node (lf 30249665183) (lf 32241635344) (lf 30249665183) (lf 30249665183)) (node (lf 5912387943877871624) (lf 7262026287585352) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 8671741968485542) (lf 8389842563551246) (lf 8671741968485542) (lf 8671741968485542)) (lf 216399))) (node (node (node (lf 51726981) (lf 25812566032) (lf 51726981) (lf 51726981)) (node (lf 50155151) (lf 7894513913724952) (lf 50155151) (lf 50155151)) (node (lf 10891858449) (lf 55396388) (lf 10891858449) (lf 10891858449)) (node (lf 32409244337) (lf 24739082276) (lf 32409244337) (lf 32409244337))) (node (node (lf 54345359) (lf 28496930856) (lf 54345359) (lf 54345359)) (node (lf 16257413673) (lf 7473264323501086) (lf 16257413673) (lf 16257413673)) (node (lf 126615) (lf 8385168833792008) (lf 126615) (lf 126615)) (node (lf 17144228196536) (lf 31988440106) (lf 17144228196536) (lf 17144228196536))) (node (node (lf 24870465161) (lf 17482447125582) (lf 24870465161) (lf 24870465161)) (node (lf 25953919136) (lf 8458017653690422) (lf 25953919136) (lf 25953919136)) (node (lf 30257291424) (lf 6485625580573708) (lf 30257291424) (lf 30257291424)) (lf 213279)) (node (node (lf 30644978820) (lf 16518473613328) (lf 30644978820) (lf 30644978820)) (node (lf 20748875) (lf 8953899817431112) (lf 20748875) (lf 20748875)) (node (lf 33483510473) (lf 12254388970534) (lf 33483510473) (lf 33483510473)) (lf 213345))) (node (node (node (lf 9804452357) (lf 11222520970264) (lf 9804452357) (lf 9804452357)) (node (lf 15183667729) (lf 8950869717981208) (lf 15183667729) (lf 15183667729)) (node (lf 32405562061) (lf 28366108720) (lf 32405562061) (lf 32405562061)) (node (lf 16271067733) (lf 31986867236) (lf 16271067733) (lf 16271067733))) (node (node (lf 75283) (lf 15417633194038) (lf 75283) (lf 75283)) (node (lf 16546347) (lf 14180660309032) (lf 16546347) (lf 16546347)) (node (lf 56994457) (lf 6697143594672136) (lf 56994457) (lf 56994457)) (node (lf 125164) (lf 15966836652082) (lf 125164) (lf 125164))) (node (node (lf 79507) (lf 17488066179139) (lf 79507) (lf 79507)) (node (lf 5840189336398889988) (lf 8952248134058038) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 117349) (lf 24732790796) (lf 117349) (lf 117349)) (lf 214327)) (node (node (lf 14107824679) (lf 14596199980048) (lf 14107824679) (lf 14107824679)) (node (lf 14654151237) (lf 8951426721556558) (lf 14654151237) (lf 14654151237)) (node (lf 62772939) (lf 15967656661048) (lf 62772939) (lf 62772939)) (lf 199021)))) (node (node (node (node (lf 99973) (lf 214393) (lf 99973) (lf 99973)) (node (lf 28595749) (lf 7469964983286808) (lf 28595749) (lf 28595749)) (node (lf 14919441935) (lf 15346491738124) (lf 14919441935) (lf 14919441935)) (node (lf 34288819947) (lf 11429460593700) (lf 34288819947) (lf 34288819947))) (node (node (lf 44898955) (lf 16518886776856) (lf 44898955) (lf 44898955)) (node (lf 32797451412) (lf 16513910198302) (lf 32797451412) (lf 32797451412)) (node (lf 14872050501780) (lf 60931688) (lf 14872050501780) (lf 14872050501780)) (node (lf 33353271) (lf 8389845784776742) (lf 33353271) (lf 33353271))) (node (node (lf 109205) (lf 17068242825280) (lf 109205) (lf 109205)) (node (lf 17062194719) (lf 17481623703592) (lf 17062194719) (lf 17062194719)) (node (lf 114331) (lf 8389841758244872) (lf 114331) (lf 114331)) (node (lf 209815) (lf 15969252575292) (lf 209815) (lf 209815))) (node (node (lf 25677872783) (lf 14589757504528) (lf 25677872783) (lf 25677872783)) (node (lf 60661447) (lf 8739906291539008) (lf 60661447) (lf 60661447)) (node (lf 29151847) (lf 11289068849166) (lf 29151847) (lf 29151847)) (lf 206151))) (node (node (node (lf 9710085) (lf 26213893662) (lf 9710085) (lf 9710085)) (node (lf 46487183) (lf 7049401782529048) (lf 46487183) (lf 46487183)) (node (lf 10892384841) (lf 15347303339044) (lf 10892384841) (lf 10892384841)) (node (lf 15195757137) (lf 12116655366180) (lf 15195757137) (lf 15195757137))) (node (node (lf 73231) (lf 16518888349726) (lf 73231) (lf 73231)) (node (lf 8668436978558102) (lf 8457464676646942) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 114393) (lf 11703821554696) (lf 114393) (lf 114393)) (node (lf 13237654830239800) (lf 14316489177130) (lf 13237654830239800) (lf 13237654830239800))) (node (node (lf 48053911) (lf 14595952257100) (lf 48053911) (lf 48053911)) (node (lf 11263474171670576) (lf 17484844941352) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 130783) (lf 6274107029604364) (lf 130783) (lf 130783)) (node (lf 210195) (lf 31193092176) (lf 210195) (lf 210195))) (node (node (lf 30249665177) (lf 13768341875728) (lf 30249665177) (lf 30249665177)) (node (lf 28104297097) (lf 8739769926326344) (lf 28104297097) (lf 28104297097)) (node (lf 16267921961) (lf 24734887956) (lf 16267921961) (lf 16267921961)) (lf 212309))) (node (node (node (lf 10231303) (lf 27700010000) (lf 10231303) (lf 10231303)) (node (lf 16380783056014) (lf 7191376222523416) (lf 16380783056014) (lf 16380783056014)) (node (lf 15192072777) (lf 58543142) (lf 15192072777) (lf 15192072777)) (node (lf 32408707761) (lf 16239836559396) (lf 32408707761) (lf 32408707761))) (node (node (lf 6581132809) (lf 32255041576) (lf 6581132809) (lf 6581132809)) (node (lf 50688695) (lf 8951007962242078) (lf 50688695) (lf 50688695)) (node (lf 23374409) (lf 11425702497288) (lf 23374409) (lf 23374409)) (node (lf 63091) (lf 14317294483504) (lf 63091) (lf 63091))) (node (node (lf 29173822089) (lf 17070935568468) (lf 29173822089) (lf 29173822089)) (node (lf 35395) (lf 8458292531599414) (lf 35395) (lf 35395)) (node (lf 120549) (lf 8315212942824460) (lf 120549) (lf 120549)) (lf 220447)) (node (node (lf 48057991) (lf 14183076237328) (lf 48057991) (lf 48057991)) (node (lf 20747787) (lf 8951014136257612) (lf 20747787) (lf 20747787)) (node (lf 17073763371208) (lf 12667242704938) (lf 17073763371208) (lf 17073763371208)) (lf 220075))) (node (node (node (lf 9808654857) (lf 12528862129176) (lf 9808654857) (lf 9808654857)) (node (lf 10774259140674578) (lf 8951007156935704) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 16520780028104) (lf 58548272) (lf 16520780028104) (lf 16520780028104)) (node (lf 65399539) (lf 6696735304340518) (lf 65399539) (lf 65399539))) (node (node (lf 47000211) (lf 17068650459190) (lf 47000211) (lf 47000211)) (node (lf 16541227) (lf 17066889341992) (lf 16541227) (lf 16541227)) (node (lf 65385161) (lf 6697693350490120) (lf 65385161) (lf 65385161)) (node (lf 13449173914926142) (lf 13493731358776) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 42284693) (lf 12527360028688) (lf 42284693) (lf 42284693)) (node (lf 28642216581) (lf 7191381591232576) (lf 28642216581) (lf 28642216581)) (node (lf 27576869) (lf 16236615333900) (lf 27576869) (lf 27576869)) (lf 212283)) (node (node (lf 14105727525) (lf 17482429013008) (lf 14105727525) (lf 14105727525)) (node (lf 5984585725245949964) (lf 8953350866919502) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 121453) (lf 31180509244) (lf 121453) (lf 121453)) (lf 201071)))) (node (node (node (node (lf 99975) (lf 221561) (lf 99975) (lf 99975)) (node (lf 16015909) (lf 8947708622027800) (lf 16015909) (lf 16015909)) (node (lf 6020685853485732878) (lf 29972569102) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 63299303) (lf 8385310030842916) (lf 63299303) (lf 63299303))) (node (node (lf 53288587) (lf 26213896222) (lf 53288587) (lf 53288587)) (node (lf 7664854567) (lf 7049402587835422) (lf 7664854567) (lf 7664854567)) (node (lf 45639) (lf 5779876012365832) (lf 45639) (lf 45639)) (node (lf 65400503) (lf 8174891796815914) (lf 65400503) (lf 65400503))) (node (node (lf 8139287) (lf 14045667956808) (lf 8139287) (lf 8139287)) (node (lf 50691743) (lf 17069842143272) (lf 50691743) (lf 50691743)) (node (lf 104091) (lf 9776971914252) (lf 104091) (lf 104091)) (node (lf 200969) (lf 16248963387452) (lf 200969) (lf 200969))) (node (node (lf 7824008820896910) (lf 17475986537488) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 14114132551) (lf 8740318608402496) (lf 14114132551) (lf 14114132551)) (node (lf 27037223) (lf 11701385712654) (lf 27037223) (lf 27037223)) (lf 216393))) (node (node (node (lf 39129733) (lf 34142485539) (lf 39129733) (lf 39129733)) (node (lf 62743207) (lf 7893826718952472) (lf 62743207) (lf 62743207)) (node (lf 13040393801) (lf 15349182394404) (lf 13040393801) (lf 13040393801)) (node (lf 12955629021876304) (lf 23665336356) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 10611334667) (lf 24470383656) (lf 10611334667) (lf 10611334667)) (node (lf 94777) (lf 8458014432464926) (lf 94777) (lf 94777)) (node (lf 108231) (lf 42012680) (lf 108231) (lf 108231)) (node (lf 13237654558650424) (lf 8175853869497386) (lf 13237654558650424) (lf 13237654558650424))) (node (node (lf 7656974857) (lf 17069861826636) (lf 7656974857) (lf 7656974857)) (node (lf 21998972465200) (lf 7190830493237302) (lf 21998972465200) (lf 21998972465200)) (node (lf 12391577405141072) (lf 8174063136557068) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 206101) (lf 32004693096) (lf 206101) (lf 206101))) (node (node (lf 22051) (lf 15417615608848) (lf 22051) (lf 22051)) (node (lf 31329718921) (lf 8951013599386696) (lf 31329718921) (lf 31329718921)) (node (lf 16267907625) (lf 11704364717092) (lf 16267907625) (lf 16267907625)) (lf 217431))) (node (node (node (lf 43848327) (lf 30115938320) (lf 43848327) (lf 43848327)) (node (lf 12866065) (lf 8458013627158552) (lf 12866065) (lf 12866065)) (node (lf 28105874121) (lf 15349989276714) (lf 28105874121) (lf 28105874121)) (node (lf 16593399685296) (lf 25544391716) (lf 16593399685296) (lf 16593399685296))) (node (node (lf 10876099081) (lf 34142485544) (lf 10876099081) (lf 10876099081)) (node (lf 33470902967) (lf 8741138678726686) (lf 33470902967) (lf 33470902967)) (node (lf 31769177) (lf 22315813896) (lf 31769177) (lf 31769177)) (node (lf 128747) (lf 46168112) (lf 128747) (lf 128747))) (node (node (lf 7612489329617032) (lf 16522790363232) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 102083) (lf 8458429970553910) (lf 102083) (lf 102083)) (node (lf 120551) (lf 8315625259687948) (lf 120551) (lf 120551)) (lf 208165)) (node (node (lf 6587436581) (lf 17069305270288) (lf 6587436581) (lf 6587436581)) (node (lf 54367883) (lf 8951426453121100) (lf 54367883) (lf 54367883)) (node (lf 28628523) (lf 15965777612842) (lf 28628523) (lf 28628523)) (lf 207203))) (node (node (node (lf 27017941637) (lf 13214558224408) (lf 27017941637) (lf 27017941637)) (node (lf 48588453) (lf 8951419473799192) (lf 48588453) (lf 48588453)) (node (lf 43603) (lf 28374507580) (lf 43603) (lf 43603)) (node (lf 65399525) (lf 6486041387098150) (lf 65399525) (lf 65399525))) (node (node (lf 11415071237) (lf 14044585826368) (lf 11415071237) (lf 11415071237)) (node (lf 11056284946682906) (lf 14182002491432) (lf 11056284946682906) (lf 11056284946682906)) (node (lf 47691) (lf 13487288907784) (lf 47691) (lf 47691)) (node (lf 17557085600958) (lf 48265272) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 21515282572) (lf 14176633761808) (lf 21515282572) (lf 21515282572)) (node (lf 8036632260609156) (lf 8458018995867712) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 30722597) (lf 25538100236) (lf 30722597) (lf 30722597)) (lf 215361)) (node (node (lf 7663276553) (lf 17483234322448) (lf 7663276553) (lf 7663276553)) (node (lf 27567950477) (lf 8952252160589908) (lf 27567950477) (lf 27567950477)) (node (lf 63298283) (lf 14319999819844) (lf 63298283) (lf 63298283)) (lf 211313)))) (node (node (node (node (lf 99987) (lf 210303) (lf 99987) (lf 99987)) (node (lf 28604977) (lf 14039194292248) (lf 28604977) (lf 28604977)) (node (lf 32132931215) (lf 28363014180) (lf 32132931215) (lf 32132931215)) (node (lf 34288293583) (lf 6485628801799204) (lf 34288293583) (lf 34288293583))) (node (node (lf 10339228171) (lf 13426109218846) (lf 10339228171) (lf 10339228171)) (node (lf 5588619149531696150) (lf 8456777481874462) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 42519) (lf 18826139656) (lf 42519) (lf 42519)) (node (lf 66973367) (lf 8315766725174314) (lf 66973367) (lf 66973367))) (node (node (lf 8138247) (lf 15420031537187) (lf 8138247) (lf 8138247)) (node (lf 66944695) (lf 16520352668712) (lf 66944695) (lf 66944695)) (node (lf 25475661) (lf 11291505739788) (lf 25475661) (lf 25475661)) (node (lf 198925) (lf 64022588) (lf 198925) (lf 198925))) (node (node (lf 50676383) (lf 27400359952) (lf 50676383) (lf 50676383)) (node (lf 14114132489) (lf 8952249476235328) (lf 14114132489) (lf 14114132489)) (node (lf 61197991) (lf 37255182) (lf 61197991) (lf 61197991)) (lf 221517))) (node (node (node (lf 43326085) (lf 42749968) (lf 43326085) (lf 43326085)) (node (lf 44912271) (lf 7050088977301528) (lf 44912271) (lf 44912271)) (node (lf 13040393745) (lf 14527769911332) (lf 13040393745) (lf 13040393745)) (node (lf 32409246441) (lf 12666411184164) (lf 32409246441) (lf 32409246441))) (node (node (lf 27824823947) (lf 26894700584) (lf 27824823947) (lf 27824823947)) (node (lf 7664849433) (lf 7895339352758302) (lf 7664849433) (lf 7664849433)) (node (lf 126687) (lf 6485212726839304) (lf 126687) (lf 126687)) (node (lf 17144231350488) (lf 27961892906) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 5047131659050690568) (lf 15420862808142) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 25952608929) (lf 8457467897872438) (lf 25952608929) (lf 25952608929)) (node (lf 30255981217) (lf 8314938064915468) (lf 30255981217) (lf 30255981217)) (lf 217369)) (node (node (lf 87715) (lf 14044563013648) (lf 87715) (lf 87715)) (node (lf 8177644761352328) (lf 8459669337063496) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 32407670473) (lf 14315704852516) (lf 32407670473) (lf 32407670473)) (lf 218459))) (node (node (node (lf 6977933276680327) (lf 34124350992) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 29647377) (lf 7473126079240216) (lf 29647377) (lf 29647377)) (node (lf 32401366729) (lf 16246161070122) (lf 32401366729) (lf 32401366729)) (node (lf 65922739) (lf 8319476771639332) (lf 65922739) (lf 65922739))) (node (node (lf 9575649051678728) (lf 14044993460278) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 65368729) (lf 8953894180286494) (lf 65368729) (lf 65368729)) (node (lf 31765017) (lf 8315212405953544) (lf 31765017) (lf 31765017)) (node (lf 65661164) (lf 8316592164207664) (lf 65661164) (lf 65661164))) (node (node (lf 15899) (lf 17486992433187) (lf 15899) (lf 15899)) (node (lf 13578310213) (lf 8458842287417398) (lf 13578310213) (lf 13578310213)) (node (lf 120515) (lf 12663189958668) (lf 120515) (lf 120515)) (lf 207143)) (node (node (lf 7663276583) (lf 15420568410128) (lf 7663276583) (lf 7663276583)) (node (lf 14649955909) (lf 8953350598484044) (lf 14649955909) (lf 14649955909)) (node (lf 65919723) (lf 23932729394) (lf 65919723) (lf 65919723)) (lf 202089))) (node (node (node (lf 13764332424324) (lf 14044985595928) (lf 13764332424324) (lf 13764332424324)) (node (lf 64317093) (lf 8742237385056280) (lf 64317093) (lf 64317093)) (node (lf 124627) (lf 42556) (lf 124627) (lf 124627)) (node (lf 125669) (lf 8175441015762982) (lf 125669) (lf 125669))) (node (node (lf 40184467) (lf 14594341644352) (lf 40184467) (lf 40184467)) (node (lf 17071647) (lf 17068231524392) (lf 17071647) (lf 17071647)) (node (lf 63059) (lf 35682312) (lf 63059) (lf 63059)) (node (lf 197891) (lf 27965562936) (lf 197891) (lf 197891))) (node (node (lf 42018956) (lf 17062862794768) (lf 42018956) (lf 42018956)) (node (lf 27038279) (lf 7473131447949376) (lf 27038279) (lf 27038279)) (node (lf 61196997) (lf 31175266316) (lf 61196997) (lf 61196997)) (lf 222127)) (node (node (lf 22027) (lf 17074673999888) (lf 22027) (lf 22027)) (node (lf 31864494733) (lf 8742247048732768) (lf 31864494733) (lf 31864494733)) (node (lf 62245581) (lf 16386415975528) (lf 62245581) (lf 62245581)) (lf 219505))))) (node (node (node (node (node (lf 71301) (lf 203659) (lf 71301) (lf 71301)) (node (lf 28598827) (lf 6766277536267288) (lf 28598827) (lf 28598827)) (node (lf 16245364197516) (lf 55382024) (lf 16245364197516) (lf 16245364197516)) (node (lf 17074804303) (lf 5992772710976548) (lf 17074804303) (lf 17074804303))) (node (node (lf 11279883) (lf 16513104889368) (lf 11279883) (lf 11279883)) (node (lf 64309909) (lf 13765120643102) (lf 64309909) (lf 64309909)) (node (lf 6128983214411523092) (lf 58555454) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 31780407) (lf 43546662) (lf 31780407) (lf 31780407))) (node (node (lf 55915157) (lf 16518487007296) (lf 55915157) (lf 55915157)) (node (lf 16543263) (lf 15420031537192) (lf 16543263) (lf 16543263)) (node (lf 6237280849675981850) (lf 8177086256685064) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 206083) (lf 16243326221372) (lf 206083) (lf 206083))) (node (node (lf 10069198377856014) (lf 13765120637968) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 54366919) (lf 7473268886903872) (lf 54366919) (lf 54366919)) (node (lf 64342725) (lf 13078212672526) (lf 64342725) (lf 64342725)) (lf 206149))) (node (node (node (lf 18092549) (lf 219519) (lf 18092549) (lf 18092549)) (node (lf 28604941) (lf 17062862802968) (lf 28604941) (lf 28604941)) (node (lf 8389164252630158) (lf 31733923948) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 8953355324476622) (lf 22860026916) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 53811851) (lf 14594742986782) (lf 53811851) (lf 53811851)) (node (lf 25683650215) (lf 7261196016713758) (lf 25683650215) (lf 25683650215)) (node (lf 60951) (lf 19094576136) (lf 60951) (lf 60951)) (node (lf 16271594041) (lf 8175441552633898) (lf 16271594041) (lf 16271594041))) (node (node (lf 41758355) (lf 17481633430600) (lf 41758355) (lf 41758355)) (node (lf 8740698681) (lf 17483234322472) (lf 8740698681) (lf 8740698681)) (node (lf 48671) (lf 42014732) (lf 48671) (lf 48671)) (node (lf 216337) (lf 8177094309748804) (lf 216337) (lf 216337))) (node (node (lf 50676377) (lf 33317474320) (lf 50676377) (lf 50676377)) (node (lf 28104298121) (lf 7473132521691208) (lf 28104298121) (lf 28104298121)) (node (lf 119401) (lf 31175790606) (lf 119401) (lf 119401)) (lf 218447))) (node (node (node (lf 3936775) (lf 26222821392) (lf 3936775) (lf 3936775)) (node (lf 62738063) (lf 8457463871340568) (lf 62738063) (lf 62738063)) (node (lf 15192072781) (lf 58542116) (lf 15192072781) (lf 15192072781)) (node (lf 32409232049) (lf 13078728570916) (lf 32409232049) (lf 32409232049))) (node (node (lf 14177456166022) (lf 28505319464) (lf 14177456166022) (lf 14177456166022)) (node (lf 16257413657) (lf 7895476791712798) (lf 16257413657) (lf 16257413657)) (node (lf 8670640303869078) (lf 22047377416) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 17143959761080) (lf 8315767530480688) (lf 17143959761080) (lf 17143959761080))) (node (node (lf 21649238665) (lf 15421668114516) (lf 21649238665) (lf 21649238665)) (node (lf 13288408703136) (lf 8950598866604086) (lf 13288408703136) (lf 13288408703136)) (node (lf 58983) (lf 11701117277196) (lf 58983) (lf 58983)) (lf 215327)) (node (node (lf 85543) (lf 17068231524368) (lf 85543) (lf 85543)) (node (lf 28088907) (lf 7473270497516620) (lf 28088907) (lf 28088907)) (node (lf 8742248285587656) (lf 12666705834022) (lf 8742248285587656) (lf 8742248285587656)) (lf 215393))) (node (node (node (lf 5509489161) (lf 13421544225816) (lf 5509489161) (lf 5509489161)) (node (lf 63275697) (lf 7895475986406424) (lf 63275697) (lf 63275697)) (node (lf 32405562057) (lf 29976721456) (lf 32405562057) (lf 32405562057)) (node (lf 13096848487663700) (lf 32792176676) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 13380115) (lf 15419383005238) (lf 13380115) (lf 13380115)) (node (lf 16016939) (lf 14592978742312) (lf 16016939) (lf 16016939)) (node (lf 59093705) (lf 8174887233413128) (lf 59093705) (lf 59093705)) (node (lf 130687) (lf 46692402) (lf 130687) (lf 130687))) (node (node (lf 79499) (lf 17488084270200) (lf 79499) (lf 79499)) (node (lf 5840189336935760900) (lf 8742241411588150) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 28627557) (lf 13487825778700) (lf 28627557) (lf 28627557)) (lf 219447)) (node (node (lf 14103629321) (lf 15420836846608) (lf 14103629321) (lf 14103629321)) (node (lf 14649952781) (lf 8459670142369870) (lf 14649952781) (lf 14649952781)) (node (lf 62772907) (lf 48316472) (lf 62772907) (lf 62772907)) (lf 200045)))) (node (node (node (node (lf 71303) (lf 215971) (lf 71303) (lf 71303)) (node (lf 16012813) (lf 7892177451498520) (lf 16012813) (lf 16012813)) (node (lf 14918915655) (lf 15348102357004) (lf 14918915655) (lf 14918915655)) (node (lf 63299307) (lf 7329778860313636) (lf 63299307) (lf 63299307))) (node (node (lf 53287563) (lf 17068642594840) (lf 53287563) (lf 53287563)) (node (lf 32795871380) (lf 17063668109342) (lf 32795871380) (lf 32795871380)) (node (lf 16796599297172) (lf 61980268) (lf 16796599297172) (lf 16796599297172)) (node (lf 65400563) (lf 31718955046) (lf 65400563) (lf 65400563))) (node (node (lf 55913093) (lf 17068653080640) (lf 55913093) (lf 55913093)) (node (lf 50691767) (lf 14183613110312) (lf 50691767) (lf 50691767)) (node (lf 128723) (lf 31174217736) (lf 128723) (lf 128723)) (node (lf 220075) (lf 51415100) (lf 220075) (lf 220075))) (node (node (lf 25677344399) (lf 15414394371088) (lf 25677344399) (lf 25677344399)) (node (lf 54365831) (lf 8951012525644864) (lf 54365831) (lf 54365831)) (node (lf 27577927) (lf 8314800894396430) (lf 27577927) (lf 27577927)) (lf 211273))) (node (node (node (lf 18098693) (lf 51138595) (lf 18098693) (lf 18098693)) (node (lf 62743211) (lf 7190139271932952) (lf 62743211) (lf 62743211)) (node (lf 13040393805) (lf 14523474927652) (lf 13040393805) (lf 13040393805)) (node (lf 15195755089) (lf 6697147352768548) (lf 15195755089) (lf 15195755089))) (node (node (lf 4165213707) (lf 17064349200414) (lf 4165213707) (lf 4165213707)) (node (lf 8668024526163094) (lf 8738939655454750) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 111303) (lf 21510518792) (lf 111303) (lf 111303)) (node (lf 13237654830231608) (lf 15965762910250) (lf 13237654830231608) (lf 13237654830231608))) (node (node (lf 48049799) (lf 14595960645708) (lf 48049799) (lf 48049799)) (node (lf 21998972991544) (lf 17486992433192) (lf 21998972991544) (lf 21998972991544)) (node (lf 114335) (lf 6485213263710220) (lf 114335) (lf 114335)) (node (lf 198933) (lf 31729965136) (lf 198933) (lf 198933))) (node (node (lf 15418974878872) (lf 14043220831248) (lf 15418974878872) (lf 15418974878872)) (node (lf 31329723081) (lf 8950876160432200) (lf 31329723081) (lf 31329723081)) (node (lf 16270021193) (lf 14313536387092) (lf 16270021193) (lf 16270021193)) (lf 217429))) (node (node (node (lf 18632199) (lf 28496930832) (lf 18632199) (lf 18632199)) (node (lf 16380781481102) (lf 7261744967225368) (lf 16380781481102) (lf 16380781481102)) (node (lf 13040390673) (lf 15348110221354) (lf 13040390673) (lf 13040390673)) (node (lf 32407659185) (lf 43022372) (lf 32407659185) (lf 32407659185))) (node (node (lf 10876100105) (lf 32263430184) (lf 10876100105) (lf 10876100105)) (node (lf 48590489) (lf 7895889108576286) (lf 48590489) (lf 48590489)) (node (lf 31765077) (lf 8174200038640648) (lf 31765077) (lf 31765077)) (node (lf 63083) (lf 15966568216624) (lf 63083) (lf 63083))) (node (node (lf 6484940155332744) (lf 17483244043348) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 36419) (lf 8950873744513078) (lf 36419) (lf 36419)) (node (lf 124645) (lf 22853735436) (lf 124645) (lf 124645)) (lf 198949)) (node (node (lf 60649127) (lf 14595394670608) (lf 60649127) (lf 60649127)) (node (lf 54368971) (lf 7895895282591820) (lf 54368971) (lf 54368971)) (node (lf 17074703682760) (lf 22858987562) (lf 17074703682760) (lf 17074703682760)) (lf 221537))) (node (node (node (lf 4758336132710927364) (lf 13424765463576) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 48064147) (lf 7895888303269912) (lf 48064147) (lf 48064147)) (node (lf 16522794081484) (lf 55406648) (lf 16522794081484) (lf 16522794081484)) (node (lf 65399539) (lf 8174478943081510) (lf 65399539) (lf 65399539))) (node (node (lf 7400970914441363) (lf 17480967322678) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 32276019) (lf 17479207775272) (lf 32276019) (lf 32276019)) (node (lf 56988313) (lf 8175436989231112) (lf 56988313) (lf 56988313)) (node (lf 13449173378055230) (lf 14318368225336) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 42284685) (lf 13214557417488) (lf 42284685) (lf 42284685)) (node (lf 8036632798268098) (lf 7261750335934528) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 28625477) (lf 16786373244940) (lf 28625477) (lf 28625477)) (lf 219451)) (node (node (lf 7661177353) (lf 15421642156048) (lf 7661177353) (lf 7661177353)) (node (lf 5984586550283113484) (lf 8953900622737486) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 15195231821) (lf 31717382204) (lf 15195231821) (lf 15195231821)) (lf 203119)))) (node (node (node (node (lf 75403) (lf 199555) (lf 75403) (lf 75403)) (node (lf 12864013) (lf 12527360036888) (lf 12864013) (lf 12864013)) (node (lf 6020685853485730830) (lf 15347297571854) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34288819919) (lf 22323153956) (lf 34288819919) (lf 34288819919))) (node (node (lf 44906123) (lf 12528863702046) (lf 44906123) (lf 44906123)) (node (lf 8470687271) (lf 7260508821941278) (lf 8470687271) (lf 8470687271)) (node (lf 61017) (lf 6202088480577544) (lf 61017) (lf 61017)) (node (lf 66973427) (lf 23666909226) (lf 66973427) (lf 66973427))) (node (node (lf 6565383) (lf 14183106911304) (lf 6565383) (lf 6565383)) (node (lf 66945727) (lf 17482160576552) (lf 66945727) (lf 66945727)) (node (lf 128667) (lf 7328126371634188) (lf 128667) (lf 128667)) (node (lf 201993) (lf 60870716) (lf 201993) (lf 201993))) (node (node (lf 7824008820894862) (lf 24441802768) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 14114132549) (lf 8951424842508352) (lf 14114132549) (lf 14114132549)) (node (lf 62771943) (lf 8315213211259918) (lf 62771943) (lf 62771943)) (lf 212301))) (node (node (node (lf 43324037) (lf 21917347856) (lf 43324037) (lf 43324037)) (node (lf 50160271) (lf 8456776676568088) (lf 50160271) (lf 50160271)) (node (lf 15187877449) (lf 28362962980) (lf 15187877449) (lf 15187877449)) (node (lf 12955629021863984) (lf 12254094320676) (lf 12955629021863984) (lf 12955629021863984))) (node (node (lf 10611334663) (lf 26220194856) (lf 10611334663) (lf 10611334663)) (node (lf 8739122729) (lf 8739489411272734) (lf 8739122729) (lf 8739122729)) (node (lf 126675) (lf 5851894024521736) (lf 126675) (lf 126675)) (node (lf 33485089465) (lf 25545964586) (lf 33485089465) (lf 33485089465))) (node (node (lf 9855475836790792) (lf 17482178690124) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 25954185905) (lf 7261199237939254) (lf 25954185905) (lf 25954185905)) (node (lf 24202299619416) (lf 8314800625960972) (lf 24202299619416) (lf 24202299619416)) (node (lf 208149) (lf 32810002536) (lf 208149) (lf 208149))) (node (node (lf 26147) (lf 16517131430928) (lf 26147) (lf 26147)) (node (lf 8177645701663940) (lf 7895894745720904) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 6489413298765219880) (lf 12254120535076) (lf 6489413298765219880) (lf 6489413298765219880)) (lf 218455))) (node (node (node (lf 52236935) (lf 32255041552) (lf 52236935) (lf 52236935)) (node (lf 29647401) (lf 8739488605966360) (lf 29647401) (lf 29647401)) (node (lf 30253883085) (lf 14527771484202) (lf 30253883085) (lf 30253883085)) (node (lf 16593398636720) (lf 26349701156) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 10884489741) (lf 13218609922102) (lf 10884489741) (lf 10884489741)) (node (lf 33468804761) (lf 8952244912832542) (lf 33468804761) (lf 33468804761)) (node (lf 25473561) (lf 6485625043702792) (lf 25473561) (lf 25473561)) (node (lf 66975475) (lf 6909217270168624) (lf 66975475) (lf 66975475))) (node (node (lf 7612490269928584) (lf 17072546181216) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 104131) (lf 8739904949361718) (lf 104131) (lf 104131)) (node (lf 124647) (lf 23659044876) (lf 124647) (lf 124647)) (lf 197927)) (node (node (lf 7661178405) (lf 17481623703568) (lf 7661178405) (lf 7661178405)) (node (lf 8247326714725514) (lf 8459669873934412) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 29152811) (lf 16240655521834) (lf 29152811) (lf 29152811)) (lf 209251))) (node (node (node (lf 20437077124) (lf 13426107645976) (lf 20437077124) (lf 20437077124)) (node (lf 48588437) (lf 8459662894612504) (lf 48588437) (lf 48588437)) (node (lf 42515) (lf 29985120316) (lf 42515) (lf 42515)) (node (lf 65399509) (lf 12116923801638) (lf 65399509) (lf 65399509))) (node (node (lf 18969802318852) (lf 14044996081728) (lf 18969802318852) (lf 18969802318852)) (node (lf 33341) (lf 14594320924712) (lf 33341) (lf 33341)) (node (lf 63069) (lf 15961199507464) (lf 63069) (lf 63069)) (node (lf 17557083503806) (lf 25549634616) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 42022036) (lf 14588952195088) (lf 42022036) (lf 42022036)) (node (lf 8036632797480068) (lf 8739493974675520) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 26511909) (lf 26343409676) (lf 26511909) (lf 26511909)) (lf 217409)) (node (node (lf 14107828777) (lf 16522768597008) (lf 14107828777) (lf 14107828777)) (node (lf 31863445133) (lf 8742245438120020) (lf 31863445133) (lf 31863445133)) (node (lf 62248653) (lf 16381584137284) (lf 62248653) (lf 62248653)) (lf 215409)))) (node (node (node (node (lf 6836920372497540) (lf 211867) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 28598797) (lf 14176633770008) (lf 28598797) (lf 28598797)) (node (lf 32132404879) (lf 29973626916) (lf 32132404879) (lf 32132404879)) (node (lf 66969323) (lf 11704338502692) (lf 66969323) (lf 66969323))) (node (node (lf 10339228165) (lf 13770109259806) (lf 10339228165) (lf 10339228165)) (node (lf 5588619561984085014) (lf 8738252460682270) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 48711) (lf 5780013451320328) (lf 48711) (lf 48711)) (node (lf 64868023) (lf 23935345706) (lf 64868023) (lf 64868023))) (node (node (lf 14433815) (lf 15420031537219) (lf 14433815) (lf 14433815)) (node (lf 34275683999) (lf 17070110579752) (lf 34275683999) (lf 34275683999)) (node (lf 24422989) (lf 11703822603276) (lf 24422989) (lf 24422989)) (node (lf 199949) (lf 26356516926) (lf 199949) (lf 199949))) (node (node (lf 59064991) (lf 27669319696) (lf 59064991) (lf 59064991)) (node (lf 5912387943877872708) (lf 8742242753765440) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 64872167) (lf 25538624526) (lf 64872167) (lf 64872167)) (lf 210255))) (node (node (node (lf 51714693) (lf 51138576) (lf 51714693) (lf 51714693)) (node (lf 62740135) (lf 7190826466705432) (lf 62740135) (lf 62740135)) (node (lf 15187877393) (lf 15352403632164) (lf 15187877393) (lf 15187877393)) (node (lf 32409246417) (lf 7331015810904100) (lf 32409246417) (lf 32409246417))) (node (node (lf 54337163) (lf 27431573544) (lf 54337163) (lf 54337163)) (node (lf 16255315497) (lf 8458289310373918) (lf 16255315497) (lf 16255315497)) (node (lf 114327) (lf 11288263542792) (lf 114327) (lf 114327)) (node (lf 17144231350456) (lf 8319477576945706) (lf 17144231350456) (lf 17144231350456))) (node (node (lf 9857679021583368) (lf 16520374444110) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 13288408703136) (lf 8738942876680246) (lf 13288408703136) (lf 13288408703136)) (node (lf 30257295568) (lf 22316862476) (lf 30257295568) (lf 30257295568)) (lf 218393)) (node (node (lf 91811) (lf 14182002491408) (lf 91811) (lf 91811)) (node (lf 8177645701663880) (lf 8952250549977160) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 33483510501) (lf 15964972306468) (lf 33483510501) (lf 33483510501)) (lf 221531))) (node (node (node (lf 70153) (lf 34134096912) (lf 70153) (lf 70153)) (node (lf 8737018385) (lf 7895338547451928) (lf 8737018385) (lf 8737018385)) (node (lf 32405562063) (lf 16385210637354) (lf 32405562063) (lf 32405562063)) (node (lf 8813030826419378) (lf 8389845516341284) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 9575653213215756) (lf 14182432414774) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 33470902937) (lf 13218583964712) (lf 33470902937) (lf 33470902937)) (node (lf 59093717) (lf 8385581150655496) (lf 59093717) (lf 59093717)) (node (lf 128244) (lf 25547537456) (lf 128244) (lf 128244))) (node (node (lf 13843) (lf 17487010528368) (lf 13843) (lf 13843)) (node (lf 13578312261) (lf 8951423500331062) (lf 13578312261) (lf 13578312261)) (node (lf 124611) (lf 6697693887361036) (lf 124611) (lf 124611)) (lf 208167)) (node (node (lf 6587436553) (lf 16520084232208) (lf 6587436553) (lf 6587436553)) (node (lf 14651005509) (lf 8953900354302028) (lf 14651005509) (lf 14651005509)) (node (lf 62248651) (lf 13080633310258) (lf 62248651) (lf 62248651)) (lf 207209))) (node (node (node (lf 26883461766) (lf 14182424550424) (lf 26883461766) (lf 26883461766)) (node (lf 64317077) (lf 8953343619162136) (lf 64317077) (lf 64317077)) (node (lf 108179) (lf 108092) (lf 108179) (lf 108179)) (node (lf 125653) (lf 8316178505166886) (lf 125653) (lf 125653))) (node (node (lf 76435) (lf 14594751899712) (lf 76435) (lf 76435)) (node (lf 33325631) (lf 17480549957672) (lf 33325631) (lf 33325631)) (node (lf 42523) (lf 25537051656) (lf 42523) (lf 42523)) (node (lf 199939) (lf 31723673656) (lf 199939) (lf 199939))) (node (node (lf 81439) (lf 17475181228048) (lf 81439) (lf 81439)) (node (lf 19172871) (lf 7895343916161088) (lf 19172871) (lf 19172871)) (node (lf 61196965) (lf 31712139276) (lf 61196965) (lf 61196965)) (lf 198981)) (node (node (lf 31451858058) (lf 17486992433168) (lf 31451858058) (lf 31451858058)) (node (lf 31863442061) (lf 8953353282838624) (lf 31863442061) (lf 31863442061)) (node (lf 16524545476812) (lf 60899432) (lf 16524545476812) (lf 16524545476812)) (lf 221553))))) (node (node (node (node (node (lf 75397) (lf 211321) (lf 75397) (lf 75397)) (node (lf 16012837) (lf 7047752515075096) (lf 16012837) (lf 16012837)) (node (lf 16245767637132) (lf 58527752) (lf 16245767637132) (lf 16245767637132)) (node (lf 17074802255) (lf 6203878945082404) (lf 17074802255) (lf 17074802255))) (node (node (lf 37558923) (lf 16514591809560) (lf 37558923) (lf 37558923)) (node (lf 24742807700) (lf 14177439076382) (lf 24742807700) (lf 24742807700)) (node (lf 32939281045) (lf 16246171031632) (lf 32939281045) (lf 32939281045)) (node (lf 33353331) (lf 8177090283216934) (lf 33353331) (lf 33353331))) (node (node (lf 76421) (lf 16518473614912) (lf 76421) (lf 76421)) (node (lf 33324599) (lf 16519547359272) (lf 33324599) (lf 33324599)) (node (lf 114379) (lf 27952979976) (lf 114379) (lf 114379)) (node (lf 207763) (lf 49839164) (lf 207763) (lf 207763))) (node (node (lf 5155429569463331854) (lf 14039999593488) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 60658375) (lf 7895481355115584) (lf 60658375) (lf 60658375)) (node (lf 64342693) (lf 15964430716942) (lf 64342693) (lf 64342693)) (lf 209221))) (node (node (node (lf 9705989) (lf 221567) (lf 9705989) (lf 9705989)) (node (lf 46487207) (lf 17475181236248) (lf 46487207) (lf 46487207)) (node (lf 8389164117101710) (lf 114336) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 123505) (lf 6274934884556836) (lf 123505) (lf 123505))) (node (node (lf 53811845) (lf 15415081746462) (lf 53811845) (lf 53811845)) (node (lf 6697699689188502) (lf 7472302250819614) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 6165082517612825622) (lf 10188751906824) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 16271069753) (lf 8316179042037802) (lf 16271069753) (lf 16271069753))) (node (node (lf 48049811) (lf 17481641819208) (lf 48049811) (lf 48049811)) (node (lf 8740172337) (lf 16522768597032) (lf 8740172337) (lf 8740172337)) (node (lf 115423) (lf 5992632050796556) (lf 115423) (lf 115423)) (node (lf 218385) (lf 27968708676) (lf 218385) (lf 218385))) (node (node (lf 59064985) (lf 34124353552) (lf 59064985) (lf 59064985)) (node (lf 31325523593) (lf 7895344989902920) (lf 31325523593) (lf 31325523593)) (node (lf 16267923017) (lf 11703824700436) (lf 16267923017) (lf 16267923017)) (lf 221519))) (node (node (node (lf 10228231) (lf 26894700560) (lf 10228231) (lf 10228231)) (node (lf 62750351) (lf 8738938850148376) (lf 62750351) (lf 62750351)) (node (lf 13040392721) (lf 15347303863334) (lf 13040392721) (lf 13040392721)) (node (lf 32408720081) (lf 14315683870756) (lf 32408720081) (lf 32408720081))) (node (node (lf 2285640201) (lf 30107549736) (lf 2285640201) (lf 2285640201)) (node (lf 16255308313) (lf 8458426749328414) (lf 16255308313) (lf 16255308313)) (node (lf 111193) (lf 5992768952880136) (lf 111193) (lf 111193)) (node (lf 128635) (lf 8175442357940272) (lf 128635) (lf 128635))) (node (node (lf 24872563337) (lf 16521179750484) (lf 24872563337) (lf 24872563337)) (node (lf 25952346272) (lf 7473130105772086) (lf 25952346272) (lf 25952346272)) (node (lf 6381115388755739682) (lf 7330050516997132) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 217375)) (node (node (lf 10351220159693830) (lf 17480549957648) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 20223499) (lf 7895482965728332) (lf 20223499) (lf 20223499)) (node (lf 17074703682788) (lf 15965240741926) (lf 17074703682788) (lf 17074703682788)) (lf 217441))) (node (node (node (lf 9804456457) (lf 21917356056) (lf 9804456457) (lf 9804456457)) (node (lf 63013041) (lf 8458425944022040) (lf 63013041) (lf 63013041)) (node (lf 8459670569720008) (lf 14527773057072) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 25579378755668) (lf 6204154091426854) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 4938833749578622995) (lf 16517144830006) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 16016923) (lf 15417615608872) (lf 16016923) (lf 16016923)) (node (lf 65389273) (lf 23657996296) (lf 65389273) (lf 65389273)) (node (lf 13449173917031518) (lf 27963990066) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 41760403) (lf 10878086295568) (lf 41760403) (lf 41760403)) (node (lf 28642218693) (lf 8953347645694006) (lf 28642218693) (lf 28642218693)) (node (lf 30724709) (lf 14312462645260) (lf 30724709) (lf 30724709)) (lf 201017)) (node (node (lf 7663276581) (lf 16520352668688) (lf 7663276581) (lf 7663276581)) (node (lf 5984586550283113540) (lf 8952251355283534) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 65918635) (lf 25543343164) (lf 65918635) (lf 65918635)) (lf 207213)))) (node (node (node (node (lf 75399) (lf 217465) (lf 75399) (lf 75399)) (node (lf 28604971) (lf 8455127409114136) (lf 28604971) (lf 28604971)) (node (lf 6020685853485732934) (lf 29967284236) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34288819943) (lf 8174203796737060) (lf 34288819943) (lf 34288819943))) (node (node (lf 40705675) (lf 17476664491032) (lf 40705675) (lf 40705675)) (node (lf 32797444244) (lf 17475986542622) (lf 32797444244) (lf 32797444244)) (node (lf 16796195850388) (lf 62498414) (lf 16796195850388) (lf 16796195850388)) (node (lf 66974455) (lf 6274935689863210) (lf 66974455) (lf 66974455))) (node (node (lf 77335) (lf 17480559688768) (lf 77335) (lf 77335)) (node (lf 25954184863) (lf 14595931543592) (lf 25954184863) (lf 25954184863)) (node (lf 108187) (lf 31711090696) (lf 108187) (lf 108187)) (node (lf 222127) (lf 16795500060732) (lf 222127) (lf 222127))) (node (node (lf 7821947101064334) (lf 16513910193168) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 102985) (lf 7895893671979072) (lf 102985) (lf 102985)) (node (lf 27577895) (lf 22048950286) (lf 27577895) (lf 27577895)) (lf 213321))) (node (node (node (lf 18106885) (lf 26220194851) (lf 18106885) (lf 18106885)) (node (lf 50160295) (lf 7260508016634904) (lf 50160295) (lf 50160295)) (node (lf 15187877453) (lf 15348108648484) (lf 15187877453) (lf 15187877453)) (node (lf 15195755057) (lf 8174890991509540) (lf 15195755057) (lf 15195755057))) (node (node (lf 4165213703) (lf 17068644167710) (lf 4165213703) (lf 4165213703)) (node (lf 8668436978551958) (lf 8950045889560606) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 126681) (lf 14315161690120) (lf 126681) (lf 126681)) (node (lf 6777679273082794040) (lf 16240641865770) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 6414433838244998) (lf 15420594372684) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 21998972991536) (lf 17488066179112) (lf 21998972991536) (lf 21998972991536)) (node (lf 115297) (lf 11288800413708) (lf 115297) (lf 115297)) (node (lf 199957) (lf 31998401616) (lf 199957) (lf 199957))) (node (node (lf 18979) (lf 14180660309008) (lf 18979) (lf 18979)) (node (lf 29180138121) (lf 7473269960645704) (lf 29180138121) (lf 29180138121)) (node (lf 16270021161) (lf 38828052) (lf 16270021161) (lf 16270021161)) (lf 210263))) (node (node (node (lf 37556871) (lf 28505319440) (lf 37556871) (lf 37556871)) (node (lf 90673) (lf 7472851201331224) (lf 90673) (lf 90673)) (node (lf 15187874321) (lf 15349183967274) (lf 15187874321) (lf 15187874321)) (node (lf 16593399697616) (lf 8175853064191012) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 10884489743) (lf 33328787496) (lf 10884489743) (lf 10884489743)) (node (lf 65368759) (lf 8458839066191902) (lf 65368759) (lf 65368759)) (node (lf 23374361) (lf 8314937528044552) (lf 23374361) (lf 23374361)) (node (lf 130811) (lf 16241447172144) (lf 130811) (lf 130811))) (node (node (lf 7610840062175368) (lf 17483252431956) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 38467) (lf 7473267544726582) (lf 38467) (lf 38467)) (node (lf 117443) (lf 12113434140684) (lf 117443) (lf 117443)) (lf 199973)) (node (node (lf 31052353159) (lf 15420031537168) (lf 31052353159) (lf 31052353159)) (node (lf 53843595) (lf 8458845240207436) (lf 53843595) (lf 53843595)) (node (lf 17074703681736) (lf 13079559568426) (lf 17074703681736) (lf 17074703681736)) (lf 197987))) (node (node (node (lf 4758337232222555140) (lf 13214557423128) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 63794867) (lf 8458838260885528) (lf 63794867) (lf 63794867)) (node (lf 16522794081480) (lf 58552376) (lf 16522794081480) (lf 16522794081480)) (node (lf 64349909) (lf 8315216432485414) (lf 64349909) (lf 64349909))) (node (node (lf 76309) (lf 13769707917376) (lf 76309) (lf 76309)) (node (lf 13391387) (lf 13769684058152) (lf 13391387) (lf 13391387)) (node (lf 65385113) (lf 8316174478635016) (lf 65385113) (lf 65385113)) (node (lf 6885977045520137278) (lf 15967641958456) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 40708749) (lf 13764315328528) (lf 40708749) (lf 40708749)) (node (lf 7473132551373956) (lf 7472856570040384) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 28625445) (lf 36730892) (lf 28625445) (lf 28625445)) (lf 209815)) (node (node (lf 14107824677) (lf 16521157978128) (lf 14107824677) (lf 14107824677)) (node (lf 5984586550283110412) (lf 8459670947676244) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 29678157) (lf 81980) (lf 29678157) (lf 29678157)) (lf 205711)))) (node (node (node (node (lf 83595) (lf 201607) (lf 83595) (lf 83595)) (node (lf 28598821) (lf 13214557425688) (lf 28598821) (lf 28598821)) (node (lf 6020685853350202382) (lf 55385102) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 66970351) (lf 6204153822991396) (lf 66970351) (lf 66970351))) (node (node (lf 53302923) (lf 13424767036446) (lf 53302923) (lf 53302923)) (node (lf 8470160935) (lf 7471615056047134) (lf 8470160935) (lf 8470160935)) (node (lf 45591) (lf 7327988395808776) (lf 45591) (lf 45591)) (node (lf 64874167) (lf 12254899627050) (lf 64874167) (lf 64874167))) (node (node (lf 14430743) (lf 14595415386184) (lf 14430743) (lf 14430743)) (node (lf 34276212383) (lf 14596199980072) (lf 34276212383) (lf 34276212383)) (node (lf 17209720673434) (lf 8313288797461516) (lf 17209720673434) (lf 17209720673434)) (node (lf 206089) (lf 61921340) (lf 206089) (lf 206089))) (node (node (lf 7824008685366414) (lf 25786601488) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 10890807817) (lf 8459668263321664) (lf 10890807817) (lf 10890807817)) (node (lf 64869095) (lf 6697694155796494) (lf 64869095) (lf 64869095)) (lf 216397))) (node (node (node (lf 51712645) (lf 26212315152) (lf 51712645) (lf 51712645)) (node (lf 62750385) (lf 8738251655375896) (lf 62750385) (lf 62750385)) (node (lf 10892382737) (lf 29973575716) (lf 10892382737) (lf 10892382737)) (node (lf 12955629020815408) (lf 8175028430464036) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 9505142734590982) (lf 25812566056) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 8739122713) (lf 8950595645378590) (lf 8739122713) (lf 8739122713)) (node (lf 108183) (lf 5992631513925640) (lf 108183) (lf 108183)) (node (lf 33485083321) (lf 7331841249937450) (lf 33485083321) (lf 33485083321))) (node (node (lf 9857674860046344) (lf 14596220692558) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 25954185889) (lf 7472305472045110) (lf 25954185889) (lf 25954185889)) (node (lf 24202299619408) (lf 22048425996) (lf 24202299619408) (lf 24202299619408)) (lf 211225)) (node (node (lf 84643) (lf 17479207775248) (lf 84643) (lf 84643)) (node (lf 7614145052117128) (lf 8458844703336520) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 6489131342348980264) (lf 12666437398564) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 210267))) (node (node (node (lf 43855495) (lf 32263430160) (lf 43855495) (lf 43855495)) (node (lf 17064465) (lf 8950594840072216) (lf 17064465) (lf 17064465)) (node (lf 32401366733) (lf 15352405205034) (lf 32401366733) (lf 32401366733)) (node (lf 30729779) (lf 8177090014781476) (lf 30729779) (lf 30729779))) (node (node (lf 10884489737) (lf 13426115510326) (lf 10884489737) (lf 10884489737)) (node (lf 50688665) (lf 8742238190362654) (lf 50688665) (lf 50688665)) (node (lf 31765065) (lf 11700580406280) (lf 31765065) (lf 31765065)) (node (lf 66975467) (lf 7331429738380336) (lf 66975467) (lf 66975467))) (node (node (lf 7612490269927560) (lf 17484863044704) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 100933) (lf 8951011183467574) (lf 100933) (lf 100933)) (node (lf 118467) (lf 12250873095180) (lf 118467) (lf 118467)) (lf 200999)) (node (node (lf 5513169417) (lf 14183613110288) (lf 5513169417) (lf 5513169417)) (node (lf 105037) (lf 8741144852742220) (lf 105037) (lf 105037)) (node (lf 6525512327493358634) (lf 44646442) (lf 6525512327493358634) (lf 6525512327493358634)) (lf 199017))) (node (node (node (lf 13764332424324) (lf 13765812719640) (lf 13764332424324) (lf 13764332424324)) (node (lf 64320179) (lf 8741137873420312) (lf 64320179) (lf 64320179)) (node (lf 109267) (lf 31730751548) (lf 109267) (lf 109267)) (node (lf 127733) (lf 8174891259944998) (lf 127733) (lf 127733))) (node (node (lf 18977855382532) (lf 14182024780864) (lf 18977855382532) (lf 18977855382532)) (node (lf 97855) (lf 15418957791272) (lf 97855) (lf 97855)) (node (lf 47643) (lf 16236078462984) (lf 47643) (lf 47643)) (node (lf 17556546632894) (lf 7331843128985656) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 42022028) (lf 15413589061648) (lf 42022028) (lf 42022028)) (node (lf 101959) (lf 8950600208781376) (lf 101959) (lf 101959)) (node (lf 62247653) (lf 27954028556) (lf 62247653) (lf 62247653)) (lf 219457)) (node (node (lf 14105727497) (lf 17072526508048) (lf 14105727497) (lf 14105727497)) (node (lf 31864494789) (lf 8953351672225876) (lf 31864494789) (lf 31864494789)) (node (lf 63298277) (lf 51462212) (lf 63298277) (lf 63298277)) (lf 216433)))) (node (node (node (node (lf 3412485) (lf 213375) (lf 3412485) (lf 3412485)) (node (lf 16009741) (lf 14588952203288) (lf 16009741) (lf 16009741)) (node (lf 8389164252632262) (lf 29975199786) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34288291535) (lf 7330053738222628) (lf 34288291535) (lf 34288291535))) (node (node (lf 20193805) (lf 14044987168798) (lf 20193805) (lf 20193805)) (node (lf 25684176535) (lf 8949358694788126) (lf 25684176535) (lf 25684176535)) (node (lf 48663) (lf 5850382196022280) (lf 48663) (lf 48663)) (node (lf 8953906156129462) (lf 12667216490538) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 41759383) (lf 15420057501768) (lf 41759383) (lf 41759383)) (node (lf 66944671) (lf 17482429013032) (lf 66944671) (lf 66944671)) (node (lf 49759) (lf 21511567372) (lf 49759) (lf 49759)) (node (lf 203021) (lf 8317830993846334) (lf 203021) (lf 203021))) (node (node (lf 25946308249) (lf 28476198928) (lf 25946308249) (lf 25946308249)) (node (lf 5911824443228325896) (lf 8953348987871296) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 64868007) (lf 8177087061991438) (lf 64868007) (lf 64868007)) (lf 213327))) (node (node (node (lf 43330181) (lf 24470383632) (lf 43330181) (lf 43330181)) (node (lf 50157199) (lf 7261195211407384) (lf 50157199) (lf 50157199)) (node (lf 13040392777) (lf 16246159497252) (lf 13040392777) (lf 13040392777)) (node (lf 32409246385) (lf 8175440747327524) (lf 32409246385) (lf 32409246385))) (node (node (lf 41754247) (lf 27691621416) (lf 41754247) (lf 41754247)) (node (lf 16255315481) (lf 8739764289181726) (lf 16255315481) (lf 16255315481)) (node (lf 126663) (lf 8174062599686152) (lf 126663) (lf 126663)) (node (lf 17144231342264) (lf 31183130666) (lf 17144231342264) (lf 17144231342264))) (node (node (lf 9857679021582344) (lf 17070130262094) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 25953923248) (lf 8950049110786102) (lf 25953923248) (lf 25953923248)) (node (lf 15491735330976) (lf 6204150601765900) (lf 15491735330976) (lf 15491735330976)) (lf 220441)) (node (node (lf 84517) (lf 14594320924688) (lf 84517) (lf 84517)) (node (lf 8177645701662856) (lf 8742243827507272) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 32407669449) (lf 16239850215460) (lf 32407669449) (lf 32407669449)) (lf 207763))) (node (node (node (lf 9802355207) (lf 34124367376) (lf 9802355207) (lf 9802355207)) (node (lf 15183667753) (lf 8458288505067544) (lf 15183667753) (lf 15183667753)) (node (lf 30253882057) (lf 55399466) (lf 30253882057) (lf 30253882057)) (node (lf 125557) (lf 31181557796) (lf 125557) (lf 125557))) (node (node (lf 9575653213215752) (lf 14592999467062) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 17068248624280) (lf 13768341875752) (lf 17068248624280) (lf 17068248624280)) (node (lf 56994505) (lf 22852686856) (lf 56994505) (lf 56994505)) (node (lf 128236) (lf 27963465776) (lf 128236) (lf 128236))) (node (node (lf 13835) (lf 17488066179107) (lf 13835) (lf 13835)) (node (lf 11428727301) (lf 8459666921144374) (lf 11428727301) (lf 11428727301)) (node (lf 100003) (lf 8175437526102028) (lf 100003) (lf 100003)) (lf 197939)) (node (node (lf 14105727527) (lf 17069842143248) (lf 14105727527) (lf 14105727527)) (node (lf 10891856397) (lf 8458845508642894) (lf 10891856397) (lf 10891856397)) (node (lf 62248619) (lf 15966851354674) (lf 62248619) (lf 62248619)) (lf 209257))) (node (node (node (lf 26883461764) (lf 14594741413912) (lf 26883461764) (lf 26883461764)) (node (lf 48581269) (lf 8953893374980120) (lf 48581269) (lf 48581269)) (node (lf 15725791765) (lf 48700) (lf 15725791765) (lf 15725791765)) (node (lf 64342741) (lf 24739606566) (lf 64342741) (lf 64342741))) (node (node (lf 55913107) (lf 15418975371328) (lf 55913107) (lf 55913107)) (node (lf 8740695583) (lf 14045636759592) (lf 8740695583) (lf 8740695583)) (node (lf 63051) (lf 7331836686534664) (lf 63051) (lf 63051)) (node (lf 201987) (lf 32797419576) (lf 201987) (lf 201987))) (node (node (lf 10069194215795726) (lf 21216902160) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 27041351) (lf 8458293873776704) (lf 27041351) (lf 27041351)) (node (lf 64346853) (lf 31980575756) (lf 64346853) (lf 64346853)) (lf 200005)) (node (node (lf 12867109) (lf 17488066179088) (lf 12867109) (lf 12867109)) (node (lf 16245767640260) (lf 8953903038656608) (lf 16245767640260) (lf 16245767640260)) (node (lf 122479) (lf 61948012) (lf 122479) (lf 122479)) (lf 200053))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22d8bc57ddca4a7dd5f6b1669f69846c5f6089865a7dc8f55845cc467b0611318482af29182ad154c9b6154610f8368d597e6ca467e6421b32f8db907fc21a07f610b132867d841c79a28b61033a090360c08a0637460ff1658681154c2727d68d59153c54e261855181be06e35442af0ab830183ecd36828ca5682860f733e891983cc9d281ac246166a06983bcd0617e9f9983ac302839df7219860e32918d0617e8d921318dd2837df6e19760db3d290117c9c8ee7c94ed740c8ed5835c8e61ac8901834c0620544ec340e8ec1833ca5a2748a81832cc3a82f60c714182e9830dfc24034f5f40e8f5e25360bf34a8d322b060370cda03582ecdba36f8bb282dcafe2fe6037295a03618b89863795fa72819fa582cc8ee08289c624660af29388ca2728a7982ace8232f903a4038d593bccef63bc5fb739b9fb609c60a74118f473fc8f45828cd9e379609f0338279826ccfa36e609716b8299824ca3e3428d921838dd27f18a69823c9ae822cb5a358607f293833a81f5fdf0b09fdd298c9a22258a61821cb362e46083044803981fc25618c9e8181ec61a1a060772dc8b7a81ccda236e606f250874181ac2060a860673498d7d818c8c629e4b7b2dea05a2b0605f033826d816cbe63698db5800cee23bb903a3e58e823e4a0020c060577e782263e683023a5cef63a5605328a8db93b1d01a3b1604f09ca04b3e2a0474068e71810cd223468ac17e4d03a7e441ff07f80397dddf760c05fbb3b88eee40e8f963a08f920c089ee29a420318082027ee5f6f7db903580fcc2a20f603b295862e0c88a2a379603308b860a80c6037295862e7a05fe37f88e8180cc9aa28f82b6804830180bcdae36a8ac180ace927f3865d809c8ee24649131b38911808c8ee244601f3e58f91806c20a24660171678d7d804dea609c600f0898f5503fca5618f8c2e37b40fb03e800603f600b295863e3795f8b2de9f89362cb2a2bb8d89801cbfe31b600324b8a697ffcb4a7fec5663615ff730e8c422b05ff330b8de17fbcd1e2958cd63398d9e3789feb3058c1e2b05fe727782a17f6ca467f65fe340e8f817e4ca467e45fdf296861e09583217f6ca6a3e0903a7e4ce8240d9f917e1c9de7e15fd77a1865a7f4cf927f3cf963bb5ee7293834e7b95fcb2758b863615fa329389ce7e85fc73e09fc340e90357efcbf236f5fbb2918d161808dd17edc1de0ba5fb33e09e857ebc2060ba5fab08282e97e9ca4634586163745fa30d48a817e7c9aa29a5f9b374820340d903a3b8865907dc20207d80397e5ca4e2a04f5729285f60ad83013c7cf5640c8f1d7e4c3022528dd17e3cb2a3785f8b3478a562dc8ac236b8c163785f8709182a17e0ccd63398ac17dfcf963a45f7b3e48f964085f771969f733a09f6f40e8ee17dac24634d85557d9c9be2455f631b389153aac58a26d82792d0c0de3aa902a3884b3f2d08b3e2625f5f34d8de502cc3722d080b17d6d02239ecf9639e5f572bb8b8d7d4caee2fe43830dd9f510d7c35e0e05f5304583f97d3c12a28b5f4b27589897d1c9860a95f433248aee2cd8b8d7bcc95a2579ef13c2cf7e3c24e9b3ac8e997cfc7ea28b47e71f98a2d7cdc1167cd47131c480391b1c69623f86c5362cc762e440b302c83a135ecd7a2578d893edd00a3ed4e3b40b8e3937dcdf60004dfb37e8001401c6aa28b4fff2f38a2d3afcffe40b8fb11bac6a21fe86e91b2c6962b888fe1b247e31f88a2d39fd02a3af4e1f09e8e0f3878e7d07bccce07b8e0e40150031a886e93eacf063f790013acd02a3aa4e033808eb1385ca8e3858fa97cecbb62ee8a2d0e7cac200e839e2b0803a34e825a1574e671a880862c486e1383ce0e3995f372ef83f97cccbbe2fe5f2f258855d1e7c79e2015f2b7b482f17c9c9be2465f2338f8f034028f017c7c36e0218b120e15f1b2f4812e0fe5f170d980960e35f133919f0f40e8e817c2c94e3a2901a3d8542b161857216294297c1c57a16394517c0c08e2c7838d7bfcac23088bf97bec6627bdd0164068ee57bcca4e29d8de2288883d2e7cb9e542956a2d795653c9cff23c94b9f2e7951a2d695152e7cb622d995ad2e6cb9e2a48b997bbc3be0e9997d7baca4e7b9c9ce2a05ee329388aa1e688417b7c2c20c74bc72949ebd1dfcbc231242d30b480391dcc77e25687712f0cbc62f08a2d7b6c7a228b8bc22135ed727682a57b4c2c60b280397b3c9da0aa5ecb3e18f4b40c8f551e9c7a62134e1b3868f4924fc94a24f8dd17b1ca521c2879a22988417b0ca4e22c9ebf1c288497aec70a29388b22105eb729388be29e5eb31e687fd7abca4a26d8226162830a7aac27a7a9ce8240e8e6d7a8ca4a0ad8d920c182af3748e923e590490a6c2ae25882997a7cb162ea8c110b3c24a0b3832d7a6caf22e25e972fa9e932fd8ac17a3c9b615f8d597a2c5fe79f5e8728f899228c8a697a0c2c20c85e7f08e830179eca3622387d179dca3e22889aa29c5e7328d8a3e2239e6f26a8a61044c1120468a2d) (ReplayFast.packedGroup 6 0x833cd9e37a60033828f6d7eee0023545eef3de9eee7ee86ae32f891d824c16637d8e597c1c27a8119f0580fdf7a29c600325087397eecb5a3595f073e28a717c0df0e7bfcf8229c5eef3c88f7a2d6873a2508d617b6cd9e3785ea31e1881d40ec04207880de37e8e2540cc70a1da502f019806e245502b096901b02a89892dec24e00e4b732dc8b79405ca4288c500b2ec9efd3e4c9de3e44ff328f9fb93f8ca3e8004fdf0ada1a13f4c9968654fcb269a0913f0c34a8334fbf2949ed93e9c6127a84fa322da03d3e7c5867c143bb0ee9eed3e5c3ca7c04307292830529cca3e29c44d70da84d50e3c3620e346c31a586c1208ca42208490b2398909240c8e62404a6f28f8a6d374ca46374430f292830d0bfca4a0bf430b2928309375ca463754dcf2918dcd377ca46377482f290882d20aca4220a481f290881d209ca422094f673e58f65395cf963954e4f3e58e4d37fd00a37f4e2b4028e293dad02e3da4dfb40b8df93bfd02e3bf4e5f40b8e5d3a7d02e3a74f7f40b8fc93cbcff23cb4e4b3fc8e493c4d01a3c44f7b40690152ebd0322eb4f1740c8f153cad0323ca4f6340e8f61073d03a0734ed340e8ed13b7cede3f84f773b78fbd3c3cede3c347073df870538bcf7e38b4e633f78e612a3d02a2a34df740a8df53dcd02a3f44e4340a8e412ebcfc22eb4a8f3e78a8d3dbcfa62a34f6b3e88a8d282cf7a2824f673dd8a093d8cf6e2824f173dc8a09253cf662534f133d8894d395cf6a25347073c58705384cf121c141cf39581cd000ce120004e07381800137fcdfe0006253341a11336482b684443930d88391298ca3e298624f08e83032928301299ca3e299491326f8911892c2c20cc823e0c84ddb2918dd97a3cd0a7a35e8b2929e897e3ca567e361ab277a1a97afc8b67af6143367a14183cc34e83c5f8716a9f857d9c8ee7d94a832958a811b2c05a1b25edf2969edd1e9ca521e946db1a886d91b9c6a21b94cbb23d8cb9076c8fa07643870db83850e8c3720e84a872938a8529fca4e29f4a7b2938a79247c8ee247491723b89151eac6aa1ea46df1a886dd1b8c6a21b8484329488410fec3760fe4847294884520fca5220f484b2948849213ca522134df32958df1378ca563784deb2958de9138c37a138432b29683297a0ca5a7a0431f296831d0c8ca5a0c843272968325379ca563794def2958ded881c9ca88162470cd9fdd84bcd9e84b60fb188a0f97cdc3767cd5f1b0dd9f197adc9ca7ad42cf29682cd865c886865624304c81c188fc25618c832f296832d81dccee81d8d7988eccea35f491b27089192e0c9d633b8d7e35e8dba3488b82874491b23b821624662371c3898988cc2fe280882179bc9aa28f827a8129e6d387c9aa7a18e1e3e6622f2758b8635d613733ba13636ea212874622b0e68b45889c06203a4aab2aa8b8d888c22e14e5f8f34c9f8d7d7cd9e7d7621f884a21636f621b3389fe983dc8ee085a0f5885cbe682f62132fb8cf6371620f294870a262620b0f29c15881ca4e22f8a7d872c4c231b4f333e58f31818ca4e8185f9f2be8b913e4cd1e16d8d7e3618cda7e24e7328f9f9e3e48f8a3e5901a4088e7226d858e0358b668724a6b28f8a69880c9821de61ff15e8d0a35661fb26d858e0358b6687dc27a7d68d6187cc8aa1ff61ef29282260c061eb219a179879def619561e333b8d7d877df6e1984e8324b8e81876df6e19561d73b8865d874cda63688ac1873ca2a3704f234068f21871cbee8715fcf26c82793a4ce927f38651872e18a09e61c72f98ac17afcc327af60ef291a0ed7fccd9e7fc61c3367863e85060ef364a0ed86fcd62403903740e8a4640d8dd17fcca567fc61bb7de8d6186dcd9e2958d1e7fc60173498cee80561b33648a461838d163745fdb7f6a1af24b892a0ab61ab34985aa36161a733b85b635e61a32698d921849fd9867c57a866cd0a3584d5f2d28d5d865cb6603486b21d16163271a1617d7ca5a18e9f5d864c1321f6618f3ce8f197afca5a0619ebd241c8e6241434329689d20d08a8183aca4a83a4e8329286623b88ee640e901a3a090160c0a18b2528d61861cbb282f6183161866185fc6b2794617b1bc874185dcc72405901a3fa614f270a14d85cc56a12f866185bc36e144616b3618b3226261673478d7d855c6b21ce6123144a15614561031818d061618a4a08989b6848a101382c0023df8e09815ca4a815616333ea019857c22609c615b032827979fca4a1859e7d855c07e0e1603f1c2a03d854c742668cf2639d4ef72e69bf9394cef6394598768599860ec99a13ced03a3ce427f33b8db909ac27e24b8269850ca56850614f23b8919244c8ee2445f6323b9f61852cb6626b80d21bc886e1d061473e68ef2199614330b8de93fbcff23fb613f258898635f613b2fc8db584dcd222dc8d7584cccf6370612f2958d1e3796127371a12635f491b33a891984acee2198601b23ba019849cbee2f9a041848d03a3b8900e39b866235883ee09e611f)) (q (ReplayFast.packedGroup 6 0x26f9f6195ec9be1de657701c807a24565730b082ed3ffc3fa7c68ffd0b4c24a0ca832609482d1832e0be37b4f6f379a0ca37a470727c87861e28f5e3db80921c1656f26a8a69918e4622db656b364a4c9959c962260877590ee43a89365630cda55d8d0ca32264a341092c24a7a0655f0b082e97a4cbb27a4655b2db80de955ce2e3ee655320d88d98d0c88e8d0654f1e18825952e3d63a265472888de9899c252899654326689ae527653f7e5895e258a0398fbe3ee358653b2ff8de18bfc0628bf494f29086f225365373de8d6194cc9b6033a29194bc1860c94ab32ac8bf994ae49a0c35a7f94aa53294b9d2210f9a7d94cc3fe10a84266a2652f10384126a7652b94a9c56694841a70b652b94a9a4e10c9c3994ac4061009a5d949c60a56a651b269a519804c226804a1ed948c0ce79b651f27a8a69946c99a26d94d9945ca3a24265132cc8b2e262650b9428841943d7e253889a626d89ae52857e3264899e26594a1538d4e226a97e1942c48e20f64b33ca87d92bccaf292c6507103842674a65032fc815193fcd16932e4ca29964fb3418d0a4db604f8139e7193dc22e09c64f31ac890593bcd06342947193acd0634296c5939c9b63dea046358894a09c64e322e8a85937c9ee27a82ad154c22e15464db2318a857d9c9ca7e546d32288a6d084c6d20849f65935c84a2568a79934cbf27ac500b36e8dc62888da22fc9009933c5a63499fc9932d0363e064c77f8a441930cbf21ff500b402883d92fc1867b164bb2758b861da60bb367866e82ea0a236e8dbe2fa8afe82f64b700280ed819c5a6819641b273a41992ccaee37164af2d2849e31c64ab18ba12d929c18621364a32a38ef932ac8ba30c8ca9927cd36919649b8bd8829925ccee19fa49391c8dc5923c5ee922c5968426487165a451856c58e856648332f8f7a7a3647f7a1a47b7e98f8191dc0a688964733248d79886e21a378646f8859fea378646b02e8771919cc2e37b64633dd8001917c0d206f645b1ab8801915c5a6914c4ca3a9644f33c8d79912ca2a911c7f60bc644328c8a6590fcc2a20f643b7f89e8582ecd9e19ba0ba37a641b3678d1e84b8de219ba1663618dbe3398cd62caa41990dc62a84b643318a8c4637b642f261832d90ade86909c60a0ad8f827c3a24d79fd04279f64230ad86123649fd9861e41e3678dbe2bfa0a28618de9907cd9e36e641b2ec8ac1905c0ca1639e6d904cf6e3c286c1902c00a902640f032a406163902239e8279902c14a7ca64071638b5e359640304c82f18d5c1628d588258ffc1b60bf81320ac82f18fec1620bf633f0ada33d3a9c61a19f4c3f3c38ea530dcc3e30d8ac18fdcb021b8625b08ea2598a3c1628a363cf3de8f223c48d621d0821e159a3cd8fccf4e3a583058fbce5640863eb3458f1241063678d982fd8f9cb0a1b663e33a590258f7d0228f6e01e29a63d73de8d598f4e3360bc63cf02e82a98f2c70a20f63c77a5a1d236d63c3809891632f86ae7ee63bf3de8f227ee63bb8078a6d885cbee88563b71e18f618ecc07a1b763af26182a18eac1620c163a71bc9ea18e8ca32264887e1aca26d8e7c32e8e6c17205f80398e5c1568e4c8ae1e6a2798e3ded20ba638b1bc90157acc8ae7ac606f0348b6681b63873478d858e0cd9e8dfcd1e378637b20a819631b637725689820a963730558196801884d2c4cb12400479f2fc88c2052879d8dbcf463e3636b08f82a98d9c94620863632169ea18d7c60a0ada24d8d6cc0620a8826251a35728082fd8d4cc4230e9f818d3cbb22fe634b25f884d0c8c63a0c863470588fa5843e10e24263438138a658cfc61287b633b7cf82ed8cdc07a1b86333207a0a6373632f811a2b98cac10e0546327055a32322da29d8c7c8ca2728a7d8c6c2c28c5c25618c83218c4c6f2058a2ba3c887418c3cf221cf630b08582f18c1c1560cb600b367a009896c2b6896630333b8d798bfc09e03b501705890158becde637885ee2ff830a209a2f73d18e8d8bce1d228b62ef1dda2eb25f8d858b9cb4a1dd62e32fc9fbe8848a2220187fe01e86e532ecd2e1378cb98b7c9fe37362db2818dd18b5c1120545fa77c39fc279fdfa679f62d326ea0f5253c94e3c987418b3cd9e8b2cd3618d8de58b1c9ba29e62c33418dcd8afe2927d6a1993c7c06603b424f1d18f1e24041db09381d98aece8a3d090158ade0be37862b3270a14e33a81de808826e1ab89461cf62af018815200680ed8aacd928a9cd06374483b2f0883a1ea619b15fa1998a8ccbe36d629f1c288418a6c9be83d62978748db98a4c22e15f82798a3c6f2208628b2daa2873da8fb12decb5a81b425b0968b798a0c9ce29e627f4008b022c28dc189ecc3221162777a19ecb7b2890189cdfc629a626f2418f4a3e18a6589acf664124e1b2078c663868ff5899c24a00e44db18fa12d076c4da07662632c286e1836e0da240625f1e6883d896cd9218282ad895ca0220862332999eca24261a32478e6614761971748f61) (ReplayFast.packedGroup 6 0x6359901972ca5629692221849135609c16260961872958a5a861a5ca183a5cf182955d972e1862958a5a548861259f65bf2cd80a60e861f7089a1f5910c6726135d5f25d897a75759233019921896c8167a761bb345a2593a6ce9a7716197173a195861c5fa2958a5a17c85f654f60bb285a0ba0bc58d7637864e63560bb2938a5a08183597c8ca329085f030239d9d7a4c64211785590e4c08e0e45e073179dd32c58b6d771c0967675db72948a562969db6565860e54a5db72948a56184860a5ab5d9f2c8838d766c10e0625d5f165855d755c8762289635750c2060a95d3328582f174bc50a0bc5d27186855d747c99291055c705895c5740c38e735cb6e3ddcf763ae5cd32749f95361c9de3615ca301486c27c88145727c0de3c38e31723c34a0bd5c6f05888767c08305715c6f22198821713d25a4958039711c9c233aa021308cc221c5883d70fc34e8c75c332bb8afe35d5bf326888662995bbf2688a71365c9262518a667f8830124ec93224e8d960ad8f616e1da9e71584467675a832ef9a572c18bf968ecb5e2d696091f8c7e2722597f0828915465cc7e2fe47e31f89196861a1422ad8a9e2fe4bcb2f29c7e70783c265f4bcb2f283aa0f699992f2d9da0eb9cf51f8cd9e465a1868288a9e37a8bca465a1860058a9e0e18d9e7ef8a56465a1861aaa0a225a8a2e36e80261f88d3225f895e84ba0fa69582da1a083a213b85ae68e9a827a49bbd695d196861a0a200d87e234aa0fa1389a55467cfee3e351971f88d9e0de836e0dd9196695801200b81521fe8dbd465c3760db837a1f8a0a234c8d9e37aa12e4659d6668e8c8671351970dd836e004802e0dc837a1f8a0a234c8d2a25f896a2578d9e37aa12e2959b8669581527ef8dbe7cf87f60b68a7a1da8c466a0919e6fc91956e1c3760de836e71b9dc61039d31664cb022c28dc565cd9720f583be0fb996965cd9720f883b26645b6b6da9b86769597374799716e1dc6610f9aa96dadb6a726842a6b75b6b109843269b5aaf2fd8dbd6a0db6a6e183b26ef5a576959aae74b843e6a05aaf10384126ab5a5770c9c6a1069a5570edc3a7129a9a10f9d6170edace106840e69b5acf86e9c99698da6272384126b35a63106840e6985a8f7559a8e10f9c3d6a8c51e07584e1692dbde692843e6e05a8b6a89c3a6a284166975c3b1089c396a8dad672584127575a976a5841a10f9c456a5da961039a692a8cb0637147e33678dea7228bb21f8a0a234ca0fa2a89ca22f283a26a84aa32a78aa28615aa37409cd61709cd11f8cd9e36fa0a234c8d9e37aa12e7598d9e37a87e26a89c9e19f5aa33678dea1f89aa2727c45a9725c2f75f840e72f5aa36a8a0fa8288d9e37a87e22ec9db614b9c2e1709c9e459a185727c3b20ef9c5570bc52e2a7916a2f283b20ef85d670b5aa3367a0a237a8bb276d9c9e7179d9a10f840e6a89f367495c9f36786868288dea2ec9db61f8852e72785c27245c9f83e83a6459916a82e47e38288d323678dea84b87e27228bb27509db67599e0676c84267275d6731d9f55750c7e27228d9e37a8bb28288d3284b8c7e1169d4296f9d65750caf22c19d41759da3a0e19d437599c9e1039e052f2c3762f2a5ce0fe5c8b3678dbd1f8cd9e36f8d9e37a9c8a2ec845a82887e276d9ca56aedd42774841a6ae60334aa8b5a48f47e372287e280c60371fd88d980cdb9e1039bcd6fccb5a237960a580933221d9bf17a4cb4a00980161a8919a46880ea1dd8b5a45d47e30ec837e3678dea31f8bb2134a0a234c8d2a25f896a257a12e19d850e1448cf62fea5be7289e0a0d281de2d28d9e83e8a5680d82d60d48a2e1f886aa1dd9e922e790ce459919e463857e80c5e0b0a280e9728c022009a0bd722e0a219f8d9e7228dea2ec9ca276dcb0696f8385728ddba72984267835197465919a7a45c8b371850276d9e0a72884367225e0b109842e7825db77169db61109d91976cb060e15d0317285d674065d7974a5d6490888a48965d7225887e49865d34a9923e21a9275973c03282f6233264a231972c5d61709d61971ce523e664c7264a4c5970c57a71c61bb6b79d8b1049d6174dcb5a78a43570d59f9568ecaf22e35a3768e840e68d5c3b1119c39747c3ca7035c732698b5e86e8a69713dd1e7139d8a0ff9c71713c40a1059c4d747dd36747842e70c65bf004801682f65bb26e9f9596dcb2e34f65b396c888e22894bd96cd2f222292e196bc33695c65ab209a5a72798a6503fc95e03f65a337a8dee34ca02d967c962966c6267a0659728d8a65964ca362228a65812c9aa22680ce29ca04a8a462878a18b6d937c23a34289a6185a4de91ee47a29a603f269889680fa0897d8c9be2449f6232f81de15445370d8836a14d64b392c8f85668ce8e3d18e8a292a5911d1c9b62d680ce09e99a21d1659305886f23c489f2208658f26d8271962c9fe2074553342855182ee14282e658730b8dee37a895e34c89168098b0a80b658321288462608a260cb657f))) (q (q (ReplayFast.packedGroup 6 0x2a9601b62789c6898a01992cc452113855d925c95225b82a18ebc95e8eb40b709080b587cc6b22d99e5177fc37a0dc855977cdb5e78688fe78d5b5777f9b5623f9df1836c5f687c4b0b027806203c46e3081989e271a01a2c286e295d82f5773e0d20a6512f57384ba4d9512b75d9dce1729e213dac2c60de84e22ae9ed1395c892222885e4f24d672398a3a3c54d57355892a3594c0330ca3c92f6ca3a2668b5a1aca0da35947a7147850e32c84e105ec17a1e94baf44a912e00e429f09080e20a745df341899a3568cc214d853a17785311a6df96257a009177cd0629188e62668a3a3958d62356869a2c6809a2b38d922918b5e0e38eae3da8bda300878a2eb85de3c5644308582e9906cc322f163333418d92301a331901c5ea12c86558eac9ca22c8a7d8afc4ae17a86558a4ca467f08f5e89bc9f68a9624328ea4f1074c252074803988ccb5e2d6943187cc5f217e953d866cd0a970615b26da159861c9b6901608b268a089782c9b68af40670199e09859ca3288c54e394694e182ec5b2925605726da19923ac9b68a441cf23a81cd384c69a3845d332959d311b9cb0a1b95d672ca9d6580dc9b6950432309583213e8ca563e860332648a3289b602f26e89157fac34e734435727483557f8c34694f5fc736485fa8a958df9069ee93b6cc069628dd53b5c5e23b68ed67df903e6375f8780a83057a4c2c20cc82e934cca622258f8e3fb8c7134acd3234aa02e7fa8de920ec8661bc881d049ca2e0498839620c88e1f798827475db71a89d5f085891574cc8f21a989de3478989745c62a1f85cbb33b8dc5709d2ae86e91c96d1c9aa26792896a3c2067e159871a886aa87c591b64699860f283e27095a631a8989d685c2060bd59cb341a569666ca2a0ba597f30181626d1597328a8dbd648d11a2d690f1646da1674583ae72e591780c92a561bca3293243bb65c986e0ee9c1e0f49999642c6a21a989da1dd58f36989a8d637c2b6635c612374894a0c058d30329e6d632c37e6a284426a558c329588f21a9984734d984562ec6128ea58b322b98a5494c85261798a6494885a21f9229494d2522199225629c6a21aaa4c1628c9e6209589f271997d626cd9e29598971aa88f20b08a2d623ca36216878692c9d1d620cf2e3e358731aa86a690f586f65c99ca71783ae73b585f1a886a692e5857277a015612c9de23c86a63499847091898960fc5ba7f9583b931830160accee27785b6859581747a86b247e581349a924e1ac929d601c58a963503322d9031243e2427ca46e724386e5571dfc686c558b7f8830554ac9ea281a055309cc2654a98a2109985554ac40263c4c27632985e10398992a5c00600681511bac07a2c086e914ac4ea14a98162a598ca617840e110989a7cd98d12a5c4ea14a98162a5986e10084366159f366204a9713a852a60584260ff98d67cd98a1158cc263068ac114ad8a601d807e74c44eb13aa44213a84521588a1214aa0ba01d83862c18b0e370452b60f98461068529158c4ea114a5ed13ac4ea642452b60f841e103981113ad8722a5852a861852a17b8976293897a296855e158859a13a835a646452b61c852a18485ee2a59d5e1328a5229698c2116952914ad58a61c852a2a5c44e630452b13285ee2959d5e5719db660c887660a86762a584ca295845662b989e623852a57683c20f1980697898b160cc60a4db582b609845660f55c717b9d5e2958a5a54795b24c9953e60e85b216b95b65098b5e26980ca8af4a9760e8a5260c98966378a9657193292a5c3c20ea83c62a5552b612982a54a584b296982a648953560ad82a60ed8de14a989560ac676613558b61c85ee2948a562938a5a56295aa4fca5265f396c60589d5e118844e60a558b13285ee2948a4e2968612568958a1838c0654c9d5e119844e62e581360e98129819849622ca52293a03561cc5c6640580f01d98713e5c3623e54a97622980e97d9915255c6462958a4e2968a961908956166835a61359070dd83fa2ad803963cc3fe61b58d763c98ca10b986d255c95663558e30b8851d255ca9611498e2255864697949572968a561918a961909e92137846e117897225d8b46255990597bd902630840e62249570dea5ee1918a12293897a296895636e84fa2bf991a0d684ce0a98bf22f9806205480322b0591b28582e9641ca1236f58e364098c21079919629c3862c18b0e97c4a972a5864961ccb0e0e14a97638a5ee9808a966419f36629840e61ca60701da5d92a5c41e11098a661c81160fe80762a58385980d84e191a60286158e31918a4e29698e2861864a166835a61166032938a5a1668359607cafa606c0760e15817980981a60784266056603980985e10c986d980c42a10f98c997fc2b687b65f72bea5f997be5f697b65fb01a83857a4c976295897a2969e9197dc64682e464b19299092a9caa62fe65f32848dc197bca160bb65eb32684cd979cc92133464b637864a64065e32948a4e1d888dd977cb360e858d7) (ReplayFast.packedGroup 6 0x3e09fc21be888e216930242092d641f935e20e936e184a64520ecc2a367a21e37846fb28d89a629a8f8a81186fa4d8946254b822685695c91beca362698a6a3e09f0e1be93024b58fde97f936e1c1c5ee1f846fb28d9d161be94063f794711beca362698a6a3e28f7a1be86ba3568cbe36e8dc628a8bd604f82f26209f361ba88fe6d485c677c46bb16386b91beca6a3e09f0e97fa56a54f46bb5408fde576463b43590da176e41e367a212154cce291b8dbd05ac8b63004003000816a073c33206dc2c27eb416b000816a5cb948a06d8a365b98e7257c41b7000816a5cb89a652281b659d857e07381de1ae9385073c22e15f8d0a1c789a628d8a3e481920e0b08a6a4e18f823e18f8a22386ba3ca8f7a79ba0567a38ace32f9f265c888e633088fe3d78b1a1c182f204c9e7906dc00205a82c206d81fa08382565cb8a36484920a4e1888e073a39d06dc002095816a5cb89a628d948a0b082f204c8a6a4e18f9a2238e52073832e05581b603295f1073c9a617b863a672973d05ae24605a81ce53a96be5dd89b615fa562077a2465af8d0a08597de28ea4f28438f5232f9fc2907a1b25fe41cf154a5620738216537976e81293dd073e5620738553891a562077a3a2529968617693a105ac16a4a892a60cda562083a5ae18981d105ac16a958855207346bb08ba04d154c1de2698216537857e08ba04e4f741cf89182165ad416b0738cbe28da562083816a907a5ae1548d0a07789a60cd92f242a90ae4fe857e08b81d217b8d9286ca4ca40f90422148f4a3dea046241a05609d86ae2d2a469154c1de2698a362238a663e09fc215485db15f822e8d0455386c94f905ac9a628da2460cd91ce474a41e96b96ce34181d217b8d92932888e05a41d30b081d27a041cf0738551074c32604381d1154e2460cd82c20ba81de08594de5ad857e15441cf2698a3695881de2428f4a4048f86965888e05a9e8e4bc416b8919369050d1ce4748039000c6fa5cb8002176814232f81ce1be972e000955605a85da0508cbe2698a365b9887e2998f8a3c887ae1aca3a2077859a1478e66238a64e7849dee0ad9d6e35385c63658739050c9a628d96e621f8a663e29eca5c8814262745db1be972e555800205a89a628d8a6a3e68e5208189da0919212482859a0a9938602e80e6038888e24384a657c41cf82c972105ad676059c9a628da63d050c6ae8ef8b6657c40031be972e555948a99c96769908f823ce9f0e3e18a363f7973e3678d3697f85ee37c8bfe31197121e1800220e97228a696e5000cd9e34d9f0e97f85ee37c8c465c4885a1e182b63ca82262698a3628f8d66176816632f8cc63708bd662387ce05088fe0738001059cf4a28da51624081e207986ba000cf3a7c3822628d8a3e481920e3678d360ada5fe0bf85ee37c8bfe31197121e1885a059816a7a88d6624e80021bf8d9a38566731be948a555972e99be426990666b8a686ea1dc60970d282068256667276a663018855e02980f17b2c87e1ac9eca299665f211884e1c288e1583d346033960d996e02626fa1a11beddce1be6657223a59598cc36e143662321f93a1773c7ae0d282067eb85ae72382ca77346fb988941e5688a361be89b629a8f8a3dea04698c953683e95b23418f9a394a29a567931e223951616380ca356826a32f81de23fa65628a82f204c84a607066574c78a363708bd604f9881993da823708a2a36983820bc663326d8a6a3e28f7a7a38fca32fa41e56c6623988a63253a8a3699366531e08841993d4ea269946a98fe42629a6633988a63198de15a5746623988822683ea63683e8a369908f8a8118fde08993fa989e15a596662383ea6211bec6fa50795a228d956639c95151bec6fa989a63398c96be86ea35e5fea4833a2a482907663328da6423e09f0e3f7a6321f885ee98f66338d796cd989d4ea5298a36269887e2998f863d2a6329078d9e8268cbe83594dd1bee0fa989a6311bdc90607981e23598f12240878a1e386fa1bd8cc6330a001992c21633ea1a1989c22683ea62698da0fa28d8e723f79659991d52a374663398c94f9990ca3695b663f3e0a63b7c3a5fd98de2525fe663334194ea5298a36269887e98bc61295a662b2f5a2a1989e2525e0662353a94fa28d8fdd931c22684446df8eca4c61b7661f2d68b5e4cc661b353866194ecee63ba8f7a3fb8d5a31a8d0294e4e830ad85f63a0a601985c78605882fe8bd882185de176358661322494ae535813e3cc65f37c39fc297c660f1819f762819f99982c5ea84666030ad85f683a50373418606198a0ea3b88a0640d65f3181a5ef8a98a0687b61df17ea1de7f165e317d822697f9ea63aa65c37c39fc20c18a068a95d5f26e9d5d7b0c9b61628d613cccbde7ae9ec21e08bfe1f68f3292e61f726da1f5950c2b617d85ea7e1653f224813e2f787de31c8f333cc8ff58ccc7861bca331949c8822249371931c20e0bd5b2b6cc9b1a1039b29930c6a623c898992ecbde31a5f577d58aee)) (q (ReplayFast.packedGroup 6 0xd487ae350a5867e585e61a1895e26389ca15985ee76aa64687cd4de87c94a5991c7ae76a8a869389db23678dbe87dcc7a3785db303e8a4a98fa64687d949e76c9499991d2fa6d494ae0349a0598fca4a50f943a5139db32398a3a76c61f35118b9a87c65870d487ae7e589ca1a180fa76a862a1aed52e1ae5db30ad8d921e1a26a8a946bb2a1885276ca4e292786ba91b93aa95ac0ca65946bb08993e65f186ba5dc649f4d39616920c0ce659646f1ac80d6681646b2d9a3d30359a198b6c0fa65961f72d994d976ccd422e6965a5e0a1f25fb5dab66486d91bdcd92184a2a640f90423d286f5179c3521a345df68e86460be816694685e615985de5108b5e5369d1653c54db3418d92184a1bd177da3a179a51a19182fa05985de17986460be81665368b5e74585664fc80ca165a4ea87d54db595a0fa79695cd177cd06089856636486128a9903e410904a3de8ec63588b5e59085de16595cd1d4cafe7cc45e71d49d1653c85e612786460be816636486128a990463fb94424bb8b5e2248e772f78c711d4d52e08985e619182fa059849e74593f259588922d7a15a2f78e75179da3a19182fa05985e653692ee74594f21d4a1ba51947531848d928a990463fb90423c882b6292903e359889218694422d784c23f48c7276c9dae52887b61d49da97c9cd5a4039f0e7f0a2da87b45e774582263a9a4ea79a85e51bec7622e645e784482265b186fa97f81de77c8e890dac3660da85e56a8daa21445a3b68e8cbe3719a3a32f87ae36e8a2a085900b2479f26402a3d11bec6fa5b163e3085a65968ee3a268e63df0b283f98efc9ba809a26280b63a30d4a5b92acca9a2ac47df2ef83f91f5c7d627987dd8d0ccfa37161a37f0a2a579ac61218296c568ec6460be81663138d4233ea29a68e8b9a79a610f7a3a3e28d75e572d69e55830c4c231c604f2d78c717cbe0c28234e7731c8fee39d5ea7539944e87c94ad79fc1622085833184983179ec09e03a5b5353986b252b59cb26689b6537425b0768d36096803a0e5855d561c70a21354cb089a3f9440c4b64d9500b2bf8b022474b27132868d1aec2b62c9455326689ae5da41671ae816615448b7216a595154c6ba154800222d823a29281de18282b64bb9d1653c8d9286c903e41282163d29f7e94694da0c38a3a359816293c878279e94c922dc6ba15481de1bec57e08ea35e7a9a58d1aec55200086fa1ae88b628d8fde18e947122de486000483b04581511aec9a6077a6423e2a0468578f827c38a3620e86ba17ba5fd1aec7e21ae483b99089a60778f8a811a15e159a4511bec55200086fa5199586440910629281de0ad8612364a2a640f8f4a085a51a5368a3a359a51693c878632f94a288494ca22d870a40246fb0009d161be85ee184a10a16596c51bec22689482264fc99ca97f455300086fa20e8552506915245385da08b95aa86c9042811931a8569511154c83a1be80026d49106440a212154a1ba53c5e7b05a94a1154e41e367855179bce8a79f5b5386e9b52796e4828d75df315f8d0a3de8ec67a3853232f84d21455d6f7589d2a1099c496d4c23a4fca35e672ce8a811a15a59558833a2a04685656a318a9e0d572c71a213466f19b9bdd20ec6fa000883a921953120ec6fa000883a9219465561c62253c552f341a4c5431c8862c9c6f2985483b08986fa0008b2620e822683ea25216587ae4fc977a884a64a03397e61b686b203e9a0520ed68247191ca4d988864318d9e20e8dbe5a8a216397c7863974b271be800292182264d98b26431d6c693aa1112c9d1c64728d9e20e8b2636f96a28858862397c1628be4e13754841e77e4b271e087863e896a11bec6fa0008b2639789a6431940e28d887e38450c726990c69659e7221f9309431cf8a3dea05681188ea431a04a2d992fd431d50a0329309397e66e2698a36397a4262994e5f21f888e4b74b271be80020598b264b389a628d888e384ca663e09fc2384a1b25094e1343190ca1764b2708b857e2698a362c9a0567a38b4a32f9f2636e8dc628a8bd60bc81321ba8a6a3e18f8a3caa04623aa58e02e877221488b61f787da23f87865614b2728da3dd026c8e694589023d781ca1af809a2c981ea3978e11501c70e2d14e731598d5934adc6e51746fb00086fa34a8e7250187ae165952733ea65939cc00234a952e1be87ae5728a365498e725404d2b00086fa54b8d2a1eb95cb165a64954fc95e7cb4d2b28da4222698a363858a663e2a0461eb8d2a5a294724db8e72089953e9924d2b2698a363858a663e2a0461eb863a269862a34a907e420a58534ac226856953e8688cfe459916a18a8d2a4d7553f159827a03395bd54be29a1be41db0b181d94d7c62a9194e1721f888e4d546fb92186f9366c6128aa4c0303281c1188c6229274a3f7889d761079e5924ec5ee1c1c4ca1a146fb1be8a362698a6a3e09f0e24e930293e92d61c1a5fd24ecd062528a362698a6a3e2a046745a4ee85695d91beca362698a6a) (ReplayFast.packedGroup 6 0x8d813a04d8e052f6c24e8b494822398a3a2f6902651d520b12d8c71409cd0629282b61848d923e9a2a6055903e7ae87823c54bdb093a2d25208a3a2f690265224bdb1eba0ae22e94768b1888652086b2793a3b204f9aed217c5de386824e94e8bda4b9a54e367a5ee4bc885e17da2d24ba899a36e8dbe32f8bd612c920a15ca58597bcd9e41b906a88765878b392d5953c24e2f6a54e4be65773808e3d953d2e61e1a2d24ba88e628ea54b29282b63fa615712ca4b92f6c24e95292f285592fa367a2d24baa54e2f6a3d64b7654f367906e41a85724b58dba34d8dbe2bf8ce29924bdb0868bd9855c2b62928d063649fc640f90423c8a1123e9892e25181568b492ea35987827ae92de2d68882855654b0939ef222e92fa8b18a7a4ba895a2398a3a3418a4a0ad8fa63fa8156994653b1778e1a09392d9949c7863cdc162224813e3cda659839c2b617da0e60c163f317a865d8f5c9ca22c8a798efc5f6058a3f25b962af17aa0ed8a3cd067f1a112410892e8f561930c2a2f66fb5fbb2408f5a3d28f264049fb97bedefa3564bd32f487a9828cf221ce5f5b3bc9df312b865d6fbc86220856e722187868a3520b94e8661481c9ba80947131a98711431e1920bc4f3706e8e523cd4f3339181bd397e2ae6814a7726ea5768ef4747341a60d093ceb609346f72c08aee1da424f08982b61d1857e8b486f63678dba33d8ce2431824e2728a7a22c8a768b3966a59b87860588a3a99d424f3138d9e36f8bd636e8cbe15f82261eba5260938a762358a7a257a0a237885ee2ffa5fe3a38fee3198e5e961424f9498d9e26d8f328b3966259b8b5a03386b228e824d3ccd0864228f324d450c73678dba3388cf636f920e48191ee1e1816243188628be96e634da0ae59d51ef367971247b91f288752077bc9676484920a3cccd3699246f78b482261bd9206894a5ee5ca8a3a0ad8f3299e97193ccd72a28e82b63cc5207089a25297b972a5bb8a3a409c6b265947470ad822626d8746367a2d236e8cbe409a10e6fb89ca29e885222c8a76481816298582fe250a5496fbc9b66fb9f5a90395dd6fbd37e2f69371409cd9e36e8cbe36f822626da10e483902609e80ce5b9a0ae8b39675409c9b639b8e0e7c3902697f8d5a17b8d0282856e747891de77c96e5483cd9e421908a8879385481e2ce59a4a778b393511d1c2b608989b68b486f61d1a25297b972a2248a3a29d8786058a6160bf89423a18e8a3a38f2a3dea0463d18d62356a58e95388fe31487cd29dc226894972a28e82b63cc97191d1c226949a25297b972a5bb86b21d146f708986f682ba2525cf46f70ad82261eb86f676aa25297b972a5bba68a1ac88866fb8a7679346f7481920e5cf97221bd96e59a2e0ae5bb8a7a43188ba5c64e2738e8e259a1cee6198668334d86369195f2716289b634186067c9667f058994999ec786058a6770bfa6733a1a66f3caa65b224813e7c4cbde1f64f33224813e12d8f3205582fe7c481b9659cb5a65946f71ac8a3a23982b608989b62928d061bd5ef330a88ba9389ef229e664b30d8de1987ca4a987664734d8de1987c786058886298582fe24c8f163a165ef894938d7d6c9b60338b5a09e9f5a35565875c48b5a5b6656b34d863637b65370ff9c99381ce0639881e987ccd0a15c8d597ddcaee2e24e1b38682b6177a1f252185ea94d946615c823a7dd653738685de521a1f294d85ea0be86360d69bcd94dce1a177948653c85ea83b8586510614318185fe5b14b433e5808e2d05df3885a141386ce1a3adc58a9824cff0858cfd386c2261778e1a15f9672894a2ce5cd4e1b177822626d8d42386a25297f97363a28e8e3dea0463d182720778eb659c85be77c4eb747f92021768002367863634d8eb637c8d622ff8c46250970e2179ea1887e21e7fc621b28982f1850cd9e884a21a36e4e1b177920247f85ee88c860a8508d9e59c800234d8df22ff8c465c387862178eb63868bd6370a49f33d8ce27fd4eb785080022d795ed33fccfe8094e0b3828eb591adf0e7f0a5ed89acd9e7fca21636d4feb364a26a7f14e1b3198e1a3fa894294d623317d86125cd61f317d948585fca2a0bc5ea77c383012cfcb3e0e85dcf2a78aae2e35a3b287898956fcaae2ae8d3e9304ef72a78aae2e245df77385dd1aec9fe1f445df68e85de1ae95be0d49f962728c4e350a2323bd543f50f80d24ba596712da53d56fc6ba0d49f9627295be15980fa7458226659a56a894a49d659cd423138b9a26da61e536a49e91a93a956fcc4e0d49f9627282263508b9a6fe8b5a2d79bca15f95be83ea2525854b137f08dd9021c0862c4560f2d6a17d1aec3521eb8d4296186ba7e589ca76aa1f21eb83527e589ca76a8a86263a4e23258c9a3718dbe32f8d8e28a8d9e0ba9ea60778d06141868217ba63e8a9903e4108f4a3dea5163548b6652746bb96183521eb9f962729daa03e86ba991a56a5839965991d3de4e8a46e4d146bb1eb9daa2a18c9636f8d9e1ae6587)))) (q (q (q (ReplayFast.packedGroup 6 0x3cbcf823cb82ad428c6ce6274feb2598a2d3f4c58a8044f53162a1193b2cd0a08e85323b2a01e7df8f513d6e1f240390227c3a01e3d4de8a3cbc9ee29a4e83311a64522cc2b617d9c6d1aec58604dc4ba198409b04d9fea02645df1e19bed026c09a1ae8ffa17747b72668a3a24045df1ae87b602685de3fa95cd1ecc23a98045df1ae85de1ed809a12e87b232f85f61988ee27c3a35e47291c63a0a26a2d796bd1aec13617787b602688b2159858634d824617d86361578d9e9918c2e1ae84c659346bb1eb86ba30b8c4611988da76b4b8b991890f32e851e3708b067fd47b312e87b224ba60122cc5de026813616685f618d9de91ecc5f624346bb218889230b8c465f245df1ed809a17786ba5b1857208ea60212e96551aec7b204d87ae09186ba1668f591aec7b2177977a1ed888602681361eb97e628e86b21ae8cbe081859a1478e663cb85ea77546bb2e28b6659545df1ec87b6026813622c85de32fa0b215486ba2218fd215c8d4e3d496b11aee1ba5a045df22c8d06177a2321ec87b6026813609887ae1ae8fd21598f5a087a1111aec55286e90e21ae96b13d4c6b23419fc68449042251a0a122cc7ae04d87b20918fd21598f5a3d48cbe02685de88c88b13d6c20a4284f530268fd216185de88c87b21ed8136098855243896421aec8863418a3a1ac89023d48f5a1ae9f0e7f0a5c23c9818e374873e28189460c050e31548d0648d923a5da9fc63e9a11228e903e057815a08c8f4a240a5161af8e053cbc58659546bb3d48f5a7f08f2e1ae8dd11ecc7b602687b23fe8fd25b18feb08e84ae98047b304d89da1ec8cbe1ed809a3fa8206166851e59584ba161a0e63a081622d28b5e7c797ce40c97f93fac1361ec8cbe177a2320268fd215988b3081851613482b636488b13f4c7b63fa80993d9c4ba87747b31ed809a04d87b23fe8fd28a3899a43847b3177a2321ed809a04d87b2438899a59584ba161890f980894a7be47b304d824602687b6292a28e1598586081a1627b59642464918e02e80e60389fc60ad8d92239899a28e903e411904a3d98f4a392890212b87b224351ff08e903544bcd3a88d50e385897e5437c1621e1a1913f4cfd23fec58615c95cd3f4e14293a8d5a7be8f7a12e912e79b9655026c1363f487b61778a4a0ada1625c7809a5cda2323418d92374903e35987821e1970e86e96723fe80028c98fa5026c5de04da1625c7899a48091fe3f487b6367a21e00088923fe96720268cbe3708bd657b8d0a1308b5e15ea175026c5de04d87b63f480023fe9672182a1625c782b61c7826257b823a3428a3a2668a4a87f857a40390127c38ec23d2830e14e853205880993fec892081920247f824616695ee7b584c22d780ba03980e22438e523fe8e753f4c5de48091fe1ed81365b8a1625c78fd21ac8a3a367a21e65980013f4c5de5b88136858971e1ed973688c8d928a990423c88fd257b50a3271a01a40b82a51edc7b636790a642885de4e0a21e4fa9342409c4be2d785863a04ed72c086d92e2c9ae7ee47b704d87b64fca1624f688e628e8b8a1818d067f1a54a3e9904e1e087860558ef24f2a3224fa934212fa181386c58617a84a28764b8b1ed813685893da28e82064fc939e1ac899a18182b63649fc686e903e4d98f4a166890232f851613488b317a8ed5217dfc61f1df6e90147b7177938118ec4a2860413b091859a0a941371778e1a093885e04da2d21ed813a18e87c615c8b8a8b3945651a94622728a3a29e88b2949945d1f1c63a367a2ce1f184c6839a602055816208e945e84594551f1d9ca51a8dba342a0aa8d7463b367a0ae43c90ee887413b1eda2d204d824e1c78d9e1eb8d421f1857218ea2ce51a946236e9daa33d81392f6ccf63388ac12e2c4c68b394691f1c71e1eb8bda1f194de1ac9daa17a9e191f1c5f60ad84ae83a823a18ee2ce18e47b78b4813609387b617d87c62e28d067f18fa641381623bc9026131a3f1409e25224d94a653794ce28e90252e2d4e653e8a3a1318b8a9504feb12ba1dd2e2c156058a6111f1e0ae52b949e34188e628e8fa6952815605887825268c3222e88451edc88626ba2d204d824e29282b62e290de4389fc6894903e410904624d89463d28f223fb90e653784c62d68c721ce87b61f18fe9439c9ae28e86b22408d4e1ce50e31c794e66d494fa28e84c62d6a53d437c88626b8bda53e94de3419fc6894a1de1ac8fa64108946065a30d2f6c4c62d68e812e2c13617d88861c7a2d209387ae2e29daa2f6858698f4bdb26b871e76c4b8b17d88ba29e9e422568c32212846a12b9dbd1f4cd068d141370938136524a2d25208a3a1f49476272a0ae29e948a22c947e1e1a2ce514a6728d747d3093a2d204d949236790e243aa21e52086b228e9966522413b5839f8e2e2413709390e64378d062f6947e1e18162218a2d25208a3a04d947682b948a301882699b8f3d04dca3a26688e6218878629286f21ac96e63cf8f423ca8f4a3c487d293c8232) (ReplayFast.packedGroup 6 0x76f9d16089809232fa3468f28a322698a723e38fee351858e2d79c7234184aa4f0583360ca6392d4c2168f64093745834a26980922d490162288a723e09f0e7f0a35e3669471405d2fa93792d52d4c092745834a2698b522288a723e08f8a3e39f0e3ce9fc23de8f223fb9e6232f8cfa77e8a328fc849e4168b5e81b8d5231b894a2508d062ff901652ba26a5355e6326988a229c8f827f0834a80c9dfa28ca3f22698a723e38fee1278dc64168bd68135dfb36694e5416e4225134b530d292fa9088a328fb92e9024dd162698226024a18679da40e3e08f8a7c38f7a7a38b523a8e33e5764b5374580928619e623388cfa16589a679d8f8a3c888a23de8b7a3e38fee3e68e523e18f4a3e09f0e089a40e745861a8f6a3f2127964a28ca16624081e607886ae2d49c9e0bc813260381c20999de677e84427214b531a5849e1eb8bd62fa8c7231a8b522ff86c23be8f0a3a8835e90582f20ac82ca0bf83fa055815e056849a37d83720e6905a7a5641760387f672c5e63745a03279d8f827c38226269a40e228a3da3719e629128db98fcc61a1c863db077a166592e33e5926187089a1868f6983233ea63a7eca3c9861c226861a3ca8fbccfa80c61870899e863e28f7a76fe1863515c9f28982da2024d47894934d024dd1632f80928f69e763e2a04622889a60868a2a12d9c9e15986768578dc63519dbd727c9a67458cbe8f688a279d8f8a8118f8e3fb821a28a9c9d8f6c226269a4fa60c952a98e8f8229a9e863b789ee8f282ae24493a9024ccbe024a033085891e1659f1e1475df73718a2a1fe82f1024c0920868a2a79d8f8e3fb8f8a81188a21658cbe2699c9f12d8dc62f58c72353a15e77d8d47077a4451c8c59619f40930899d168f2821a2888a2a7a18f863d28a321658cbe2698092214872207782e29168905024de863e2a0463e0859632f87ae02481de1c8c51e0bc814e3718bf60e1409333188e608989a6292a15e09ba0321638d460128f5e1c8809272786c18f2e2524f9635705383858c8e3228d563a73bf8fb18d5c8768d56327058a3258d9cbfe8d84e7712d8e758d8c4b692e41db07e81d98d1c5968f84b7b0338b798c9e3568c8c94620a62f3034874189ac79a229a3c9854c0ce06f610b2fc879a22b9eb23089fbe664a1d1492ce8e7c38f463e0a5a62084feb6298fea308a2f2492a57e4a64feb5d9a57e5f14ca38d18fea288a26a055a10a535912244784ca30c884e1c5a1d22fb8af2328610b0ad89a6089a32687b85ee8548a36905963e8c8a10a585856694861535e5a32230c975a213962a0338b661bba152856626b3fa8a220ad89a689a94c65358a362998f823e29f0e3c882fe251816a52b944e0348b661d0626b269822689a82fd3fadfbe3faa347214888e2269796531975a8d18156906634708982b60bf8e8a811a15a58a4feb36f8be67ef82b68d881568d1a35e8d9a3a653584ca30c861a29484967c683fa21382ca3fa63a7923a1ed8d9d69a51c8a36089a41657663630ada3468d782fe0c1822617ba48a51c63477efa327269a26b7c38f822999d1e28da2698c3c2260ad8cfa4f9983a17ba48a60c5c572fc88762698e8a3a39f0e876a0463d18e4a3e08bfe06e8a6612789e6329882271588c225194ae8569615020ca2220188c228a8a2202082f18a3c9a60ada21a058887653182260bf9f0e3e09d1e89ad00a5e962633788de62ff85ee876830627b8a02299a36e209621b21d8a362998f827c38f3a88650c707790c588dc9ee299621b1e181628d961ff1b3a57e0b88801876ce8e7c38f463e0a5a986fc79a22ba43d868cdba32f890224286ae077a21a200500b33e82168268dc628a9009864dd0e51360835a5a4de5ed5d0f2d784a972be62e51c5a0b6829cae0eb9d0d0e5cb5a34c40b700e839602d424325b8242820618b2d7a19d860e35e59d6177340894a2508d0a0c0966617b8df22ff8c468d89669850cd9e47891de887613b3679fbd845cc427ae60e7894972982ccb0240060ab36791fa47da21d828c0025bf44ab12a8e7580ac612182967d7e3c4166e65f771ac925d7a6df8e7dd9e9a36d60078018df11b9c5721629465020c80a02086e5809e642026548317a9481806cfe21974edf2258a713aecede3ae4917245a26280956230269621804cf823e29f0e3dea18a0c05fbb8f68eed7becd0686f5ebb32e9e963705e6f40389ea868560f2698ee23bb9fc2807960d76cce9e0d754970269495481ccfa4815daf12c9c8f128964d6fbc1567b15b532d784be31b59cb1039bad659cd9e84e57e71bc88561cf4f4f3d38e960bf57cf05588415dec9b615f8d0a8fb576b15f809a59956b30819c8d5a0c2267aa82fd590e2525c1560f947a2a53afc5fe08ea0e9333ccce3af8b6d526c5ea1964b4f2d3a001524c89a070548312c865d51fc1de939545f131865d514c4a212b84b24d153cb0ad98b948ec4c6058a541096c636096523780a8301471c8568e950e32698606341822697c952a)) (q (ReplayFast.packedGroup 6 0x81809204c814a0538eca2d6889602d908a421825a4e340b7166824608181da12d81ba0708c6e05580ba2ffa3760a9895e77fa56a48880b53b2cf827f08d9a3e28f223de8f5a16682460818eca5cf8bf242e8cbe37150bb22689a681b95f940ac2f27278a2a1ab8dc232f89013d6d20e4e34d473c88f7a271a3c1333cf8a3c889a62268cce5c895ea2d980d285287425c286ee86f4ccf34d8a561c7859a091820623b89c662782a61b5902a03c479f0dea6311c4c1663c1859a0918206076809226987127a18a722c688a2333a57e7b5972247d91fa03880e61e78039333e1625b74b1b858937d1c4c1663c1859a091820607680923e09fc23668cce35182f20b287123d680920598f063e09fc23668cce081824616682f228a81da35182b63e18f4a269937285896de9918c4628c8b1a71b96d91c4c59a0918d3677f8a5608181da42e89da1c49a3a0bc4d470818d464879222006a409333c59a0918206076814a0538d4634d9dfe42e89da7b598c233350bb4788259351cd465bb8f5b0399ed53b2cd3684e9dfe4848259351d6ee48792227b58ccf03880392c6ca2a17b8d3637c91e24778c423fa9eb9059cd4605987271c989e315c89a608e85fe3fca4051c9c9a63d6857217f8eca32b823a3fc86623428a4a9098a6a7a18a7227b89e27a28e8a3de8ec63c48d6214e87262b38b1a0ef8ccd059cd4605980922698f0642ea1629099e8629c88a24df55873548cbe4dbcdc22f5920942ee1625c89e863e09f0e8604f070248a5e0be8359351c2fa29780920d681668588d463c1936a17d93620ad948228c8fe13c1c16642e4e633988f0546acf9a3bc911f17d8ca1240ca3224050bb269a16212b90ba435c8a229c8f9a3bc8e7142ed6b617a82b617d8a3280650173bc9481351c0924d481660be8a5e0d6a16259b9e8628ca42259f8d9e3e38fee3e18f4a0ad967622891aa46b820626984b635182f23fa8dc22f58bf62fa8c6a0e5a0be2ff966237ca26a17b9c6e59a4feb3678cbe3388cf62409ff61ab9c9e2faa2b5351c0924d4816659d84b60be8a5e0d6a16259b8a32908967e3679e863e68e5222891aa46b852a04c82da052814e06e8d46058803a59a88fa8414e7317d9481351d6764d4966e22884b67a18f9a3e38e523fb81c206e8156058966a1e6871a7b1a3722d6966134ac8a221d96a5059c9a60598d2a08e857217f8ff2198a13a12b84a23514d2b059809229782fa0d689a6858a13a17d8d2a4db96ba7a182b63e09c6e7c396ae8e5830534acd2a7c8936134ac5f65838ca317a9df1059c1660248a5e0be835a08ea16284ea42a839416702482fa297835a858966e84e8a32908967d024c9a629782fa191834a0248c4e0598ca2341a4de39c8d2a4b8945a1848fa6366904a80784ca1868a720679db934acfea0248e72328a4de372834a269901643690d684282b61848d2939cd52e328ca5e0d286460be809231381662698ca274594c64be91224478bf27efa10a37180825358cbe04c887605882b629c9c560c182fe3e284ca17b894a3de8e7219f4e77294a105328c34a0249d1642e8e768a38ca139dcfea0248bf23719fbe0208da605283fa0b88cbe42e9d16269a21233e8e768b8885229c8f823e28f9a7c38f3a3de8e527a395853fae4860244e772fc8dc632f9fbe28a8a222848a1a1c788c21ff8a3e1ab887639d8fe9384ce12779563f8e582fd05ac79a05a5587089968a22680ce8e2a3fe8e596ad42edd16297834a19182fa0248c4e05989a64f090ba4308bf27efa10a371808228893d632f82e28c3885221987fe4ea86ae95f93e639dca3289d409339d80920d29d1653ea4de51aa3ee7c894dd39dca5e0d286460be80920599d160898e76820a25208993fa5b3a04a15f97827d897ee38780ca5964e7754b8e75549c79a229a1fd51fc89a0339f0539ddd1602493fa8fb97ee0899e863e2a0469894b7b058a3592d4c9a62d68ede2258f8a51f9eed12ac7f61fa883d024dd160d289a602484aa96c8a723e09f0e8d78b5293b945a28d9cad2d4c0922de834a74584aa024a5b22698a723e09fc277e8a32908834a74584aa024a5b22698a723e38fee86494c512ac22674584aa79d8f823e29f0e811a15a2d48e753a8ccfa8f84e778d78ea12deccfa8d14b5374584aa79d8f823e2a04616582268568f8e3fb8f9a3948f223de8f863ca9f0e22880922698e762de8b52549a3f2127964a28ca42258a96168d8a65a04f8bfe1e0878606e963e055958539dc5960899e763e2a0468568f8e3fb8f827c388a20249d162698cbe8d18e761278dc636e964a2f58bb631c8bfa353999285781de6d54e770248cbe8d19d1679d8f8218685960898f8a811a15a3e38fee7c3964a28c8e76147a64e90888a258a82b60bf81568d9849539dc22679d8f8a811a15a3e09f0e32fa3465928a323e38fee26981de8578d4e90888a239d962912ac2260249d1671c888a80984aa60c8f8171ce2524f044ab0899d162698a723e28f7a) (ReplayFast.packedGroup 6 0x58649e317da1621c58a3227887264d647173678716496925688749e30ad87d73f88ca118ec5e205989a63c1a1621f58a3629a8f9a3bca42217d8ca218e934d1f5c5f61f5960e7c887db4ec86ba58747d74f097a60ad8a323f886ba58a47cf7a18f8a3c88f863d2889a26989021cf873a065a6191edca322698902241873e1ce8cc60108b4d1e0c7b698a87cd1c5d68e278979d1c4c6ba57045e3024852a05989a629787123678f06081a1621788a3629a8f863e38f2a3fb87da0768d36091859a77f87d6828888a1c589da7b598c203880e600e9f2a7b4810e046811225984ce2f78782236884e2ffa3623338c651c5ca5e828888a2698a3629a8f863d28d422388aa21a891fa3bd91e260587152a8cd9e2e28d9e927a6451f5c59a34d824677fa16236787d6887890f27698c11f6c9a602481661c48f0608185e228d8a6a3e28f7a3e08f3a7c3a1623678a5e24382f20aca1762a8a0a22228ab232f8dc22f587da2698a6a3e38fee8668b5e83093512acc9a63518d512a8ca260ac8c4e1f58fa2483a21a47b490f02489a605987123c182061788a3629a8f827c38aa23e28f7a3ce8d9e14a8a5e04c890e8288b7e85d8d463588d521598cbe147851637080762aca2d623e84e1351cb5e1f64b7f22289a628d8a6a3e18f2a2809f11243cd9e8878dbe00b801294045e38588d9e47a91e65bd9e863e09f0e178a646927859a2434aa38d791ad1f6e35e56e47d728d8d9e82a8e6a850478304c8a362228bde1f6878228b98e664398ce1009f3662a4713024852a05989a63c1820685890be28d8a6a3e09fc23b290b647782461668b7e286a17e1c489da44ba1d233d8aa214747171ed9dee3539e491c4c13285890be28d89a629a8f827f087163e18f2a1c4887e7b286b232f87d62f58dc52dfe16242f8a36477859a09189a629a8f827f090b63b282062df90067b580e20399f292dfe16242f8a36477859a09181da2698a6a3e09fc242d8eca3e38fee081852a29790067b58d4601880e200e81122dfa0a22229d0d2dfc8f67f090b63b28b7e4a08bee84c52837f08d460e198da62183de6444b7f2df8b762b08be636f51df2698a6a3e09f0e9088e05435c07a89f50071c589a6401871142fd7067c896f542dcd9a488500728d8e6b0869ec9381e35e59f45e38d79665096c8724f14167178816602d809229782fa0968359310c9da883425b1668d360919dfe36786369918c3a311825a7da8c4228982da1378e061a898c220089da2374e072b08cf67ae425b1668d360919dfe0818a560bc814a053825a37dc8f240149eb1069d291c6c226162a601178e13a02dc9ea4778f0602d8166178871a4f993fa28c82b617d8fe2520471b16682061eb89a61c685f64e38df50e5c4c60e54df77a18f8a3de8f863d28f827c38a3209889a624289021a5805a0ad8f560c1894a08d82320568d5207a8ad23968e6a37d8f0e4ad8b5a1b0471b43597ed178c1663c180b6166820627a91de09889a62fc871a4f99e860ad85f63e08f867c38ed23d28f560c1823608c8e0632f8dc21458d8e13485e1381ca3242d90be24289021ab805a7ac81ea82493d51c6cbf20598f0602d859a08181da27a91de269871a7a18f823b485f63818cbe370851636384d20ad85e317a85e1381c9a605980b627a8f0647781da2fc871a7a18f863d285f63e09f0e28c826224289021a586ae0169eb20ad8f5671b830608d82324a0815a381558712b81b91c6d29e4a682b617d9c6e5f1879a22b8806052814e00e871a12b97ce95049eb4778f0602d8166561820616689ea4e3ccbe36e8dc61478a2a2fda3560bc49eb1818d06269921e29a9e8629c89ee27a8dd2410904a3de9f7e3568306161933e05588a2058889a4e3976d561c0b64778f060598bf21818d062698206166958632f8dc21478d8e2888dd2412a01e29c88527c787fd561c60634189a64878a6a7a18a7227b89ea2148dd2410904a3de9f7e356830616195861c7a2e1561d33e05581624e3a3925d7538f7b1962d487cf827f09fc547dc8a229c51df8588f0542ed372421c8765b6502b4df88765c24feb2d68c65202c80a203879a2374f5b22688664de4ecb366921d351cd9a57e4ccf2d7932d2c6cbf223087fd1c5cd9a5ca471336696ed02dc0922698f061c480b67a18a722268b1902dc7120598f0608180922698f823e18f8a3e39f0e7f08f4a3de8f223fb8d9a02d8cce2d68896351871642290862c6938e28c82f23678f591c5c8962d682b608189a61c58d36367958625289420c082fe1d085ee065a0051c5c8962d68c4e1c789a6297921e488972a28c82f22898a2a5618dbe36e9aae868894a2508bea3388ac223782fe1d087168dc4ccf02d8f827f08d9a3e18f4a3c1820602489a68588eca48381663c1859a09189a602482063e18f4a3e09fc236680b61c4a1623b28d3677f8cce28ca13a36782f24848f5b3faa1169914ecb5cf972a2fc902902dcf827f08d9a3e38fee3e68e521c481663c1859a))) (q (q (ReplayFast.packedGroup 6 0x88d505b3ce9f0e8c9502712ea45d3e8cb4e0318a5e0bea4360d64edb3a3a1da3d1892620a4ecb29b8a7227990252d3c0e23b28eda21da13a2d34edb41680e23b68fa274797c24289bbe5d84fa30388eca3e09f0e8d7a2ce5aa4edb3b28d9e41691e60d280e218285f659e8d369918bfe3b6a36e3e8507f03484a606f4ecb4168eca21d91bd3b2c0e2416834a44b82b65c597da3649fda3b28a323e097c2385907d46fc0e20d2912e46f91dd479c712477cf82351512f184912d46fdf0e4f2871244bc5f65d0505b29782fa41650e729782fa098905b0d69d1603149032648901154c9a61544ed3265a2410a7c9da0a74ecf26ba3cd3a9c87a8de4d9721b99a134ccd1e4d74b7f8d28ded2d8c6120ad816221d98ba3659249164c9a216449ff2508ddd164c89a0588ed1057e17e36e40c7031815e16489d627f8b6224694e67a18f827c3a35e80594712d8c0c6057859227f89d60ad82262468b6279d8f827c3a35e0bf81560589ec680596ad2d8d7ee7a18f827c382fe05581627b197d527fc9d686ea42236486124a08a323e08d4627f86ce805946127fc61679d904a3758bfe89a86ce5ef459305780c60be8a5e0d685922df8ea653e94ae3858f823e69f0e394a35e51c861a169891a5398a3219f80fa416849e0348b6207089fe34c4ea705782fa297835a03185922df822626a8a723e08f8a3e69f0e8118e5297f85ee3a9827a09b8566077867e12781c204ca17e09f4ea703380ca5854b7f228889a5e0459386ea4224a08a323e08e162df949e51589c21644b7f4a08f82385a42228ca1ba0899e7684496865db8d0216989c288e46cf1b39c4527fc44a67d459333aa065057c0c60be8a5e0d685923e09e8627f88c2617815e9338b7e24b892a26aa1125394b7f7a18a7221d8a3e86e929a84297c528fd1be842969d27fc5923e08e167a180c6246977248b92321848d46842975d164c0c60be8a5e0d69f0e4a082b627f822658f859127fe35e9159471164e35e0ad822697f82fe17b81625ab84ca169867d078c95a8ba415f27088c22e186ce95f87721da80aa019415b1698ea5031ca5e03889fe0318f827a192924a597f253886122df8d4684297c1031c9fe0be8a5e0d686460389f0e28f80c644b9bee43940c77c38a5e94391e62df889a3e28f9a3e3a0463948fee4a090e68d794fe4af92c660097f2056815e08980ce51f80c609b81e237e8ece16484c22d880fa2e681c231c844a67a4a3f7c380e228f88c2629928244b92c28424a3f7ef8bf237180820528da60fe80e2479889a28f88ae44b49ff038920e4778f8238591ee549912e3a5904e4ad94fe53494f6184816221d8c0627f52b726a9e7629c88765f451ef5df9e7652a512f44b91ed477df0e0be8a5e0d680e28fb91dd4a0c2b67f09f0e36498d5483cbf28d051ef5f6a33e53451e75e1a33e52a50e70ad83060bf861243951df8d7946e8cf96d144bc1620ad98ba0bf90e708994fd42fd81e14750b76aba0bd1e3c23a1e3507f4289761351c16221d8d4629c89ee27989260c1a2f679f502724b8f05401c20a8534fa37a19bbe3d3d72642896e93cbc9ee29b4f070588f4e2094edb05898a23b6425b29b9e860964edb05888763518a6e17b8f8237c9f0e3ce8bfe8c84de737985ee0588876898892e249a2fa280a5293b4c6f24924ecb1819f913a0c8761c44e6b0c1830a281893d385c89a6ef4d4721d8a6e1c48f81333c70e1da4c6710e9a5d2e2d33e03396052dfde8629c97ea22893e12d3d7d222893d12acd34a033961127fcdd63768a06252894294a47db15a86611f5cdda2508ed91f3dec611ca2691edc79a57247170328715185e01e7dfa56e27ba1ed0abc9aa0898616345a47a54a89ee0ab478f34582ad1e2e3ba41240c703181e609b471715d82791c4cf3a7c381621a7c30a0c18946895463b0898309178c8a27f48a710dad52a08989a6341a46a3cb4237260855d08cc20e0bc41671288661038c63a36785e2024852a0598a5e0be835a08182322768236076824616698c21e79ed688780e20399f2a00e8112133945217a98c508dcd9e08d872641f9082887936a409932908dc5f60ad823628d87d508dc5f60ada1621c58a323f887261c4423336789a61f68a3629a8f823e18f8a7c38ed23ca8f4a3c882b617d8f56251823608c8ab21f38b4e0da8b7e1618b66804436b21f8a3626986b27b2878233089fe1a7878a1e3836a1ed4b7f858933d2d3c206166879e367908e88793a240993311f3c9a628d8a6a3e09f0e17d82b60c18f562518f9a3bc86ba71b8b4e1f3a1623678e8258b4b4f3678e825804ab326987da28d8a6a3e09f0e3d5894a2518f8a3c88f863d287268588d9e3858ab24d8907e420935688790e680f93692acc7da2698a3646a8a692a8cf9a278cef232847cf1ac87cd1f6e1620818d9e17d89e2166879e0ad87da4ec909228ca21e3f894824ee47db85889a62a88a325d2889a29c8f9a3bc87d92a8c2b62699c6e3678fe21ae8e82) (ReplayFast.packedGroup 6 0x4df83360d493164f680b672e93e1211c08242688464f1879a4f98b8a17e93da5ab83324c580b6492a1ba4f888664d891be4e656af1e693e617a8d924ba96ae4d896bb15b82015abc79a4f980822e285ea17e86460d68632783568b7dba1b1020cbf20208dc5384cd061629f99020cbf2020814a5a282ea7ef8bce3848cee4f84e1308185064ba8e12163933d5aade2e726969f1059d615a2ca2a7ef40832fc808236f549f301863251593c5492d24a4a08f8130de24a4c5479b1e68807745937d1e6c79a367909e42688064f8881f8d48db9201c79a31193c630b93de2ff881e4c5869a20193d91a6c33a1a6481f1e68c2e4f78c464f18a4220793da7ad9fea8b3939a4ba93621bc8b5a08b85fe815977a40389fa7a9481f1e68c2e4f78c464f18bfe201c8722079b524cf479b367909a427879a2fa8dbd1e6cd9e6ab818382f9ed905dc2c23678e761e6896623e88f620f884230d818205d8bf600e814e2014b8b0ce834e0d493164df949e4ba82263d58e8a8118f522e293e1527c35217a937d2e2e0ae4e689b2427909a2738cee805a1264d8856608b8b8a09e46870d49f962a1895e31e8c967b693e61a1861a189936240be1ba4c5491740b891533cccf22bb8d793b2c85a9658eca3e0543f1a5a41137bcd1e37b4cd32b88cd13eacfaa2e2cb8a03580ca4e64fab50f949d334c8fe1b18faa3344ccb23f86c63ea8cc907bccae07281ed150c96215080ad59adb826729bdd598ce9a6f385c21759b99596dbda1039ba93a6c5c21729b9d02bc0b20e880ae262435f3a6835d592d6e221b970d58fc01a00280f158bc01a00280e9580da8a6a5844a1079a4d57ade7a027a24a062475b35c875a2e64ae72b980560d755cb0028385149cad60d743931498391570e49e907552715ba4f5539c9b28275473033a2d9518c62694b462f18b87e1515c25606194530b0832d4f5c632892538f3248b994dbcd9e0498de107ac1ca07a535f67d8732786535b00c8016054535700b8012054535327589ce2384e7f0178efe2f786c11e8c7a22134a8b223813e24984d797181b90e4ceb239f83922a284d5298c9a62d68a627de8d514cac33e08f8d1e80e468b1898689074c2e207452c7022803e06380dd318caca2c787363188b6d4b0cad23e592bf1b092b73bf8ead319caea76c44271098c654a4c12690b474324b89461d0526f0b0a4412f3cbce0fe522f2969895487d21e47bc9a629c512f3ce9fc228046e326d858a35646d762789c6082834a1b885ae5ac82ea1b582a241fca2a0b18241416c2c296ba32a0c7502b30aa381401c9de35f4ff702980f510adc5271f83be70443270b08325109cff6401842610a9ad5401cff66a9843e6e14ff7110844610b9a9d319cff63199a521129b85319c4363194ff77189a6a10c9c953d3cd1614e4f2f85f8dbd249ca362238a6d207cfe63fd8f3a8078a6e29c89e6249881d3b2ca4228da3b524cc89a854481b24c881a3c54a0320a8826250a2dd27dc9f637490424128f127df89fa0c349f728189f67c2830d20bc33a8c7430b21d905a3e08f2e3b243070c28306251894a2808a0620ba0a63774edb21d8e823b68e6b3e0912d381c3527e54b4f0ce9e8128fc03e2b287ca240c7321b048af17d82b6269a5e287b871a7c381ae7bf480b0ad85f60c142ff1818e69031c0e20bf880a03188ae0d28e167a1890286e900659b96de0918d2616a8489240d6ee428972922bc34a3859e863d3480b0bf8b4e2028d9e311a37d211d8b2842480b3e09f0e28f8b4e277834a3e38fee3e68e523e28f223e18f4a0bf8a522979282381824634985aa12296ee22688465cf90065ca88ae32fa166240a1aa07786ae2d282a612d920a02e81c22f5880922bc34a268889a2778d822d2902a286898a1bba2f257e484712296ee1e688ae30c8846055907e57e448b7b1a26a122848e157502b2d288a24db480b04c88092d3ca3e0d28f827c382fe038a35e59e8b4e3e8cc4695a4b4f03892825d04a3f3e09f0e0bf90e60388a5e0be835a031a35e28f946e34da43128fcd1e90c42ff2d38fa20bf8876228902a7a1926e40a9e862d38fa20bf887622688a240192725f197be5d7a1ba2e1a1aa28f51bf2e1a1a940ac2fe2d38fa221d889a22891aa0d296da5c490a22e1902a7ec89de7c3a35e59a85aa8e191ed0bfc2fe46f922d49bd00649c926e4a497bd48bc5f629c892e3d59f0e3b88ca146fd1aa0bfd1be0bf8fa20d28b4e4ad8f82747922d4addf0e8d7966a18da12d4a4dfee659520f17d91e546fd1e62d382fe17ba12d0bfcfa20d28b4e0bf91be4839d1e49290065f1524b0ad8d9286b8a7148bd0065c2520f3e8834a0bf91be3e08f9a3bc8ca247bd2825c651df277a13539adfc27c38e6946fc61217d97190bfcfa20d28b4e0bf9d1e46f42ff0588b4e3e889de0d28f823e69f0e1c48e520ada35e4f285f60bf967e0878d2616a95fa41f96ee7f2973e13081be02e9d4146fcd4618485f6246972944bc30a0c1892e)) (q (ReplayFast.packedGroup 6 0x4279c1a0f29a09427c37e0f89a09426c3327b7438f0e38f762da507f18182264374ddb3418dd940bc0e2026500f74c9221370df1a2ef9f4e0fe4d832d7a1c9320dcba35e868e2f5a4ad207c34a2074c3b15c82010c8c2c20c84bc312b90ad270c09a5ce497b4c1809a4dd48332959845047c11e0b081891eacbc220c87a9211cb922e38d267d242432708241207c24616ba06a82596b2257a6650a8dde672683aa742429b032899e7aaa5fd039c9da0a682a20bd82ea039897a41f480708196b2603850d084c2127b49fa91f1c00e138461f18784e11c1de363539e291bdc6f221b816294a46873208d81049cd9e0b08a5a0ce8a82254895e2588de20499edd19ec0b6201427f1898705020c27e4f680b64df80827e893e1020c27e4f680b64df835209f93da020898e7e5408309f80824ec867a026931519ec27e4f680b64df9f664e683564ba862e7f793e64d88d92183a1b215f90427be8f7a2d69e8e4f78cbe1a18dc5074c20e18981d109fc0b64df827e4f987e209f93e602d862a4df448b0b082ea96b83bf08381d109fc3be4f7827e4d8a1b2412a01e40b80b64df833602093b296489a626a93e230d92e90efc27e4d8a1b24108ec63de8d161838a5e02d937e19e856616b85b24cf92ea4f894e2867822e122853a4c583ca0ec83be18983361329c5a671832601a9e7919ec0b64df84ca09f936240b86260cd8679122d00e908427f09f824602d937e165834a08196b2825a06a8eb89da186a66109fd2ea02d937e02088464ec8f82990425b8858c7e7b640b7096827e12280b64f9448b427909a367848a4f8881e8df448b1bd848a4f78d9e0969362527827e4f689a629a8f863e28f2a3dea0461c9a1f24c58cbe18f8df231193c602082c289288724ec8dc24ba87862f590c654946f7096936209f93da34793e21c99316096936234793e215c848a4f7827e4f6949e2698a6a3e28f7a87c8cbe340a03e4e6897e2578d9e427909a18f8dea3db8c4630e8dc642d88da1bd448b367825a4d8949e09f93da427909a7fc8d1e88593e22698a6a3e28f7a8a8a1f1096c25a8b393e5096c25a3e085fa527827e4a087c64c5425b527827e4f68a6e29a89a626a89a24f892ea4e68d2616a82467f293de096888a12293b1527c27e4f6900f28d900d3fcdfba1974a7f367a37e8a08ff234789ce8d48c3a36d9c322fe427f29f9316297827e4f9a1ba4d880824ec809a3fa93e109fcd9e29f931629780824ec809a09f93e1515c8ba8a0500f02093b129fca7e403939929fd1be4f894564f7833a88189ca8ea93b229f93c62148a824f99fc630190464dbcfee855500f02091be4f8a07e4d8833a51593de15c8d0a823900e7f09fc64f982c22938a82254895e258936e7b7545746f93e20cea31e4e689ae0b0a07e4d88d0a29380827e5a4e24ec8952257896227493c62158b4e7b792ea29086f21e185ee055936e08b88224f98f423d18f12411a26d46fc9ce40550bf36496b9405c33a7e54ff33678d1e87d9fee36d4d837e28daa8df4d7f18fa249348c9d229f4c3708f820616d9fe52c4d12e3e047c74f681b64f88d9202080b64ec87c64f7888a29b8d7e3e047c7427909a1e6c59e81d41b7269a2727f140b74f680824ec8a364d880b64ba89aa5718a6902dd36202d833240b40b702093b228da42206d9315020c79a4f980824f780b64df84b21f193e22c492ea162a1dd2c4c79a4f987c64f88d0602093de02d937e12c8c36348834e274a20629f939a21488aa2d693c63018b1231b4c3717b860630d4d2302d879a02087c64f993de4df93e24f685fa58394812c4cb123f947c702d937e34892ea360936215b879a4f9860202087c64f74d833488d823fac9ce8054d834ba80824f780b64df84b21e693e64f689aa360931618182263fc8662160933d360c0b61e693e602093de4df8d9217e94823b88d7f7f0949e3754d5318c94551f1c7c686c4d2333b85b6277879a4f980824f780b64df8d223708d8e28a85fa3548d823408dd2405904d354c20642f82f1348c9de427909a2fd82411edca5a0b0a339090cdba35e8d7e2cba1d102dd09e42680b609087b64f885ba4018dc63468d227a547b709080824f7879a4f980b60d593da0d2909e4268d06081a5620ba82f64c58a2a0b282c60538d9a370803a41090462f5829e3de8fee4e6a08a22585663fa829a2ff8c0602787b64f14a63189a249090c0b60d29a1632f80b60d593da0d280824f7879a4f9909e426814e3548a1628a82c20b182de7b482424c5829e184939a298983e4f84d5302d834a7eb4b8b36f8bce5aa4a632698d062d68a6279b8d5102dd2ea2e2879a4f9860e18480b52e2c79a4f98b8a4f889b636488468a98e6e4129f7e8cf9316891a5624d881de09cc22e15f82712e2c0824f7879a4f99fa24f689aa2e2939a36488463e08a7221c93c689a9ec62ff8dd6412861606193152e2c0824f7879a4f98ede3e088477f0928286c80b74c5a2464d840831e68bf20208846) (ReplayFast.packedGroup 5 0x51a858a18a96be1ed95360b08a5a0cb82ce258821e25b8982094a58e38781de02e82f21ea81120538141435c0e659d8fc25b290e651a858a87796cd1eacd9e37c8a2e04490d61ea876d4cfd47e24c821e8c1531746a8f9a394862a5af90e651a87b654d82c28c2a29a04c96864bac0ce52451ab18a96be7a18e165ada29a5a150e71ed81ce54d417734a81765a550a308f909a11aa24930dc33230d4fc324696b64288f9a3bc8fc1437ccee90750a318a9e865af50374da80e612b96753f0d36a33b80e659d8dba36796ce393c5fa32847b739396b61ed96ce367a0991edc62a5af8e4e5ada16251a80e659d90e21ed96c9393c62a30096bd378e16251a4c03039936a59d89c746a9e851edc62a5af86d72469f225ad462b18a9fea51a462b18a8cee5b280e659d858a30089c654d82c283198421ed86d65b347b736781261ed8dbd271c62a33b96ca32f80e659d91ce47489c5300c62a33b96ca32f80e659d91ce474833a54d89c77c996ce36795c23784917089858a40d462b814a41e5b380e659d85fa18a946a1b5833a4da95360ad822612b85ea48d46d78b496b618a946a26780e659d91ce47482ee0ba9eea01c81fa5b29fc6162904a7f09f7e8cf95368e69ede0879fb518ac34e7eb448b811a6850a7ca6a7d68f99084c2261608299082ce4e3bb40e74da820a54d80e651a829e5b3a33e3a2a046039946a08496be7e896ca0829536089a635084c29e5b3821217b820a54d80e651a82260ada33e8948e8a7c396ca3c8a0463e09e725a5862a5a186ce12296b634a983918ac9aa22680ce747a2b25ad448b89a848e7b1429f18a821308487e25b342130829536039946a089864608483525af80e243996ca5a58a3679c888e3e6829e394867e12795d204f8c010a7c56663490dd084c20a54d86126f8420b189833647391d212240e71b5969603996be4ba8fc254d40e708296b61b5969603996861ac8a5e238936a223834a6f9a3b204f9a41039c20647391d20d285ae039420b1b596964da834a47391d208289c65749e9254d92ea297888e245829e08449174da96862388916034995d1b5d1ce47493161b5933e5af46d74288a4e1b5533f4c5820a7a4953642896864da91ce47489a22268a723e092825b38a561b553175ad8a6254d83565af9e863e0928274596cd4bad6be7e8809a5b250df57485a657c50c727587791d3c98a1d382a942dc37a0dc854d240cad2240497325c895a2608966944874e2e4509f))))) (q (q (ReplayFast.packedGroup 3 0x28d8a6e3e09fc25a5936a0b0814234089863648dd217b832e05590362a241bb4da889a2238d2a5a1a4be5a541775b38d4205d80e6487967505dc17634a936905dc8520b0814205d9696223936905dc97e25aa25e39d8b3a3688d3d050c0e659d936a12b80e659d8fc25b290e651a858a18a96be26987b654d82c246a8f823e18f8a3e68f3a3d2a0463bc8e5219885ee4c596b628c933e5a190d63678df22ff8142055817606e81be04c80ba0bc81de601a4e624189462d286ae20a877220d96a505dc7b654d862a5af91ce47488522238175050cd9e5ad80e659d8fc25b290e6) (ReplayFast.packedGroup 2 0x39967606e8c024388de25ad41bb06e81565af814225f936a05896a67b89696340809a5b29ee6931946906ec1423408fa505dc14226191ce47482c205d96be0ce9ede0ba820e07ea39905dd6ce0508d02039967605d96ca06e825217e8d92374904a8079e866ef96b61b39685094d696)) (ReplayFast.packedGroup 0 0x1775b3817654d81ba09486d65b24253)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,8459658733853248),(25,21648183942),(32,55617552),(33,28507736741),(36,13284499833375),(38,16265550367),(43,4439649723683007655),(44,52260007),(45,28476211728),(49,4582881094558301713),(56,21640823327),(57,16518626205750),(62,52506761),(63,34288808607),(68,17209720642187),(71,27689557638),(73,34284607647),(77,11263474170614289),(78,14868009003144),(80,16937251299382),(86,33470901936),(87,64039052),(89,21998972989481),(90,32400841417),(93,17487007113270),(94,31998184587),(96,8988401584932002),(109,8743639365697),(115,81561),(116,6839052829272717),(118,93843),(120,33481133752),(122,18973426985476),(123,4123454769736196),(125,6836921314907270),(127,7507624615810182),(128,4476807771353143),(130,164625),(132,1533515123610366481),(134,128117),(140,40441989),(141,8669056259419814),(144,4494185912330711202),(146,25543392915),(147,7929694120066585),(150,8988608137093794),(154,19248976242696),(156,9859951067148820),(159,32397148319),(166,785105488986746661905),(167,1750639673706313745),(168,12666706884649),(171,8740407098905),(180,3501489495608204420),(191,28398206598670),(192,19662099985430),(193,5156593958729039374),(194,7572182285841),(195,10066995192540174),(199,11016497343630),(200,34273575071),(201,25543392910),(202,13078217174158),(203,13078081645710),(208,59063961),(213,59081369),(215,2003119425784651268),(218,4476743347355161),(224,61429389),(225,59853444),(227,1108825958437523312134),(228,7009610039469810697),(229,1118067450081341374993),(231,300148345282963164646997562500),(232,30917873286),(238,8174891275718697),(239,6838846670842509),(254,61429386),(265,31721605260),(266,2143143165754999853604),(290,19318913396784),(298,8390194910039181),(309,12425587352411148),(310,66974367),(312,32528492178),(314,114353),(329,20080190573060),(330,223),(333,10915271776421398),(336,4439649722871139991),(339,13081444705446),(340,15421669438041),(344,8531211577296034),(356,10104591201091089),(374,34288796834),(375,11757019469455886),(376,22074144108561),(377,30249676976),(389,29493690908185),(391,8527906587098770),(392,34288796343),(395,66945695),(398,19662099984910),(402,29980454977),(411,25954185788),(414,34281138192),(417,4602449121289536674),(418,13287601291423),(422,66962079),(423,6026877340761996814),(430,11267322865537553),(432,11406618723912196),(433,5840788570236004868),(434,22280833894933),(436,24204447889425),(438,15696548434117),(439,14595962014368),(440,13237654830219801),(441,4041639283470139961),(442,31865277069),(445,1015996634260212034577),(446,17074703671945),(449,16798722586681),(452,14536653850295825),(453,5047131592479484945),(454,8323793436185),(456,25953922736),(457,8328092872223),(464,11547631627283976),(465,2292090394560708118),(467,595893866128010996590129814),(468,16868546287787),(470,16524004139705),(476,15970888681608),(479,2347068377903649103002),(480,823639691036254808497755204),(482,51430864976),(483,4476807367376410),(486,17143547129506),(487,48318100),(488,16386830994574),(489,12668854413458),(492,4474296623135),(497,32528492165),(499,27836912305),(500,8743634615825),(501,3529349403376032456254),(502,11263474170355753),(503,62215818),(504,66945726),(505,4511425016630686861),(513,16862224147609),(514,38403325454),(518,3848347807923899764250),(519,25953922713),(520,11757088458443790),(521,11759150178276366),(522,11759150178274318),(523,32405557919),(524,8986886527348377),(526,27425315460),(527,16383207118022),(528,14321487285390),(529,1135521152922279992716950),(530,16383207115918),(531,16383071587470),(535,4476745495641144),(555,4263983544283665),(556,3418942026825233),(557,24202298039885),(570,19257708261896),(576,11406962320478724),(577,11969020535539732),(578,11970670340647444),(579,17550495542937),(580,32805067465),(581,4476739048717849),(582,127701),(583,32805062804),(585,47270107665),(588,4903334301642531342),(590,32397148223),(591,26267917777943),(595,558200063828146558086152),(597,114241),(604,16524007018121),(606,3681703569318248464),(624,2291726483891187646495),(625,6677214805521),(632,58133347345),(634,12117460934669),(637,600830597679297133816846),(639,13449173914914366),(640,6893260553058295310),(642,7786519121491432474),(655,11407241090701833),(664,50675353),(665,24202299093072),(666,47270115416),(667,47270115408),(668,47270113360),(669,7931148401453197),(670,59093200),(671,8989156284925090),(672,34284613792),(673,59089056),(675,7011619336587609122),(677,53549703),(680,47395929105),(681,16524544690380),(682,17075108172516),(684,8739484290003465),(697,20081801185813),(700,119525),(706,26881104521),(708,12428825505865230),(710,16588961583812),(713,32397160608),(719,4006810749037784198),(720,1894047872303763972),(723,30248877718),(724,3841331969881567257),(728,2291247828820573713),(732,4494186878171710626),(734,3085762854474521263633),(735,8988397954235534),(736,17138178420898),(738,31718446140),(742,33349030600),(743,8742243837465118),(747,1681505132091699915806),(752,16518876267057),(753,16383207117454),(754,4185825808144715817),(755,65885834),(756,14183645927050),(758,16867739141282),(768,4329866907618667551),(776,16592452820682),(777,29976777892),(781,65355417),(782,4476815288858679),(783,166693),(784,8669814459806358),(792,6489025786398395913),(793,27016025885188),(800,3398695093065805259344),(808,42966744081),(810,16592591494832),(814,33618519735),(818,1108916346948230064644),(819,8178677569393348),(820,4230174511213060),(828,33482459832),(831,60141781),(840,30253596825),(844,34290918081),(849,12391575383981585),(852,54357663),(853,25854794059832),(855,6781620129186754616),(857,7516303142908367898),(862,33484296376),(863,66928281),(864,6633563740597932561),(865,17144228180121),(866,32140284616),(869,2649236575264828042257),(870,51304526367),(880,17211737089195),(883,26267917806702),(884,26267917806654),(885,26267917802558),(886,26267917540414),(887,13449173917031486),(889,2356472131953054465553),(890,34291178686),(891,34290916542),(893,33612727962),(894,7081983121665035268),(895,7154040715702963204),(896,203559),(897,59093185),(898,5316572067735800836),(899,221977),(900,2292129427896170521),(901,47270105617),(902,26335817006121),(905,137993),(906,203529),(907,207625),(910,201485),(912,199439),(914,217873),(915,42982998545),(916,221969),(917,15420841304653),(919,3681987659807623176),(920,166677),(921,27432946341),(922,7432001592866913806),(924,42979328543),(926,219929),(927,7083641952136104485),(928,14537822081400337),(932,10102389892739120),(933,221983),(934,13079559567923),(935,201509),(936,55941304),(937,1740913511460808882135561),(938,9859947972275208),(940,199463),(941,16257400345),(942,188199),(943,2290839871045146),(944,211767),(945,215863),(946,2201175560589974042),(947,267108233976430437095954760897094),(948,23376050819604),(949,16315023724741),(950,1985002157303931406),(951,24204447887433),(956,222017),(957,17074703667395),(959,201541),(960,203589),(961,1016014860589587770385),(962,207685),(963,208709),(964,7588219999861902358),(965,7516303143849202714),(967,13764335571590),(968,215881),(969,217929),(970,213837),(971,61941900),(972,14501465305652232),(973,1043901149694201445905),(974,211791),(977,217935),(978,213845),(979,5588936221332884502),(980,8323796581913),(981,38403325462),(982,7261187830223424),(983,7444104811786046486),(984,7444245549811274778),(985,4476739050820113),(986,12531010440324),(987,8989225404431522),(988,199535),(989,185127),(990,215929),(991,201581),(996,8989158429770905),(997,39487557129),(999,6767926818665001),(1000,66952887),(1002,14595412502537),(1005,203625),(1007,8282786366043278),(1010,8743639365687),(1012,1117615574777223197204),(1015,8743639365663),(1016,11300861594058266),(1018,65389239),(1019,217969),(1020,1750639673706313776),(1021,13766349623940),(1022,7893822558208569),(1023,15283954463882),(1024,15696548432516),(1025,17144231325849),(1026,109260),(1027,4492459396132568128),(1029,59093151),(1030,4439367835568378503),(1033,4902736169602916878),(1034,34290918095),(1035,21640813087),(1036,8495405637407428),(1038,105399300703017951442242114054),(1046,7190896281726084),(1055,1172794100178552107537),(1057,1903624281370101055505),(1062,21380803726),(1063,2143575159334315774473),(1064,46481049),(1069,25549696675),(1070,3718016174550978624),(1071,8736113454617),(1073,8776879538801800),(1079,130809),(1088,7893821484461105),(1095,42966728209),(1098,27964036176),(1099,14539887831195150),(1125,8425382912039089),(1127,189281),(1135,65389215),(1137,22967089928777),(1143,17143547118745),(1145,3418392270224913),(1147,47276409424),(1149,24204447887377),(1151,2292090394023583775),(1153,59091604),(1154,12955628752379921),(1155,3418392271011345),(1159,8743639359553),(1163,65635999),(1165,1173121463805031446),(1166,7775921126929),(1170,8740413668383),(1172,8777497744032337),(1179,55918751),(1184,108330527),(1188,1182874106877147323383450),(1197,166695),(1199,10386271933336068),(1200,1894190812847936004),(1201,9293627406424585),(1210,4903334301642531340),(1226,17556937457305),(1236,17143418954444),(1237,53560973),(1238,53577357),(1239,13487298613820),(1243,14961138223585857),(1251,17074301014193),(1266,19670836723217),(1269,48053913),(1281,8671741968487078),(1290,12527377613369),(1295,539329297475363698656260),(1300,25543126158),(1301,33483506383),(1303,11266773109733393),(1304,14250877730458),(1308,7047889954288145),(1312,42979328574),(1317,1885176131572788641304),(1318,42966744120),(1330,10068163423646225),(1334,4476744293707807),(1336,8741145934869076),(1337,9856648229432337),(1353,9857680237408788),(1354,8465531026969),(1355,17077386777),(1359,14937676148390),(1377,9575655494917132),(1378,24266304926734),(1391,4584398230452530326),(1394,59853451),(1402,7261056580260484),(1408,16240656586788),(1416,7895334386683935),(1419,39917193),(1423,52500105),(1424,2346418198381762461206),(1426,2069753352429886537745),(1430,16240655521829),(1432,25546014771),(1434,44648608),(1440,1587239527471389704),(1442,84213303),(1447,22845618213),(1448,34276146236),(1450,31720032316),(1452,50672268),(1454,4476807771352601),(1465,11757019470249489),(1498,965136932820927163678233),(1528,15420046226005),(1529,5911824375046506504),(1537,9859947972275220),(1539,64309901),(1540,4583130353959238725),(1541,3826243522003241536),(1542,59853453),(1543,61164173),(1545,7857129171729937),(1546,66974361),(1550,1750392832935080982),(1554,17140997254809),(1557,65367705),(1559,17143550808771),(1563,1173570163732242538558),(1564,17555867672259),(1568,10106235355671569),(1570,16524542583437),(1571,3806589404092940),(1574,66946719),(1575,55937177),(1577,32401103555),(1580,32400841411),(1584,17552508808857),(1586,31720020005),(1591,8989156282303138),(1592,16792291459725),(1596,14316511238224),(1601,11770662554756),(1602,15969947562632),(1605,4476030499710358112),(1606,4295601049061874729),(1608,4474621125498032664),(1628,120987),(1631,1126065607756308750810641),(1633,16248049867459),(1636,117445),(1638,65880212),(1677,5992634760854028),(1682,43073676),(1685,16524545464485),(1688,55936665),(1695,23666968716),(1696,16524537583269),(1699,33468268697),(1704,16800081341604),(1707,65653453),(1710,6697697934343224),(1715,22860077116),(1738,8315216172996622),(1745,15421668110873),(1748,6633563740597944873),(1754,46221452),(1788,24202299088457),(1801,8952249893568543),(1803,15965778661437),(1804,17144229513944),(1806,44648588),(1807,32405557913),(1809,65383108),(1811,1959034955528779376716),(1819,1750498317331870737),(1826,130796),(1827,8459657521693233),(1831,16245362606747),(1832,1804118820294498826),(1838,127724),(1844,59064473),(1845,5318195439232651304),(1856,1034912775658805415430),(1861,130753),(1863,47270111824),(1865,8668643136982166),(1867,32926676108),(1868,17556937978518),(1869,15959188607548),(1877,8458418553901073),(1879,59091652),(1881,33348770537),(1883,23666968618),(1890,22832761357),(1894,14177456167558),(1895,20218434833926),(1898,28507738309),(1899,16522764386865),(1900,27020186634756),(1901,56732355),(1905,20218434833935),(1907,33349030595),(1908,6489131755068493864),(1917,17281391626900),(1921,6489096157701104168),(1922,8329029759496),(1941,8177084245778505),(1942,17539721346585),(1946,8952248126176799),(1949,24204447855121),(1951,6019629290723229201),(1953,92324437),(1954,19662508932634),(1955,25854794034713),(1958,8989228100866760),(1959,12885191691639851),(1960,11759150178277958),(1962,10103969626205192),(1963,2182033468607962120),(1965,59087561),(1967,32400839327),(1968,13237654827074073),(1971,7084724688596104),(1974,66972910),(1975,21516594318),(1977,65389209),(1978,65389216),(1980,34288812751),(1981,193345),(1984,20218434833929),(1987,211743),(1989,10351220562611727),(1990,104107),(1991,101029),(1992,17071122975),(1995,13483945434059320),(1996,16524543891627),(1997,62215821),(1998,16318115456154),(1999,4511953607518925965),(2000,17074301002407),(2001,8705408049162376),(2004,16524545479372),(2005,17074704732876),(2007,66940575),(2009,59085472),(2011,196417),(2012,164639),(2013,4042416291235271237),(2015,219935),(2016,8777776389260450),(2017,1173121463805031438),(2019,11703814486053),(2021,59093152),(2023,16524007542949),(2024,65389249),(2025,55465242143),(2027,42022041),(2029,7427572280066060822),(2032,211839),(2033,51304526401),(2034,17144230548152),(2035,9856648229432328),(2037,3418733988575288),(2039,25952075935),(2040,34284602015),(2042,115353),(2045,8988677133927586),(2046,17144228196409),(2047,17144223945273),(2048,276136600307031751799606276),(2050,66972831),(2051,38403325465),(2053,65384631),(2055,220001),(2056,32805857988),(2058,8950049094532639),(2059,30254925972),(2061,14595412521561),(2064,8777913827689634),(2065,215833),(2068,125083),(2069,25854790888985),(2070,64086763),(2071,5047132827281795089),(2072,32405565645),(2073,17143955554999),(2074,29039083673),(2076,125171),(2077,17143547130018),(2078,25952349856),(2079,59076255),(2081,16524007018663),(2082,6777679272678298168),(2083,13237654829437496),(2085,50672264),(2086,128213),(2091,63292105),(2092,16315023723140),(2093,16868546303180),(2094,33483489982),(2095,8989020060222626),(2097,32931922074),(2098,4602061611485199522),(2099,66968766),(2100,27417449609),(2101,6128983214411520585),(2102,17479216169535),(2103,26328300025904),(2104,4476745495640081),(2106,1173121188927124502),(2107,8743630960696),(2108,59076249),(2109,110805),(2110,66945719),(2111,25953922720),(2112,4476739046882841),(2115,8330640375321),(2116,17076600342),(2118,4474833747481),(2119,16593392079502),(2120,16798202291362),(2122,28321164849200),(2123,66974398),(2124,65657061),(2125,17143552902306),(2126,66970317),(2127,33484271767),(2129,24266715197488),(2130,11548799724179985),(2131,65383060),(2134,9859944751049745),(2136,109209),(2138,2301059322084894273686),(2139,32797451427),(2140,11266773109730857),(2142,5912387943879447048),(2143,65874060),(2146,13237654151786025),(2147,171849),(2149,7443260248609552947),(2153,65392793),(2154,33481125529),(2156,100204087),(2157,66974449),(2158,33320479),(2160,66970271),(2161,8531211309384866),(2163,64084123),(2164,17279518606498),(2165,28321164851248),(2167,8743630958640),(2168,33484812472),(2169,13268983380734000),(2170,5912388563428479496),(2171,19662099985433),(2172,13237654554444343),(2174,4265427729658390),(2176,8177645701639816),(2177,30252831392),(2178,2996167613205465097),(2179,8670227180917398),(2180,123621),(2182,1750498319345136657),(2184,5588619561984085017),(2185,20438127238),(2186,8671741968485559),(2187,17144231355081),(2188,8952249468354079),(2191,24603604110),(2193,50687647),(2194,49888921),(2195,19662106279450),(2196,17077386774),(2198,6597218146120390159),(2199,16383207119558),(2201,6836922120737924),(2202,31998188233),(2206,16589365548174),(2208,65389264),(2209,276164971490760289780518946),(2210,290681581417453893118873634),(2212,3811544745261477166102),(2213,16798482269346),(2214,109257),(2215,14321487286926),(2218,51304526398),(2219,17077404216),(2222,7568867561991580686),(2223,21998972989457),(2224,26267917808238),(2225,59091664),(2226,66974903),(2227,130743),(2228,115413),(2229,8811376985315972),(2232,16589902682824),(2233,7613663612571753),(2235,4493762873621835912),(2237,171807),(2238,1206513730503195102030862),(2239,13764334000777),(2240,65392824),(2244,491939214894153164399112),(2245,24603868826),(2246,48054431),(2250,27417975428),(2251,5064866169173584910),(2252,2292093695785998921),(2253,15695473642125),(2255,38419578393),(2259,16524814698700),(2260,8989158978454690),(2263,75001375),(2266,7612490271502984),(2267,181071),(2271,34291184366),(2272,66974446),(2275,6836922254167172),(2278,6836922119429764),(2279,1792762621682012202116),(2280,59091649),(2281,185157),(2282,30253355680),(2283,16998448837268),(2284,14595962014349),(2287,1425851704154010641),(2289,4404043690494231714),(2292,8172134151246361),(2293,59088585),(2295,61429403),(2297,16864779538629),(2298,3534842632115397881366),(2301,16313948932740),(2302,10068163423644689),(2304,40445965),(2306,7226149638837894),(2311,130804),(2312,17071126559),(2318,3418733584072218),(2323,33481149112),(2324,32397160631),(2328,71118664410674934230664882949124),(2329,34290131646),(2331,3535613033971995161),(2332,8777708611137713),(2333,22454278793),(2335,8740414975519),(2336,11013389038097),(2340,17143962103985),(2341,14524547674772),(2342,10105484690099214),(2343,17556412662946),(2344,5858697831980762146),(2345,16383071587487),(2346,34290893471),(2348,8668024525903510),(2349,13764332950150),(2350,12955629014522416),(2351,27836912287),(2352,16934844335766),(2353,17076600345),(2354,1173570163732780195902),(2355,17143548969655),(2356,32400841412),(2357,16385489084046),(2358,32405559968),(2359,8743639346719),(2360,32405560992),(2362,8952248132759136),(2367,1173569424516829969463),(2368,16593240528004),(2369,23666915877),(2370,14321487285439),(2374,15421656855129),(2380,9859949053882897),(2381,22027461163),(2384,8736751118),(2385,34288015038),(2388,8460703375923343),(2389,185097),(2390,271296174662301883736263684),(2391,42024596),(2392,50675348),(2393,15969947823752),(2396,42024588),(2397,151309),(2398,8177439543233672),(2400,8388202041261710),(2402,11760047558270534),(2404,24204447887437),(2406,25946046102),(2407,29175922847),(2408,8988400770710690),(2411,50675340),(2412,8458288501137944),(2413,8953906156130998),(2414,59091616),(2415,31320526473),(2417,181009),(2418,15350666133567),(2419,4582423495455047223),(2420,4331351124730495057),(2421,4331351125268727377),(2422,62212740),(2423,31320526470),(2424,8323788976648),(2425,31870779569),(2426,31327617201),(2429,61164169),(2430,59853449),(2432,4474294779414),(2433,62212749),(2434,8738848281),(2435,2291984841444441622),(2437,739295614441812929553),(2439,1126911498020117294097),(2440,4330500226315229712),(2449,34291178679),(2453,24202298038801),(2454,11688989202617361),(2455,4331844943832257678),(2458,8354667073706632),(2463,5005537296785928),(2464,66970295)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30036,get4 s30036 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30036 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47c4e132d390fa42591460898e12894927d384ce122739096451a1ba80591b9425ce1242591be49f50972d390fa02491f2384918246e856e08b909626d833a0b09fb5460e07e3845097384809247c9fc24a0914636485fa7f1a1b2374927e46e8d02273960d3f8c6b26814e1302491f22d390fa49d8fe24a18e1249c8a3206d927e908914636485fa7a18f827f08dd2340a1b246e960e275922a24f8f8a81190961609181425cb4e43e94e64254e1302491f23f8928617e8d922d390fa1a89c4649f85ea3844fe362690de49f92764518b4e43e809247c88ae4254fcb62691453cfc8c66294b4f2d39fea49d4b4f02491f21a8989e49c8a322d3927e3cf9286295989a367914637d82b217d90963f886ba4604f3f1a8989e49c8a320739535255c9566124b4f27786a2627927228c899249e9d1e3e09f0e2d392863cf9146296a24a48b984a17b8d8e93f91b93cfc9de1a8989e49c927a7478f827c38b4e4a092852d3c09247c88f21a98a5662688323678df645191ba0ac9e89024c0927459285024d36246e809249d8e062588b4e86e9145024d36246e8f3e49f965a4a1a4de3f2914628c9272024926d596d36246e862e1f88d9e45185ee82682b690e92714d8d36243e8f3e49fa2464518226894a0fa4a153634d89276858a0fa49c928628ca24654de4224515363165835281e527b494927a22890953cfcaba00d8abe16c8f3e13895353cfccee36e8a1242590de4a19fa249d891a49ca246612a01645190fa27582b618482264d892293c7cf1e3cf562b349960f29682569304093024833645155f3268a1e957ae05a80886a22b0539b0899399574cace1cc86c5320c5b233b8c813a9cea685e55c71bc86b21e197e68638821570e16e848558316c868d54dccee72e8cf284854c721c8c0620d549f3648e11524c9622d3c6262d3448b08b848951fc60208b94e68a48e6d51ae0ae81888c626ea2e1122c0ce26c856e1228279408c4c618087d684a501f15fa1dd3c9cd9e7a64e7b1bc886a301a58a8b047430338b5a227a08e40790223c98e7a1d053e70ea9d8d1b3cce21b34ddb341858a7cb8dd9426d28287547d77f08f3a301887a1f54a0308f90990c1cc0628081620c153e38378dd5331ccc6330a2854f7c6260c94d971bc8c06058a49a8fe49fb3658f1227ea3f94f6c9b281753c71bc907d4ecc16221b86f2089a32e539539b26c80ce8c4537f2bc8b9139adb8e0f79b61164c1621648e8239a468b13286894daccee92453632269839240c04a240425f0098036097a4c10f5dcf60f59ce54cfc0d67f353177339cea1729ce1474c22e53951cf26a871708b8715416c2c296b905a01c82e946ac5060bd51971ac80fa68050e702ea5e1438c0ca0ad9681435c1de5494e0b3829d9d40dcbb2465477f28b8d9e1df4af72bda3353ebc98a1518b3d378cb162db8de23eb4fc32c783ca2db8f767c547e701e87e68b54bdf0f28bdd2c2c0620438b0a11c8fc289a81512f7cb1e1cc804a2b692c23e58bde7354cd30168cd11b1c05a1b143930728391402c50a3714287028828603a4fc311a95e93e9c3b22c780967404f3f6d99b7e1079b713c7d65a1109f8d3b3cc927d44c673198fb13a4c06e8fd4e7700f87be2404e631ef81a64e44e1f3879b6610f9b99387c41a1049b7137cc07e0e14de33ac8f9534fdba61069bd5348dc066fe8d4e6f24c031ef939107cce6207c41132fe8da604447db12e87d9292cc0256093c212b8a4a348871a5314a4b34f97b234a97b64f084ae30095822928de205897968ea975a2d6889e17d82b617a871a32892365318ee624d894625289d23b34de34f084ae300a5425604d3f34a93c212b8c02560864603884ce6ec4d2b4f084ae300958234a97b226985f60ada5423289c6e0558eee5e5a01e30c8e16847975934ad3c27fa94c6300958222ba5e25ec80ce82b9759348c0e20d397b132ec0ce162889e2d686623b98f2281187431d094e5300c1ce53193c226d864632e833a5ec8c0229c9e7638588765ed975a7af979532ee31a5a681ce53193c20b089b616285f20ba81de549a0463b9a2bd300cd225a68f827c38c0232e4d233e68ef25c185f23284cbb32e9705300cf8a8118c0207797063e68e520b0825618c832e055962a12e80ca90081b1300d7061628c0209a4cbb8039581300c0ca58a4b7f0d38d21280ce964138e8e3d181623018a011a7cf3e3a1869d2cec9d68bb4b133c780ee01882e507fc1fe8534a8b17d85723a4a35d20dcb1274747b73948ef219881be15980ba7b347ab28c81b51b5ca5a8c695bd1b3cda232e465333e8216247a09a77d900918ae5462df42cf22a8801094c3467e5421b27785b60a941bb8d4a381050c1427fa96be06e95368588c025ad41bb05d8d7e050c176050895e06e9536086833a2a0421b050817634796ca03996765af946a16289b63678d02257a0f65ad9e863e28f7a0868d5906ec0e659d946a4da814205d8d1e5b2858a12b85f617a86527dca00d) (ReplayFast.packedGroup 6 0x2fc92a51a2dbce3a69bb913ec162364887a1ad43a348883a244844c30ad94c90e8d2ae21d891a4a79d1e3e38fee16c9cba33b8dba2f58d7a3638b4a0e8926a24f988e458813296b43a32f58bf248292b90c9c3a20c99d1643043a30c9817643792210c9c17642283a241c83360c985b21a243270e884c241c86260cd8326055809242b887230188362468081130c65642943a30e8865642986120ad89aa87b9f0e3a58f82413809248a905d0e8c2a641b430b63296010a9c30a16e80362ae82a614884e20058a9e0818386143433f42b92a647991550c2c2a6195817602486a2480908a21d830a44d823e4038d92345860e62791fa264986d0cac78a86c430b480887618291e50a9c9de195817602488f21a9803200982a6480908a46b824620c984a58a900e97291360628d92609832a03191e90aae5d2219887621c93a10a9c5ba2778016009830a0aa833e0e88246349a4ce819855603c84fa0a943a32ab802645a83a2130433f0cf8689130d08219591ca024801600d8032009818a2eb84c21848d3247644c305888766cb9b223a083c20ed8f310aac30a16e8656024801600d803200985ee18691ca42088760aa898608f9fca2eb859246c42ab0c2861a420865647285ee024801600d80320099d324768d920aa80f261788c246d89320caca361e1887629082b6058869e88689223c542ab21d85ba277801600d803200982aa0cf8bae16491b22e199090c2c6560c28d0e472430b16e89de024801600d803200989fe343814245a908221e84c20c28bae4ca833e08fa36a0ca91da02e8156301912e3cc430b479830a1848bfe37b91d9343c52a61249ff17b8092005803600c80261868142420887a47989331898bad195dee605d86567e88931255d1b6409926924cd1be44d465705d8092195a2822149fa243a908a1a89c4647e8a3a08987860ad89323c18d8e3648bfe8df922124fc7860ad8a4228e8d6624c8e868cf90c124cc226987465705d86567e89089195c2fa05d809200c802606286567e891e9195c0160099eb603b86560589fa247880ce65246b73a5904e3a38f46301861227f8829195dfa243a417705d86b6273865624ca01643649337b986b5195c6b6195893205d9ee614889ce293825e347a1ba44846b71ad8176441865624c895660a9c25195c6b605d8c3646f910512fc56a12f865524cc6b645481767fa90c91adc0921ad893e1a88932711914a7a18f827f08d0e4558d4660a9161351c5fa48a4d0f005803600c802686d916286c98562eb493317d809224f89323439d320878f567c38f823519e861a88d13627808124cc5f6024924a90888724948a3224c4d0f0ad85f629786a27118956460493f05d86b643282b617d86a224f9c4649290fe448983a84b823a18d90d91adc4da1ad4a8f6fc9d1e43c885221c985e44546b705d80921a886927118c36414912243f8d9217e899228c893e747a4fe9328f824368d123439fc258a922a37589d64458c0a43c863278e86b21ad90f62a38bf23f18be2791493f0248872494911524cc6a2711928d05dc93217e8d9243e809235086a21a49c4605d9056452899e38391527a18f823e29fc23c8a0463758dd248a893e3038c0a3439156394913a49b80d64494e0f364801600d80320098fea2eb856e17a820105dc6a2711893217e809246f9b4605d904e3e6a1b248a8e0e41791ca48f89d658a505f1a89c4647c4e0f1a89c4646f9b460248e0e2198a71383c71e46f91ba47241773838ef224c85fa05d91464179273328908d417c09217e91ba417526f1bc886649c505f17e8d921a89c4646f9b462198a723e09fc23748d0e3758c0a303893e48aa1b23e28f221bc8d421a4905e49b927357c827a1cf8ad2160a28949bc0ce42051bb0988016009863203b99fa03580ce41e514724c81761a89c4602491be6d185fa0988a420058026425923e23986f240991ca451863203b99f9451d1be0359191409c22e8faa1b105dce0e3bc86a271191be6d185fa275962a05d91ca15b949905dc6a271185fa36480924378e5205d904a8079e8629c88724a3417786c922a05d4e5327586a21a992522e18a721dd8f8202e9fc2374893e340827a1599fc924cd0fa437916245191be4ab9e863e68ef239489324ae92524098ca243050270b085ee17c91da095962a430832e27581564939026469493343791be4ab82c252085ee17c91da095962a430832e27584c6055893249350fb02490de17da00e7c38e963e0904e24690fa46e922a4ab9e864a7522b3648c0637551bb8039f0e3e0891a43e9b4646e91f37a18a72494928d46ed192160a609460d2ae4a7a43a47650fb17d82fa02490de191803200989ce43e818a430a01605886426ce50fb2738a4e8038e9641382fa0988d9286e90fa805825d451c6a2711929d425c6a242550fb3408d2647685fa374509771192893f2c2b690e4e1303395c52d3c6a21aa87fd024ce124a18092437927d024ce124a18fca2d390fa0248eb6)) (q (ReplayFast.packedGroup 6 0x445822b27484f906fc0b603f81e6039809206f91564ac92ba7f1904a7df93ca42b41bf02d81e6039809206f92464b2915e1bc886a3518c064118f4620a816242c41bf02d81e602481be44e91627f18c0641090463c88f463fb83a241c41bf0798ab603f8aae02d8c4a0398ef6024822a26b8b5a0c8858a06f94da43043232d6809200c80260628322448997e41b43232d6834e6fd9b0e3018162430422b4939fc6411904a3d19f7e8cf90f22df908e2148b7902dc1e60399fea02d924643c858a626a60a44e40b707980fe6269fea00980e6024803206280b506fe00e3a38e4a08982b617d886e03381621bda5e28c481be31792b102dc01600980ee2938ef61aa88f23678a2e0ac80b641b90ca44581626489b4902dc6f21a889b208a85f68038e8a3de8f220c890b242b858a3f48b5a21a81de1ce8d5680b88fe02d4323033a67d08ad15e41c91560338b5a68640ff07980e602480161aa88f200c802608a8a4e0c886567fa80ee03f8f3e367815228b82b21b586b6162878a215867a41c80ce12b813e64a992e3259c8919ec8561e189b229386aa23c8d9e28b82b21bc86a217d825e8038fd23a181de3ca8f4a80b867a28e86b21e046d741b90ca8ef90f5195c0160099fea03b8f3e03980921959fea1bc8a5e41b90f6446912221b87867f1809a41190ca3d1833a405882225881567b74657039809219586b6162878a21586d51e2d0924ec913d1b5ca5e1b5809a41c46d71bc86a2033825e68186b275791491adc6f249990b24578856097465726c80e6024833a8c690162a1a5ba25888527b78156195926642c8e124a5465726c86f2290865620889f21e18955195c58a3d08f4681190467f190c247491d913ec23e1b5432308a81e60399246297832244e809a3cf92250c8c0e6491833a8c691b217c832218f9be10c8d22e363924e17a8c3908ac1e6039809208a924648f830e44e989a49385fa7f1904e3bc92710c3c9a617d82b671b908d08ac22a0c3809226888b63e08f3a3e28f227f087861eb88661bc81e603986a2005802623480f20c89fc613e907a2d995f21ce80d61ac8d1241b44fb1bc9e7e85291a64499a0e35f840b05d90d10c8d0b246880d2683430f024822a21981e60398032009830e4999092234921e34a989a44f818a0589b410c3c1e62fc85ea00580322a783862e242a77589da61029e2d09ac216247422b03992aa02481e6429826a0a990a603992aa08a915217d86ba464422b4aa822a17e93d647285728af426b4aa9106033a5e2454826a0a9cee63c8a14a464426b4aa9106162a2be17ea1c24ab422b35f92ad088c0ea1db41e7195908a039921a02482a648088760c892220c381e613e8f827f0a2aa17ba249079cd0636489a6422887645c90621a8869200586a600990ea03a858e03291ee3e08f8a7f08f7a3c8a0463738d5a358a14a856826a3038c0a2d28b56478893608a8222683877623089be47a91fa3b28cc207982be800432362686550a9dfea1ad917242290ea03280e6486858e009801603a86562ab8a9e0a9833a0c892122e385be2d799d91adc6564229172039921a1a88aae2a7830e0ce882e7e591e22e58f3e26e8b666059e51195d08a45c80e6486809244d816219590ea1ad9fea48046b7058865643a88f21a9887647984fa184860a3e2922246b8f2220ca14a27691e1195c9b616390e1187c9be76d44fb1a89d1e62791f90c9c9ba76d430f024921221e80e648692223648c068b0904a807830e47b92010c3d21202480e648692223018d928b090423c890463d18fee0e891e24129f7e21e84fa25183260ad8612058830d0c9c092039921a4888c06364a2c24108f224118f463fb83a247891360cea2060c991e913edea220a91ea058a2060ce91350e8c87a26b8b5a1bc8ea50c9c87a8cc9f6647842a702480160099fea43aa0ae47880ee21b80ce0a991ea2319a0d0a9c09282b91e221b86f27fa90ea097913603fc0fe405425f0ad8226985417703380ca45d40e70398d1e29583260a9865605d809284ba38217b8bfe0e89202441a0fa92a91ca454825e08b82b627586f648f43a3039832605d80928e08bfe3678d1e7458de61369135039c6b616c80920c984fa21d82a61a880e67119cba33b861e43f8bd635e911628c8a8e2d28f8e3fb9209039c6b616c80920c984fa21d817619582a60e889aa29c8f823e39fc24a08fee86c80e672e8cee1878bd635e91562d29209039c61e89180e60cd8c811adc4fa0a9817643a89aa0c9809221d86560e886a27118cee47e8a327478b623e08f8a44d9fc23c8a1b246b859e58a89d647880ce57c869f2d28d79187c5b20058ab600c8a9e72e8cee9408d7a0fe838632398f113ec09205d86560a983260e88aba00d8a9e480910616c909672e8cee13e91521a7925e21886b64a9a0ba18795c11adc0922ad8aae3138c0631288da797469f0248ab600c8aae2fc83fa31292a621e8c067979e3276187f61069afd13ecd924f2893e13e925e) (ReplayFast.packedGroup 6 0x815822e23a95263d79fd6198853614c83ee1c0a1961e590390cfd14a626929d0aec01600d803200985ee17ca24a2eb421f01080fe02d81e602482ba27698c2269831e29c921e3e692ba43084c6087920e45842bb03f81e601080920c7921e0ae83a2483906d0aec0fe26981e602480420c78a723e09f0e487858a80382b90c7c87621c90ad0aec0420ae82bf0cf91550aec0fe26981e6024887229c8f9a3bc82be0ae90710afc0fe26981e6024887229c8f9a3bc989a43082bb13185ea19941b744583a221c921d010c0fe02d81e602488f21a9831e0e5804227688321a8989e06d80821ea90c106dc9a621d8a724878f9a46984ae3bc86ba08785f6458404302481e603f8396010906e21d921e48383a1010c09207980b603f831e0e5853e095858a2698c4e1c78a421a886921aa9f5e2c6922e06d8d8e430906634a88761e18a3622d8f823e18f8a3ce8f7a81186325148156209882225189421bf870220698063aaa15a35886e20ae82be0108ace918453f07980fe3ad839607980fe024831e41c8876487853b8b3916106dd21e06d885a28ca29a496439703f81e60e580b60889106162853a8ab92ad14ec0b60e582220c781e614e85f67d7915114ec0b60e582220c79f5e084c0b614e89be4a281e644190a64548212464453b079910642980fe162809200c80268ab92ae2958d36583a4c2454835a06285f60589b0614f9b090e5c31e03f80b607988f21a989da70f883246490a64ab85863d9431f03f80b607980e6024831e0e589da70f91ca3fe919242984ba13e87b245444fb296823e892863e56f439708891ca44186e629086a21aa8b1a497878608b85f2342809a454989a48b92ae3639fc683b903e4108ec68a685324a285ce359431f03f80b60798092005803600c8026269831e0e590da13e8a724878f824769f0e803989a2eb44fb21d908107bc5f215c8d0a2698a421a48a724878f823e28f9a7c38ec23dea0463bca35e87c8d621968ace0e8822e23a952614d853a14c80422c785d217381ee33188e628c87923d843a3432989a448439718783950c7c0fe02d81e602486a2627831e0e5c3963bba01e7a191ee21d80810e5c5f20e5918a1f680810e5c57217c866228c811e06d84ae430989a41c431f1a8989e005803600c8026470916a4208a3221d84ba29b8f9a3bc821e1ae85f62eb42231a880161a9802627288ca088422b02ea2e506fc9da20c40ff03981e603f92aa02d861e4a59e863e68ef206f92ca17e8ca242c41bf03981e603f92aa02480b608a911a18792967a18f827c3a00e06f422b18792964aa8a3226491a242c84ba21d8a663e6887608788b2457421f0b0823e89283320c785ee05587b506fd89a457411f17c8fc903fc1e603980b682b90b24ac84c6272809218792967ad9016499915e1e18a3a3cd40b707980e602480fe02d81be087811e4aa92462689a624468ede3e09f0e7f0a00e351915e62692c9047c1be69881e603f80b606f822a0474323454809a497422b02480e608789a621c8a7202480e60878f823e29f0e7f08f7a7f1822a43c91220c8894a822858643443233d5989a432422b162a00e2d4832244e421f49092b24a989ae2199a62445921e29c92ba3e09f0e803989a45541bf02d80fe087a5d623381e606f80e63bd86a208a92424a392621ac9e4a0c3cb66466422b02d80fe087a5d623381e606f85520398ef6024822a36783962ff83a248f830e62691390e8c6a22d69e4a0e8865696486b23e28f7a99184fa4704657005803600c80267139d1e9918f8a46d8f7a13ecd0a15ca0890e5c0e697588ce1548ef602486a2005803600c80260e58b5a79283a213e9c4e7478f8e3fb9b5245e44fb964a36e47143a37dd92890e5e5d648f92324899d1e4db8f8d08ae5d623380921a88ab62ab8c4a7979e4e3019811087c1e603f80b606f80e63bd80922ad8aae08a92324a38b5a0e58c4a087929d0e5c09207980b603f81be154822a626928a45285f60ad9c6e020422b07980fe02d81be024822a48f924221c83960c391390e5dd1e3e09fc27f18323626924d08ac0b607980fe06f855203980920478a322198a663e09fc27f1832208a433f62692b90c8cef6237989a79592b908ac1e603f80b606f809204788661548a663e68ef21a886aa23787fe2f5822a17d94820cf422b455839641c411f02d80e603f8ef6645822a6268a56367915237da5d20248026429811e23781626cf422b2ad8aae4a980924ab8c4a087cc0679941bf03980924aa92b24a588727478f823e69fc23bc8d464b2989a39c915d02dc0fe07980b606f83220e8833a039809249192ca1bc886a3518c0641090468118f4620a81567b7a31a42c822a08791d6446856e53943a30c8833a03980928c6822a13e85fa7f18c0641090463c88f463fb865641b83a243c4657301858a37691b2408908d13ed24e43091da44884c617c8cb908ac33a08a432303992424ac92ba34189ae02486f20cea31a42b814215c947e))) (q (q (ReplayFast.packedGroup 6 0x1ba87fa95ea3f50aadf96237429b2b88cc908ac29a08a842a0ed83c6717429b0a683d60f383de73b429b7049c0e0fa9c1d08ac3a60ec93e5088d9e20eb9c85084c85a4f341e796c92ee53a889252e41b72a68aa905dc63e311818618a40ff2728e05039cd0a08b8f5d02ec176035908d02dc40a41e409321e8305010c0e601080ba06d92b203f915e02492aa42c81e602d9119079c62e4b29e763e09fc286ca246475409302480e602e81b64ac804203f915e18b92ca3018ab62ab8c4a0d582520d189ca3bd92461a880160099bea6fd873203b996103fc0e602e81b64ac804202482b603f92aa0d483562a19f664468852491822674592ca36590b103fc0e602e81b64ac809221c80fe4b286120c190b106dc0ba039809201081e6084911a06d92aa0889d164b2422326a86a21aa86128cf9f0e3e088b649998a62c690b2214859249142131a883564aa821208891d683e92ca627929642c8a322648b61088c3564aa82b61a8860a08e983a6279295079c0ba03981e645741b7010835202e80e602481b682ba4da1ad9245084c87642c418b089829902ec2aa08a821202e80420268222441925e84e8189088c01600982220d4a4da03b922643da482424418b02e8226010822a0aa82fa2ad803200992ae3648d06184a33e3a28e963b1904e3778bfe132818a0fe8492125838a18691ca15f8f4d0aac22a02e80420389bde2ad80320fe9bae10084ca6ec422b08a821202e804203982aa0ae9106089a2524aba41e83e8cbe84391c90aec0e27739bf90aac22a08480ba01080920aa8b5e0ae910608990a689484c24ab8e8a907a0fa3de8cbe7a391c90aec2b621c91ee3e09f0e4a0a35e0ae85ee87b90da83e91210aec7e246942ab44582268949d164ae427f09f8b5a0c3427f4908b5e45d422b0109d1601080ba0d480e67d98ef66fe82120248ab62ab8c4a700822a4ae8b5a493422b3418c069319115084c042084821f186881d084c0362ae84e216b8206201851502ec04202480ba084821e0d5915203f916208a887641c422b1a8989e45283564548a32266834a3648d0624ea4c9087c042745821202e80420398092458821e43289b6005803600c802641c822a454887629c8f827f0a2aa86c85ee1c88bad08ad07243286a22ab8a9e08883520c9a4da44e914a44f80ce4498b962d99195087c4ca010421302e81e701081bf0cd827d06dc04203dd49240540bb01080ba0d480f65249f9503dd156039804202e83527d98ef60d49f6644e8b5a0d590ca005802644980f68f440bb010809202e9152455887244981b643291ee1638b5e269801600d80320098f8a3dea18a3588bae341a0fa45841b721c89a61a8801623c80361a98032009989e4529d1e3e28f8e3de8f223fba18a2eb9072360a14a301913a06f916103fdd1601040bb02d989a02e80362ae804289184e20cd82c229680e656f80fe831a5ae0398a9e2ab8b8e02486a200580263719f3603aa56623782aa44a40ff010a2460398a5a02e95be0cd80fe0c6868103fc0420cd93dd02ec0420cda59d02dca62010c1b601080fe02d81e6024821e08a82ba0be85f6058880a3a5904e7f180ba084890e4ab40bb058880a3a5904e7f182b617d8a421a886a627282be0d3831e4ae911634d89b697882263f480ba077876e80b885222f928e49888e628e87862828d8e8be431f131809a1c69eb643d42bf881809a49884c67fa871a43d42bb08a821e01080fe02d81e60ae89ca0afa31a45584c62a09162877858a81a90c90afc2ba08a821e01080fe079833a0d3915643284c6162a1de14e42bb08a821e06d804203f81e64a99152131a31a0cc9106162a1de0ae422b08781b603f80b6079822a429a07e41c422b1a886a602690a6272909288188be0d3876e439906d087c1b601080fe02d81e6024821e08a809a4299eb6424422b1a886a6058880a3a28e963de904e7f1923a05092a64ae8d0a15c89ca7fa911636789b69788dba02e8cbe3578775087c1b601080fe02d81e6039801600d8032009821e0508bae47289ca13e908243684c6162a1de0e5421f06d804203f80b607980e615c821e45592a60b089ca0ce84fa44589b608b9fb67f09fc60af421f03981e602d80fe01081b608785f215c809240881ee3b98f7a811822a0ae89ca0ce84fa48b989a448999a26d90d508ac6a21a991522729fea432a05608a88e9087d0ae41c821e3b89fc27f1989a43042bb62692ad087c5f252041ef131866106dc04203f80b607980e6024801600d803200989a6087831e06d89da13e8a723e08f9a3bc81ee0ae91562eb90720cfc4c615c866107bdf0e17da35e3a0908106dc31e2698a723e09f0e06da00e8d790d906dc9a629c8f9a3bc921e1c7833e06d858a0e585f21f6866213181ed0e5c01600d803200985350cfc71e3e09fc27f18396187833d0e5cf827f09fc61a4801600d803200983a20e585372eb989a47643971628a322398f9a3bc8f8a8118f7a3e08ec22698a4234285f2) (ReplayFast.packedGroup 6 0x22b493b190a0da78349373bc945d24cc0fa67d492f032858209e49232108041247c56e16095cd243c6b278648ef1819099237c5621aaa4a601047d72e189d640c468b21e8c061f58689233c8aa89748cb1159d6112fd68a12f41833679aae36f8dba2faa49e06048c710c9da522fc28e6f748af519856a510460370c8ce636d45ff31180427fd448b17f823a48d420b180848906cc582032866608281b11e6cb5e856894a7b0455734b85551d0d6e68bd93c91a1c88668345a399788d9157ca2236e45537698672783436b18296a10d1c5aa349900500ed29e4a680390bec84e01042af2dc8d7909bc87244b41ef1658cee84f826d074c2ae07b95720cd81d109bc596349a01682e8cee72e8d7a15789d633ca085074c1ee55c82c2496925695881d20bb41ef09b834a09b83465a385a20be97a607b979a0209a8e5e889a64a08f8247da4525e743470bea1ba5e9426f0be97a618481ee5e694b626aa33e0da82263a297a281180820d1968e169855209b81de33b9cba1478dba981a17d154c0ca587434707b979a473961d0c1deaa18e42fb0c195720be9d165bd43430d29bdd0c1c62e0abd6f617a8305094c33a2a141ef094957207b96f60ab94b615497a60d0974a0d19fa25e843470898d0687e961d0d0c25255c81ee03f96f5094c8c60ab94b615497a626d8d060d082525e7a0ae020974a03380f65bd88be5a39e0a180947e2d2848a1bc849e32a97890d0c2ae52d858a15f96f65a383467f7425302085525e98d060ab94b61d0974a27282525bd88be131901e5a342af0d596f60ab834255c45531549fea52d455349692561549fe2637a0fa55c97a2796968d154d6f60ab812655c430702083065e982ae55c8d7e05d94b65e285525e68876136a1c25e8979e16291ee131a145154c2ae55c83061a697a50e8c3326f743070ab9572496925617e8d9202085525e283a25a388be5e6887648797a20c1833252d89aa29c8f821e687d65e7430736483a20c1968d154cd920ab95720e88d525a343a30ab957230e96ba5e88c3652d43070aba31a55c42af07b979a0be97a618182ae5e785ea0ad830602042af0ab968e07b979a0be97a649692561e697a222b80e252da06a02089da4a08f8215442af07b979a0be97a649692560aba4de52d97a2277a1360be97a67e98ee2181979e85c961d07bd25a49581ee5e783a25e889ce7fa88ce5e98d1e8a080821a19ffa23248cf7fa94b607b979e0e897a222fa28282b968e22e974a15b80824ec97890e8c1ee5e788ce5e983a29a0968d07bc1ee5e888ee23794b523bc1ee5e888ce5e983a283c968d07bc1ee5e982fb02082fa8b3968d07bc8be5a386067e98ee27b994b6020856e07b43a302082fb0be94b60e897a222b88de5e743a30be94b615b85fe23b979e23283a25e648cb52d9ef25e293b25d288ca8a048ef0be94b615b823a131a6010bedfea5e682fa60a97a10e8e38240a8bfe0e897890bec5fe496925615c82fa176979d233c8ce52d808283c968e12b857247f48df02084c61c648af16282268038e8a81188ae5e6a0ae5d294e602048af22b808122fc8be02048cf840961d22fe07e55c84ae22f48c746f97a122fcfea5e8891683c94b522dc8b622f9c921129a6522fc4421119ad122ddaf272d843e78948b38829979219c3b273c483767d9c9a0f89e2920cc422758482f0238b1e956480710c9da627a9aa910cc80675884326a6482b75b882a94d9da520ae5061009c65209c6a61aa883e01048230459f36207cbce36f481b16ca30114eca3a14e480b3688cde36e456330c8042158480710184026b742d38e682d11ffcd2684f855d1f6c7da39a9b891f6c7da6f183aa6de47db0ec83c66db46d70339509135c8a21359e75007c50e1e982ea0078f691a2cfe631a45c71a296621b585c66e447b71de942a160856a51b47b325a92911e5c25618ca39d1e4cbda8a5478b27785b687847832b680521b0477b1de942e50a94491dec77a56e857e57d477b15b942a575476f4ea9766058956d1ceca922a9472300f8b411c0cafa2e346ff538a51a264899e53b46f736a8dae7fda0c91b5d6626ed45d77839dca1759d610e3cb1e2b5838d1b4d99674183e270546c723b8966254a0b23b5806e1de46bb8e98b6d1adc06e82c46932b583b22c78b6d19ecaee3238b91149ceae3a78525102c73210246570228196037461f187987e1079851187c44210398b5178c3ae174cb227718eba30445cf1ef9335164c50a0c245532498e165d245431618572540453f22688a25d4453b265a0d50bfc2fe3e0453714d8892222939d14dd392228974d13ec72e39844c329297b9125c0ce6814493322a55110ac986150440b01292c10f5caea39f43a717d924909cc9b609c43a30588ed90c3c0320c3439f2b886c50e5c06a3fd412f04b8bd10e2d872010432766180410c7d8b2010431b42d839d0c3c02e90243071319236197892e17842fb1318ebe19889ee3bba01e1b442bf0e6855d0aec07a)) (q (ReplayFast.packedGroup 6 0x4c195225528a565504343349859e7799fca0f983b60f38395070ca9207083ea86d834288c8d260d1a1aa09185aa7838b86243855276984a212b9341154c4521178c92758855a78b84f61059c990faca9255495764c683ea0d0a1aa2e1951255884ba2219da63269e210fad14e4548f91070c3ea16381c215485a623b84ba5889651169d7b202697fd163c3ea55495aa569931a17ea2aa122c9e241343eb0fa81c20ada682154858e12b8489163d69202696c1154d6fa02697310fad14e45485d90d0c93a1809551097c6f2097415b0d0809216385a61329bde0d2815a7699fa279a8a0a19b85527f28b863409e2a0fa94429319655169dfa2454914e56aa076169866e1839531163caa60d0858e0ad9bde0d289f65ff8612364878e2d8458f0d095aa5699bde0d2941a544858e7798a0a183859654c43430248d320d046234e780d64d0455303e99f60f9934251084a703396090dad2ee03494a10d0caa602483421298a8e18885520da96c1154c09a2d044a74c6951213284a676941c34fb809a4ed409325285522a4809207090de19741c307090de3fa8603190a02a78341c30708602197cfea24e46032738d9e347a38272286028d341c30708fea1e141c344c913629f409325285522a486f60708092197873e1e698024fd84ae23b479b25f899a12c88ed1cfc65e2c694f625194fd197c09a1308d061978226162a60d197cb1a25194bd024cb7a270822619797025d0938a4a0861284488923c68e6e024892a25097168f596ea03393da1cf81de1ac92065c9465f0269641070c9ee0708aae56c941e52795ad070c79a4c8942255f95b617e84c62248d9219793e23ba8c0604f8e4a56481c28f580ce55a479b2e2858a83b858a4c984c61998ee63dea0461e6951d2e2d42617e9fc67db865d27bd556551955e364930612d955655689ee78c8c06552a3d65508b5a2e69e2927bc8922ffa2c24118fee92e47875578642548860e78346f725285522a487862e282261bd89ee17d8f520ad923612c93f527bc97e846856e27b497f08984c61e8c5f60ad92351bdc94a1548b8a2a487866f789c21bd938a40b93751bdcd9e36fa41e2bf8cbe8b38b8e1bd84b676946f748692161bd846e11a9eda6cd897e82f81621e897152e3d02e8439665270c9c25bf4b8b2a487866f78b1a2dea2ce2e284c652f809a53d4b8b2e2946e0ad84892e2d02e2a294592ded47a026948d2c6d2f602692e11e1e41e32f8b1a1e1a2ce2e38b7a0508b8a56b4b8f4c893022e2c58a17c8d0a27a4b7b6f787863678dbe9078afe32f98fa640a34e7b68dea34085ee1978ee63de86e255f915a4578b7a82f47879078cbe556955655193062e2a3d655287868b395227a390123ca86525538a3a9964b8b555955a3c99d365504b1b3678dbe9078afe63e99025048b1a4b38bfa2dec13e7ce82da6b74b1b96e9f6676a8b19243d6e25be8cea8f9890e5c74a8f2a394b9154caa61544b731049add266d3fe02693c1154dd16252899a2dc85525fe95a286e81412dcc61a07b45536f78b7279a85522828b7a86e91012ded4f25b185765954b732669152453957656a95324c6860e224866e7888b822384b6718685a61a04b5f1199d09266dbde26689f65ffa1ba1848b6127dd02e5ec952e52e499b50695a255d95a64c6889278895122d780ca78a86fa67d494b7fa899a0d0894a27789f688c9e0e805864127dc94a55495aa17e9e0e190824634989f5252dbde2d9894a40b96fa5ec8b7223b494b5cc894a5fd4b735be97aa13193b52d9d55256895aa569a0e24c649f755d95a263e931a2249e222388c42236499b7fa982a0d08d9e63e990236f8dba32f8afe2fea34e7ce8dea99185ee2669bde0b69ade27d97ae04f93ed27dd02e5be97aa5a484b22a2499b55495a2569953212c865227d899a5664b63783861a5b04b432d096912d5d3b6236978e21e9e212d4d3b6238974e2279e212d0c60a15f8a092c6de1a50494161ac940d197c65a19784c64c8858a4b34aaf2ab861217d973d2abd55617e95b12aad3be1ac93a50e5d9f672683967424aa70d49bdd2a6c4660a84a930d69bdd2a3c09a53b4a83541857a5484a636ad9c761119de1295e5321bc80e639b42bf34e82bd292c7f665c4a0b779866f19b9e0d27fc9fe4cb80d64dc49ff03380ca577426f301826d27cc6f24f3486b21a8b5a27c49f715ca1e687c49f33018c6e3f98f3a7f08e7927be2ce05049eb1969ef61b849db03380d2513429b01682991edc6461ed496f316a25910ac96e10a49d30f28c610e2c6a60e247831f287810c3c01a0c349cb3078c1630a80422b049bf0cd90591d3c9da1d3424333a824126ec71e51c49af29189f5015c05631949a30f28de1039c9b6039425f218825d0e4c3c20e449972b58fa5261c86e4e645d320585d1177c156177495718f86f5237d09e683438b2a78aba237425b0968c960e2494b5ff95a64fb894713188ed24fc6a61aa82f91bdc6f63db491f12e88ed22bc91e) (ReplayFast.packedGroup 6 0x2dd8c762098791014d9f66b780520a2809229798fa64084061208b0640d83163258bfa0e88bb62ee9f3a36e88da0b5850213da65e6d784627799dca74282660e48e5a07a431704199f61ab871e78887720c58c922b89f5633b9e35120c40667d9ade0a2871e78b8ada1e08f0a3c38fba38c8422758844e74284a678a83ca2c792c62db9b36314848278c44a72be838601f8f2d101d9f66b7828a1c79c9a2ba825e78b81060c59e22325841275884567cc844e6cd8aee742818e78a88361c8431706987be72843131189b350a2c3160c4828a0f9c06a97643cf13d9dc90edc72a1b0428b0a29b69068cc8e31e9e2a0689e310c5c28a7699ade67d809229783120c59e222388c8e31e8c4e78a9e320ed81a30fb81a21019d6200f87322b49e0620b8fba7428e2e4b184766cd43177699ade06883160edde1a3999b690e5c396222a6210c5c72e30043136b7828a769843a78b428b0c483b63a49e1a0c49ade0f383b63259e220c58c9278a810631f80920fa872a06488766cd9746115828a0f99d610edc3ce0c49ade0248a5e78b83b67888c8a234825e0a2c06a03e80f202a809e2138a260bb828a0bc43eb1ca84a50edc3162149e2e0fa9e2a32784f24e4872a0ed44f306484d311c9b350fac44697d9c990f3c3126b7809229788e2788831614f83950c4dade0c483ce0fa9e2d129c7be2b49ca10fad9f63259e220698c9278a87364e487be7868e6620d93310f3cc4e67d83ce7888c9a3229e3278a99f60ed8ba22b287ca28f8f0a3f38be10f3c1a61f083ce4e443130248a5e0c488e278843a30bd850a81482ed0c4dade0e881060fa9e2a67d809206987360c4888a4e843131cd81a600f97520518c5a38f9e323c08e767868b028d3410704181020c443eb2bb9f3275884121ce9f9e72643e71049c990e8d9f66b780920e89e2d0f3c72e0edde1a1118e6672643a329788e278881a61f083974ee88964e4436b2c0a3350d0c7361cb9e2a2bd9e190c5c7c21ef9e2e3a49e190c4c8ca6cd425f1119c99080c7c21f29e221d59e1902bcd6e02b41e713c9b5d06fc42e76941b3116969d06ac58e50340e723f8fa9024c09206a80e5065cad226840e702480e608081be0658632783a24a0c481b217e93f106cc632783a24a06f82560b0832e0c481e605581b276984ba17e965506cc49e17e97b2595813e06c41e717e94f1065c20202480e60c5819607993664fc90be4bb41e70799da612b81970799da606f973659c93821838196783825e6cd41970659bde0cd973659c948686c904281188ea5cc891a0d043170e88091079c4ca079846a783a24a0fa8311079c4ca6cd8a020c483ea0e588ae7839de61179d0a0c581e603e99f618880ca12943173508c4e1c78b8678a89967269f1e14084fe139829b7869e366d79dca32b82990c4d6fa4e095ee52180ca04f99f66b7827358ba0d1097c3166f74203024a1c203941e703e94420da99f5070d35e78a40e702480e606ac33a6f740e7070809206a8176039972e5fe85fa78386325fe8d925cb81420978201039c3b678881e635480e5079c2722d440e705d81aa0ed9e220f383ea783818628080e66f7831207998fa27584d109cc88214d40e705d81aa0ed9e220f383ea0618a0207982c263d98fe0f986e609c865a83b86ee3b880e65b144bf22093b50f3d6fa22493810edc17606a98fa23881862808d520ed83ce4d49bde12f83ea7838312134e20e34084d236496ba374936624d904d134de0e5b193f215b84c67799da635a846e157a65d0fac5fa0fa44bf51994f217c84be51043cf06a8176238870a0ed81862808d520b083ce0f986e609ca0ee0fac5f25b143e75b090be5ff42730f386e61968ee68118ee23b0a4ea27a8cbe63ea0ee5b1822e09c853237181de1348fbe69585190f3d4ee53c86e683b43b70618a0235496724e094865cda1b2410a04619483435c7899e1c595ed097c57215b97f630d94e9070c8da78881c25ea93ea21897c9070c8da7888e562d541ab0cd9bdd056c3ae7424093024815a0709fea82b825e0f983b60f381aa273a28234988ba0d0a11a159a1e10d0c0fa67d83ea4be92d20d088ed0fac3ea27680d250e874250d43eb52b891e50c41ab07083e60ed83ce7fa81aa2c68f5284685824d241ab82b9fea16985aa06a83ea5e197565d8a4c6250907d06ac5f60ad81a916ac226026858a1d184c1169e0ae7fa82b617d81aa16385a653494c21d094fd169c09a13087d252c458f52594a906ae0ae22e8c327888a7a256884a0559f8606b81aa67da2fe6b743cf82b9fea03e83ce67d85534b69476034942d0ede0ae7fa80fa67d83460ed92cd0d1c34650380d250043eb03389310f9e68209743b74c280d64bf434703286d5097c25e24e86021e1425f30ba3820709ef282b9fea0d183962de83b65da97024e296ea09797150f3c0fa27f99f50edc3b602693765b593b25bc43b74e296ea4ec97150d1def27fa98fe63da0ae0d183971ed85be7794347502955a)))) (q (q (q (ReplayFast.packedGroup 6 0x64cc9263e9902063819267d9e226f7876219ea5ea03e86fa0a482822cb867685a411b7cd8049042caee3249e321eb98fa64084622cda0866cd871e1139d62104810a6b787f61fe9e2278688160178aea1b08efa390811a67d897296fa4760918845046c08a066816d03cd63658c88a24ce40871338b0a19a8499012de32016805278b804a0219d6210884166b7825e726408778b8ba21eb808697da5fa1139f1e78a8ac62c39d0a7868b161159e360d886966cd809603c81130f19de613f84e60849b5d03ccc522e88112767408778b8ba27268ade1119ade115844e6cd9d0a03c9e2a31483b20a5808678640f372684466b7844e7428b221159b362b78ba21eb836a0a8811a7888c562058c1203c8fd50dacade2e8808678682961fc8c567884087017835d012de3278b8ba201487ae67d836a0e49d620d984226b7981e78a8aca2c59f1e786935e021804a50f83f26039de678d84e632b9dc90e4d9f678b8ba201680521eb844e742839678a8aca31483ca02182966b7803e0e49b3606381020684397016844e742808e0d880521eb981e2be9ade0e19f1e00f807e7869b5e1a584566cd818e040814638f8e023c08dfe77186ca07283c278d9dca13b9de50dad9f6726836a0e59d090a5c7f21158296788439778c83ae78b841675880462b783920d79b350e4c456016436b78b9c9a105806a758408767d8086786421377281b71b28cae928411b32687621bea5ea16e80f901ac44e016c11a01a83e60169b69068ddc695d8145046de2e7698212068406b769806a046a60606d43177c79e1906dc43206bcb0657287dd046dda678b811a068c43a6b7411b78b806a67d9da60a981a2788811a11e9d0a6079e2a3e58f76274411b78c9f1e04641a367d80521eb87f2786811a78c847a742840a6079e29046de1a2b699f601487ae6079e2a0fb80874d789028e98085044ceae03ccf7e2f8406b67d80520c59b6a7699c9a0f480461eb87f61fe9e2278681ae2ba872e1b0882a3c38e3219580de6cd808e01a409325b8311015df9e1c083867c7871e3508cee01f9e1a78d8cd26d74053024805201580f29819c9903cd90263e836a0688062054811278a811a04382ca20e9d6203c9e2206d8c7e0b5873a8a7877d06dcad67889b3678c8c5a2059e9e3f68fb606d83de58b88be77941b72c58b6e1c7963d044cc922bb811103cc36a0688062054810e6cd811a20e9d6229798fa6408c960e480f206d88da78a99929979e1a119805e7428b1e1499f150dae606068806220e8829068e60606842971749b3506dcc960448151068dc9a06d9e2a2b588360689e2267d81f263e99024d693560a5877201e8b020aea2d61c3a1d10a5c73629782d60da853631f9e1a78c8b162db8fb23bf8902223933106dc39607c40db38a80d9068d9f672681f21278bd6297885232581b623888da1c7870a0689d620e59e2a2b582962ff849240d9b366649e1a1dd898e1199d0a3f0840a31a919e964429767d839678a82962bf999278d8dba7868a22997810e05480726d78ae630f95d10a5d8fa64082962fe439763e99023b382977ce82da6f741f3981805b7cd8829015c05201580620a5980e0549f1e78d963e58b9e1a1c782620819b5e23f839e01681f10a5c39672640f301898fa640839278a83de0ec9de6742828691d80a60a580f22cf874a15189890e5de2e018883a5a74393326876223843430a180f21d2875e3eb431778b9da610b9c990b5c3960a2c88e14f40570148056097d80e371421320882a506fc2124ee405778b80520249c9a01581bd01ac476742405772699f678b841675880560eb8201015de2e7268416758845a78c8ade67d8a5e01a871e0979e2220e807201e9b5e786828a78a8056021428b20e807a786871e1169e3232688da2048ba2115844e6cd9d0a1789dc60f58ead097c71e1059d621169e3201184566cd808a06680de3888eb277182031139d0901ade2e2b78a5e0809e2220e88e201c807a6d79e1a0158069080c202786807a20e42030d09e2e1ee95fd06ddc9a67d98fa64088360eb83da3269d0a77988da23884622cd875a10a870a2628d6e15181b696d84661178629021cc52774406b3138c9a3229e2a78c873277440530a28052786806a021a29a1ad41eb2659d09021c052786828a07aa29a02141eb0149e1a01a828a6da9ade2c0871e72699f610490367589e322ef84567cc8ece6cd8c4e78a88362b58b164b1a5562db406b78b80527869ade7c7825d014dade01482d601a81ea769843a9769e2d07ac2d601481ea0f99e2d07ac2d6014828a6b7820207a9e221d8875e78a842297e9d622c38cfe1139e360749d0a23f9b5e13f9de635e83c61c1962507ac42297d9d6278a84566cd810207a42d76da9ade0a280520979e2e726809229781061049d622ef84563b39b3678a81ea7888c961d281a223641eb06483e9068c45a05e87dd014c6ae0a29ade67d80527699b6a10e9e2e2319a8231381a22ef8b060db8772) (ReplayFast.packedGroup 6 0x12f93e9151ca867d988d511ecd7a1ffa0662bc84790a2e0726a8418f0a2818e5dd88865ea454373f99a60f69c2914fd2d24d3934a54b92fd14dc3aa66245271d38b99146ca3628c81d1129c88e12944f38cf822662044df00094bd134c61a83f44a72289579086d85633b878a3469aa284fa5f6086404f2a7804d126cf5a42e44930dea16d092c626092448320a88226da447b275a08511dc4de155446f6bd9ac63539b01111c706779443b97192e910cc5422a040df01d80dd0f4c57e0f443e716083e50d0c8fa0d0438b2af8389069c1a6173442f0f2882d10aca5a1ec426309889b9061c186010a399104da7e1f784250b9c20e05382e5102c4ae2a2440774683ae68743ef0588712391813e56142d34ec9ffe26142ab83682d1027c6f221b8a4226d822605893b2261a2ba35289f9001c2c200180262c440070b08b120aa8006008809e03643eb18486890f9c2623e7857659e43d725e93890b4c2d2973967d0b4c6120f5424b09282d10f5c60e54843d3342a2210f3d4f6507809a52f43b717e885d0e8cf9e1de439f651993e0ec99390e5c39603280d252a43974e980d64bd43932c692cd0e3cab2512436b27696150d9ccf28109fc90d8c1be4fa42935be829221f885a5b6435f2fca2d50d0c2c628b432f01b876902ac0fa88989d602a87690c5c2c219043131a986aa24842fb115893e0dd84529684097025838d0aac01a92d42a38f782ed084c2120bd429768c9aca23f9ad90a4d6e2215970d0a1ccd681c42837249ad21049d59097ce1e68f41f705281f68e3423f22395e1084c2f20b08359079c0ce65641cb028901906dc46a83341b308f832d06bcdc6068c50a3cb404f2ae86aa17f804d064dd3e778841671d418f227853505bd33657f80ce50d41470519e161cd99e5051c72a1cb99e9041c106789411b65e99ee10599ad03cc0f21b441136cc9a261119b15041dc921059d5903cc0f20ec83ca65e41036c584166c940f372499ea0eb9d05037d81e0e185b291340db8999edd02be5ba0b88a75024ccb6138408f0408091021cbce37a406b2f09211017d33a4b980d64e5405b256884d015cb3635c80ad014c0a60188341013c6a60be404b0b68a2d00fc05a012806a31f804e0f98b0667d805678a803e0f28b5d00fc05a012806a31f804e2c1805678a83e667d80521eba6066b7810600f8466742808e01787ee78881a61cd814638980dd017c0521eb805a012806a01383e667d8c7e2c1805678a84660369d09015cb2a015404f012805a01a8c7e63e9902726804e2a6805e67d846674283b278a8aee25c8d8a759876635b898a0219d622dc80620a1405f72683ae2d7404f726806a012805a014804e67d80f20219d622dc84667429c9a1fa84726cd811278a8b1e01792b67c541132ec8c7e2bb8b2a97989727458842312404f726804a016806a014804e742811278880867588b7202380461eb87fa7868aea1cb86c23c38e32037819a134411372680f301a80521fd9ade0219d89022df1e203406b014805a0129e2e01a9e2a03c808a6b7410b1119add03ccaca1eb845a75883662e981b272680f26039f1e78d9e1a1a584667428b1e04440f306c9c9a1eb80f267d84667428b1e7c79e1a6039e361199d0a1169d622c2846e6cd9f163ab8efe1b281e617540f306c9c9a1eb846674280f278889d23ec8efe240831503cc7ae1fc80db1029e1901ade2e012805a01a9ade016804a022c45a20c4087016845a012406b78b981e06c9c99013c04a1198059012c05a01487ae78c804a01383e667d806a78a808674283ca0229ade041803e1029f027868eae1fb8e3a78881a6051409300f818e068408b2c599f61eb87f61fe9e22786935e3168ad21ae8901021c06a78a805a012804e0f999f601487ae9819f1e6b79e1a4d781062b49ca2063831101ac05a012804e0f999f62c19e3201487ae6079ade0e19f1e041803e01f9e1a6d7869601a9d620d98baa0219d0a2c8808e0228eae7c083c277985021399e367728ae206d408b0d986963bf8dfa1b281ca0f39e35021c04e012805a2c1838601f9b5e00183e667d981e6b7803e0418c9201487ae1189f42821a5de6cd859e1c7808a0649de605182660368e3d01ac04e06b8049013c04a78c805a0149c9a0219e2a01a9d0a0139b361159d621049ade1fd87fa0179e227868f0a316872a3ee8691013dc9a0219e2a01a9d0a0ec8ad60129e320149dc63ab8efe0179ade013835d017cad61eb87f61fe9e22786805e0ed406b78c808678a9c9a2b5804a01680521eb806a75884126b787f61fe9e22786805e1ca86c23be8f720244087726804a78c805a01487ae3248aee0429d0a0469d621049ade1fd87fa7889e1a05b99f625ca25e021a5e60a88b0a1269b3619c88162a180f105bcaea01783ae023872e4af9d9d046c052016804a726810a7428c9278c87ae1159b36025811a6b7810601381920518e3e38d8e023909dc605b82a20eb881220599f6788876297a875a19d82a9)) (q (ReplayFast.packedGroup 6 0x84d429f0058b8109fc0167e0426b0058319088c0162b0420b159849e17941e711081e667783aa66741e70f683ae73e41bf06f9cb61039d7906fc4421079c4106dc1b60f7886506ddc160f19c7504cc4421129a59042c54208883c214d40df037840e2dc40df726841a69b40bb02d9c9a69b844a73040b702d810a78b40b7110843e6be406b61d987a28b405b01a805a02d886221d97a902dc36201ace5601a887221e93b501ace564eb88a25e3405b5f281be2239791013ce060d4805a15140430d48a8500ec33a957403710f9c4100cdaa257087c60e1402716b96b27eba0960818a2a018801e0e1a60684c401700586a233e8269005c042005802622e85cd009c0260058a5e06d804e02d804200c92ca48890c24ae809a131926a1c688aa2df912100cc0260058a5e06d80b601080324868d06026a4c647a90ea22a8b7d00cc026005803229780b601090b2366809a41290927df88aa8038b7e41b403300992823b8911d009c1b602e804e02d915e44d91627f185fa4138ef23289071005c1b602e804e02d8016457913645291621ea9151005c1b6013801600d8032009806a4ab922200e89c6430406b06d806a47e9f22480406b06d804e01086a2181806a037a4d204c83a642985ea25140df02e81e6037406b01086aa1a988520c488269428c3211c806a76e41e7146a42106dc0162a78386009803600c801664185a602e804e009803600c801664181b61a8804293481e61f385e20b380162a7838602d9dce191803e0979c2e09f991642c80c62e741e707c80320058a9e0e1841106dc0162ad80322a7815210e8bfa132880504cc0b64ac92a648792b902ec0ba00c8016054802600d99062ad8a9e04c8bfa188880504ce5720cc8336047802600d803200599060848592371411f0b0833a0bb40bb01080ba22a825102ec0420b0851602e40ef40285a502ec6a2010a4d201a80ee02e8132175820903be4be01040bb1a8804e1aa82ce200885296b803e17a84b5013cd9e0109d161a8801600d803200980ba934990601a804e6ec804229486aa23c804a201404f0108abe31181b601340bb02e989a0379d160058aba00d8abe00c8a9e009811e03b89ca24fa0ce641815211a8805047c0b60109296457921a0478fa247540ef02e989a0379d16010801600d803200980ee41c913645584a61748f9a3bc833e3e88bad03bc0ba62680de269851a367804229488f21aa8a2e0ac8abe311804e209a0ce055885217b958a29940df02d83224aa40bb36780422ad8a9e7bc8dbe2fe80422ae8abe1a98a9e17f88cd02dc1e60c781e60bf80b6037923e02e925e221829e03384be005802603b86a200c8a9e42586b267f83860548601037c1e6515804102ec0b6079804251590a502dc1e601080b602e902a43040bb02d81e60c784be00580260bf80ee0a780421a89c4640a9812125924d02dc1e601086a2934891a12f801600981e60bf80ee0a786a2037908e42480821ac9a0602e80b5037c29e26a851a29a8f9a3bc8e4e03742ff01086a21f540df0bf81e6037838a44d42ff0a789aa07980de0bf908a0c791ea9958f827c3a33d0bfc9aa181861654a904a3758bfe209893e21481560bf8a710a7c1e612f80421a89456441829e4329c4640a831e146a422448429f0e281e70108ab61a98a9e0c98bfa07987f612a831211c84be037806a04ca2820c481560a785ea769429f42290ea48484d648041e72ad8a9e0c98bfa24680de1a886aa0b3880221490de12d891a12f8ab62a783260378bfa0b3821200c86aa1a88802214804222990de0a7841213f8cee01a81e50a7c0de13341e7079829e020906e4308a3226785fa17a8ff10a7c62a43f912228c97e20a7462b6d1862a4ae928e28c829f17e85ea0a741e717a81e518acbd629c8f8e3fb869e31c44b701091fa480922228ca42244d832a35491ad0c9c32610ec0162a7838612d4327037806a12f804204c935a0c98b4e229820b00f85ea42290ea4849202478843a79d41e7005802603b806a010910642992ae48f820a07991ca3548359188cc9631f8825180c0321048c9612d45170cd9461037c0421aa86a6145935a0379cba1fd85b2942867d037c5164d6802600d8032005990603785a6178c0421a987f612a84720c4451717880362ae8abe2a785b233b8516138a121145c0162a781ee19c838614545e30bb8cee814451700c841112fc042294984a2ae803614544b70c284be10944372779f4636142cf01086a21aa82cd01ac06a12d84b242242a710d82a674a841e770451713885b60818cee14545d700580362af818628045d31468a6d173cc32209433f17c833d16ecb86431455b2608559090c6a2664824116acbf272e44370a9840210d9d81169d6aa1699cc21079c49169c40e1109d81126dd120eb9a110a4c49a0a4458f64d9a6e0f89af5155c41e6c444df1379a221129b19137c44210f9a2d097ce1e68d825d12fc45a115893d0dac36a4d342d713794f5063c18e0b5939e) (ReplayFast.packedGroup 6 0x2fd5de22195e1027de1a7889ade13e99f5019de4278e99fa13e9ae500cc8ba1158c3204887de3294027367863e80283a68338bf610a401731c919e29c40072c1836e0b69f3a69582fe7cf4003005941e00194fa3678002049811e36f87f60944003000800653e8016507862e522802605d84da4bc94ce53d84ae21d89a629c8f9a3bc86661619445009c016507800653e862e17a9489005d10e00194fa005831e907401700194fa00590de53d948a367a64605085ea10292f1005c00674594f9001c006507a1ba4a081423e080260739e863fa8001001c0165228d9217e800652f803228d92f296c89260ca8f820508f3a7f082563748942354863253385de5144033000a07e0508dca00080ce0ce801652285fa86c904e3bca2be15c9eea53d40073728016522910e444910a00c8002033833a00e811e881831201c814a529800617a84ae036847e11a9d2267083f602f80d20308186121848e07181d64c58e0a768403306292f2005948a17e8aa27a14017372809e0198032077814253d8016937941d077cdca019803289181ce5074033443828672e8cee20685b22fd81ee84f8b2e00c8b36749406744380660278a5e19182d5005d10e00541cf0098dca073948a7c8809d073d2f253d8d9a1818489009cdca009818b19494dd009c18a009821e06241af7c88081062dfea00f800219481ce17a973e5c89f2255540ef081a1a616d8219033c00203393fa46f931e86e8fea05040cf02780024e193fa4fd80ce73493864fe9fc64108f7a34192f27b086e22b393864fe9fc64129f7e4bca00e4c7803a077858a26d90423b1a04640f8f4a17ea2d202080ee4ee8a3a3b489061afa07e05083d208b842e09d40ef4e193fa7f1904a7df92f2803931e00e81fa95c807242a814a0cf40cf000833a0d3931e4bca1024d1409f00083527e8835603f809e4fd94f6098977d027c0027e883528e88a867e5896203b8852263835608580ce02783ce53e94de50788aa36694ce40f90461bc8f4a3d19e7e27981ad033c00208583528e88a867e5896203b898e0d593fa4bc80824c788e603340ef958a57226f88221fd80ed033cd062918002026822636693ba41088aa27c8f11027c00208583522a180ce026809e54b97b622a97d5033c0ce0d49f9625880fe8e8835606289be1b7957a567813e1ac8e5e6ba42170d49f9625880fe0d593a25299782341a4c6559818a26f41af06b8cbe371a0520bb82ea1fd81de3b494bd06bc53a24294be07782ea29282f5062c3527e589627e8818a96695ad062c3527e5896296683527e58a8622a885226380fe8e89fa256c959e559958e34188e603384d2050822e2e7894d028c31295840034a8823a02897aa19180025fd806772e881a16c829e1ce937d006c0a208581ae6da821608e80a296b95a206297fa00687527c6845a115861211483a9006c0a208581ae36ea0521578dc6057845a1f7844e1158da60bba65e168801a3b3964e019805a23741af6a081ad085c23a07dc3c270e41ef33c8cee0bf8db9062dd1608e40a308e818a16b81ee4a8834a081a0965ac9fae07d95828eba49602980a228585260f0822a593418b08e92a206280170b083360b98015062d5a253a823a19497de0858566165964e050860a06293e9085d4ea56882260ad81ee08e867e17b83023a2a046085861a05042174fa94ea19497de267849507bc23a07b821e00941ef08e94ea07b84a6148822e0858652958830e0ba97de56883da0ac82c6814899e182a24e33b8ce23a297f6138a0463b18d0a15f85c609e8532282866a1728265085d4ea12981ee08e92a208382165f79d1600597fa59393ea568860e15d8189129d4ea08e8142165a07a07bc23a0cd867256893ea1f897fa129814207b97f613c964d129c23a0cd95a219c87e25fea33e3a2a04619497de26793ea125c71659340270d2802510ec35a6f0433f06180d908ed72e76b833e568823a17d85ea133840276486365fe433f08e972e4a893ea12b85ea4f582c235481da0cf820e084814e236805a1339d9508ec1425cb85ea10e94ea15b85f208e95a24fa84ae8af8ee27f0a1b25fe863e1339d9110ec23a568972e8928a0211a9c8e769423b050823a5cb93ea12b85ea1e841f705381f5100c5ea23b43ff62f843a10083fe61a443b631840e616424b13f8249104c3520a843c30f08b0e0e1800a60684f61428f2e1f7803e10e84121069d3910ec3c22c3981a142824a00f83860028f2e1f785ca170880619c9d69099db4e0999b95104da9a1729ab10f7d9f666f841a64d43db1f7881d0f0cdc62c1a6060e1807e05743bf0e5838d0eae65e168805a6b89e021129e3d092c2f60baa6066068b0e873401700582490d9c0160d941f700581f5036c01603643a70058955060c01606042af00582ad0e2c0161e44363005a0410cfc0161e54333005a1c50c9c0168f141ff00581fd0c8c016477431f005a49d0c6c016176431300583bd06ec01606e42ff005a1d10b3c016))) (q (q (ReplayFast.packedGroup 6 0xf883b208b405b01680820f2821a65e4083702841e22c83e20ec9995016dc2272d83ca6604043010805a108844a74f405b6a1841e08c40437539ac21069de1009c1161148085000c0424b680024be8d9e41a805a4bd80824bba2ca4b587264b382c20099c89020c05a00092fa41a8a5e060869a0e4405b00092fa41a80d9010c00274592f9000c05a4b3906a010800203892f602080d206b408302092da010805a4b3800203885b24bd400302092da00083c21328481000c00201080824b6805a4b3861202392f6269a2aa4108f7a4b4a18a13492d5023c0824b683c22d98cee16c8289010c0824b6805a4b392ee7e8a3a201080fe4bd83924b7a03605488aa00092e62d6886a08294d9020c05a4b380824bb809a00084b2100405b02392ee01680f64b6408f41a80824b68626028408317e85ea023808228c89923fc84a24b4408f023891a4bd408f17e811e4b4405b37292ee02680ce01692d646f92f615c83b5016c05a81f92ed016c2c241a8d5288f817e4b9815605c8872531826e0208f8207f91ee4bd403f23d896625a8c7e2d18331006c20607340176da801614a96b236c80061eb9c3a1f78456113845a370962e624980a042982e608808e64740176da9c3a001a0520bb86720d284922fda0720c987de113845a58b803e2cc817a005847a6a840172d2800681482ee0d28352127a41e96b86462f5938e24486fe042853e00695125459d56005401b031801a59583ea58c403f07e9aa1001c0060168bbe03284563b381f26a087527cc81aa0a884122c0845a0d286761f7844e06385a235e803e58b877268388de0e341f313280cb0f080066da407785f82f22878dc1016c00607d404f619986228b403f111846e10f9c867328d4e72f400700181f219d9f369819669001c00600f804e124873a36e82fe2c1861a0a24007013803e1ce8dba1a08a1a28482e2001851d00fdf362a5804e36e8da2032a606147828a14482e201c82061a3868203a8c92325854a00fa66a0878d2207581661f68736584404f0139f3636c805a085a2d601d8829085e606309405b98183fd013cdb201382da132882298181aa0168a2e63e98be103988507ecd3a08d8b45013cafe01384ca2fe404f07e82ea2898a1e13a86827cd8afe40d8db22f9a2d611a821601385a2063821d07ec50a01c84ea7cd8db28b5806b07e98f9016ca522858a0e293805a62298ea01a840e62b41d70759bd508ec6ce09a423377884226ad422f6679996107998d063c8520168bc6063422b0bb82ca1f742270858385087dba26f4840e6dd421701f80760bd41036ca81021108215086d96e1079981085c5566ca41fb62f840e60d41ef2c18df1077c3e266a41d734f9ba6691840e9819b7906edd4a777841a1039abe9819c7d04cc13229840370a0803610681b906fdc366a1843e74f40df0379d5106ec40e69941ab2eea0b615741530d481522c9410706f8105054c352132824a120413304c9ac210f9c81048c44e048403700d9a91044c4de044400f00a800e054419f1039d69059d956103995104dc82210941276f79bfe1109b81047ce1a8aa40db36781ba36e40d30909c45032c4920ab40a3028a5ad030c37a32c8221026c03a7fa946a29780c2026839241a80d9026c0ca0309fea51a8a5e0349436433809a0369449034c0c282b803a7fa946a297811e03490ee03681a9047dfea82b80fa08540cb0309fea82b803a04792cd030c03a7faa0ae03080ca047c5ea07540cb7faa0ae03e803a51a930e4c292fe035a21219486da3f88081030d46a29780c2032933641d809a4d280db27382cd032c60680385827c38ee205940c318180c207b816218e9f0e3b880ca1608135032c60603081ee82b803a7fa946a29780ca273a28207788520fb95fd032c16218180da7ab96124f19625030dfea82b80fa00e946a29788ba93894568b18a7a26381fa181822608680ca03699f668380c2193819e0c140c33728916030888658940cb18180ca04799fa11a8125086c0fa020821a4d28aaa76a8396681421b840902e4cd41fb22ea2c67faa0ae03e803a51a81fa4c3930a02092fe76aa46d07ec8ba29e895a25480327faa0ae03e803a51a83460758c3220f8a2266f8a4e0f7840e8b5807666241ef82b803a51a81ee27381fa086917e0b3421b089860616084a2198a0ea3b88ee62819fc28118dd24cf892a24b939507ed1420b341ef7fa80fa29781ee07e80ca085c5ea67d41fb543963a026961907bd3d24c4a1024ce41df26c82260b486f20588d0226b41db32580b9075c34624c411f12e80ca673403b00e811e01c833a51a9f96258a32a7b741cf0e887b61de83e652341c77c7880e200a5da289823106dc9fe154419306481b670d844275341b7103841e720418b18798be63b841661a41774c9824e4ff416f0348685050c1da16f403300c812722e8c3293541232f281b604881e60f283f270441230798bca65d83c665a40db0d1816e026838d030d61654296122459431) (ReplayFast.packedGroup 6 0x6c87720aa806500ac7720f7802a6bf9aee6ba9a7a6bd8736065402b1069d7613e9d71008c02213285be003402301c84ea008804200b804603d802a017804e00d8c922e180fa0154037110840e0df803631f846604183b2737403710f840e132803611880b2014808e325884a43181b603199ba6508816016405303e806e02989d6325832e03a403703380fa00d827223080a232740370df80360ec9a71013c37e13283761168456113804e3248c962ef836201481b603e80c60e7991a205805a89e8cee157405b0219379014c9d602f404f113845a10f84420df84ca0138c9e02380fa230827222d83b269d404f2e181b603e9a1d00ac37e779840e0148376116844e013802a32781e62e180f900ac3763248bbe00aa471014c37e022819206f885232480a207781b9011c02e01084ca45b80821328cee72e8be60c88c960d8a22e031402f0088072014802e16d85ea779402f00b837e01685ea6b385a63508c4e3248c7e78c9e2a2c58ad60288b6a67d8fb20119db1016cd4231384561139cba32485ea6cd9e2a0259d09014c0220df84ea01c805a3258c9a03d807e064818a632810601783b210384420238052737407f01680f63268c96008837e13a80720dd804e017808e03e88c209c80b5013cc9a325804e03f405b03d80220df84ea01c807e110809201680aa32780561138405015c442103837e064861e66d80560eb9cdd02ac40e32480aa03240cf0339cda0eb99b1033c3e20ec998d032dd7e0f899bd02ac43e0df9f361634093110840e03e89d62e1809231f80a202a83761138bbe0d880bf35d940609f40ab0df9c39028c2721fe80a9024cc9e1169d81023c442023844e12683e20ec999d023c442103837e04183e266d407f00884ea01c805e779406f113a476632405f0df8c4e63e805e03e871e2e19e2a01b83b20809c3901bcb0a91d81ea6cd405f0df883667d8056056402300880438a0802f3259cb9008c02200b8c9232680427269e227c7981a97e9e1a2039ade06999f5010c02e0088c9a0109cb217a808100bc49e1328022017807200b85ea33b80ee16a855e72e8be60b3838a32589d630880e1010c38601f981a13280cd00bdc9a2468d427c7981a97e8386089807e032802e13985b614080da1dc804203481460a59605017c37a0dc836e463916645b891a461899228c85ea71a9c1614b8ff1008c0be726805e081820e72e8c9201b80220dc837603a9c3a0b881d6024816501bdcba017820602f806e70e805e02f82e26e0406f3248bbe0d880a203e89d60d9850635d404f03e804e04c88c209c405f01c80be01b810a01684ca72c998a7319c8616d811e6c7819a2059b820d6805e114845e023405f9609452017898216e411f1158462023c5a6324808d016c4663218059042cc9632680a216940ff3268c962148122022406f01b80f716d800d01bc0fa2e180be726891a13a84ca03f806e03d40ff03e88c209c81d903dc0aa08440e72ef9c3901bc0fa2e189d6132806e03a821200886ea327845a306861e0d881c9037c452115945102fd81a0e1807e02f40d37c780d201040db32681c20a640d378684fa1ef99f265388fe07440436839e126d680e6787402f6ad80426749dd600b84fa77640cf00385b608440bf0db832202f40cb7c782f20718c9672740bf1328211024c3ca6d8408313295ee4cb88762268082579816a577408b0648c967769c7a1039d4501cc566003404f3278d7a336856100bc4ca00b40432e18b3900bcc9a10d821100ac1e20d88b4609f401b02f932d003c4ca003802e004836e0dd879e4da801a064a502037400f032825a010808a033800e132807207b80de1149f1a0f6864a00a812a0248a2e0139de610f982101cc2f228583160b080768369ab9003c00e98187a62f983820b88072613828a36c806a0d740cb01080ce03280d28849819034cdc6033804206880cb04c8192003883a01c87a5010c0ce010408b03380ca010c0422fc80fd010cbf20108089032c0d203380da00e84ca03d8c923258bee2f9810a032a5fa58b83fa03740cb03287727c780de11484565148962880410b03d8bee3258c9229684ca09c82c203287721b182ba1ba87e6256870e2028db257a40f703d80ff371980e208819103dc4ca04c900a08440e30a480c5036c0d2033831a13282aa19080da82b8439036c0fa06d99d5034c0ce13290a20c682aa1909de9022c08a04c409336c80921444043325804204c8dbe3718b0e0e1800a2f340cf132936a07380ce03495f67fa84ca57b84ca56e831a42895fa9378431034c4ca4da80ce073a162034857a5c9831a42897425569fea91f9731034c4ca4da80ce073967a132831a428967e7fa9522858966e59c8a323f740cf13281ce127831a42880ce15a858654e84025b440cf85880ce15c951a5979646026a47e59440cf540840257640cb06d99e1031c0fa06d9a0d028c44e023dcbe70a83ca6624087592889a421408308f95ed016c3ba31f845a041805a)) (q (ReplayFast.packedGroup 5 0x14084f634e839a1568b45003c00236f8dc6142980e85f4003000801a0038c9231f8012008802a00b9356081813a0098be60e2402f2fc800d00acbee003401300880020818012147800e2bf879e00680623258c7e3248bf22f9a5020e28ea2400963e0098ccd004c0021668021003c5a6000801a0458022091859a92c896a25d800e0088002114844e166953e81a400f0b68ffd000c002132800e0d681260069f361328002003835a59a400f00882c209580de1698a5a095863213280020379452003801a8c582e22c284721188d529a08c92325802a167801100acc9214781fa1538afe00f9f3a03040131598142061807a0538772038801266f99f61039989004c3be17aa0ee20d8369003c01a043801294085a5000c00e006946a7fa8a96889803a132a0ae00a8c9622e9d9a00b810200c81b602680021db4033046821a110840e66d40030da89da035800100bc02a3268c9651a801a82b80ae8ec800e7fa8a9688984ca113802e00c81b6026836a02380f100cd9f61109a1d00ac01a51a8a4e2a18a7a254802a045803204b8bce012402b169801a51a8a7a2548a860b680224d58a4e3248c7e7ce80262fb8389009c95e256a229003c01a7fa84ca30ba682437800e16f81ce00981923258029006c03670e8452006a46625781da29e401b00d9fea00681da8a0401b00d803a51a8a5e132801a00083d60268176130401b00d9c3a00c845600e946a132801a02684c204f804221897da565824e5354043013a0ae1db80fa2769935006c03670e8032115803a51a84ca006a0ae03180fa06d8c96044804604f80426b7404f0448c9668a401b00d9c3a00c946a132a0ae00640475bc8162551401b21480fa006804605b886e5bc40475b588625b6404364c84426494037010803602e84ca011835a08a825d011c04602e82060138022091859a14784760af8afe0398221013c45270e40470dd9c39010c45670e40370b0a23e008402b2bf98e22a14023884800f002802202e800a37185020034023002981a169845a009845200884ca42882aa00a402f72f9caa70a998a2f79cc100adca67838442791400b002802e2fc802900bc022002981a13290a27cd86420aa9ca60679e0d00ad356096400b0038022002a5fa0a39a49002cbf2132800e3258c7e3248022313802e0db9f1e0e185020968772002a0521f7803600a809d00dc462117806606c82a900bc4ca008a1622fc8c9631f8c9270e845211582fa1f7800a04a9002) (ReplayFast.packedGroup 3 0x20048002120a60607b852a0008076201400300083c2002800620a400b0059f366da800700580060029f361f7812a003400b005800a001401300482a5005c3c216988220f080b9004cdc665c882274b8135002c3c2169801a005801e0b8850e14782da053814a004852a2fa87ea36c9f3e0d083fe19c8009007cf1e004801a1a08016053852a186801e0a282de36c806a7cf401b004966a19d8829005c01269f830a2fc8016003867646aa051004c00220a400f2fc82ee19d8015002ccb21388cf613b8239000c4ce00380022c1800a07ba60631f8c920db8be6057838a))))) (ReplayFast.packedGroup 0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z266:=zu 5 0 [1,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z634:=zu 12 0 [14,28,44] (by decide)
  have Z637:=zu 12 0 [8,28,44] (by decide)
  have Z638:=zu 12 0 [4,28,44] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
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
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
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
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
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
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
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
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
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
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1479:=zu 28 0 [30,24,60] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1648:=zl 31 0 [30,29,27,15,63] (by decide)
  have Z1649:=zl 31 0 [30,29,23,15,63] (by decide)
  have Z1650:=zl 31 0 [30,27,23,15,63] (by decide)
  have Z1651:=zl 31 0 [29,27,23,15,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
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
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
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
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2458:=zl 47 0 [46,45,43,63,15] (by decide)
  have Z2459:=zl 47 0 [46,45,39,63,15] (by decide)
  have Z2460:=zl 47 0 [46,43,39,63,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2643:=zu 51 0 [49,59,19] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2705:=zl 52 0 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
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
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3121:=zu 60 0 [62,44,28] (by decide)
  have Z3124:=zu 60 0 [56,44,28] (by decide)
  have Z3125:=zu 60 0 [52,44,28] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3323:=zb 0 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3397:=zb 7 4 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3401:=zb 8 0 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3420:=zb 9 5 (by decide)
  intro h16 h22 h29 h64 h72 h78 h84 h87 h90 h93 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u94 := (R u126 (R u90 (R u78 (zu 29 1 [25,13,61] (by decide)) 78) 90) 126)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30036 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 57 3 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1097 22),(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R Z1991 u110 110),(zp true [55,59,62] [] 0 0 (by decide)),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2789,(R (R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [11,47] [16] 1 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u90 Z1348 90),(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2176,(R (R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94) u128 128),Z2176,Z2176⟩,⟨Z2999,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z496 78),(zp true [31,47] [32] 0 1 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1579,(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),Z1579,Z1579⟩,⟨bk45.1.2.1.2.1,(zp false [3,33,51] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3322,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z3322,Z3322⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [7,14,26] [] 0 0 (by decide)) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨bk43.1.1.2.2.2.1,(zp true [31,37,59] [] 0 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.1.2.2.2.1,(R (R (zp false [5,57,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 62 2 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u22 Z1113 22),(R (zp true [11,19,47] [] 0 0 (by decide)) u84 84),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2044,(R (zp false [15,27] [40] 1 0 (by decide)) u16 16),Z2044,Z2044⟩,⟨(R u87 Z2831 87),(zp false [17,20,51] [] 0 0 (by decide)),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u22 Z266 22),(zp true [14,38] [16] 1 0 (by decide)),(R u22 Z266 22),(R u22 Z266 22)⟩,⟨Z1394,(zp true [14,31,35] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,6,20] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3052,(zp false [20,27,30] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [35,55] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R Z1621 u93 93),(R (zp true [19,41,47] [] 0 0 (by decide)) u84 84),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3382,(R (R (zp false [30,39,63] [] 0 0 (by decide)) u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z810,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u72 72) u84 84),Z810,Z810⟩,⟨Z1862,(zp true [31,59,62] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.1.1.1.2.1,(R (R (zp false [6,39,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [7,26] [32] 0 1 (by decide)) u72 72),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u87 Z1190 87),(zp true [11,31,41] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2061,(zp false [17,53] [46] 0 1 (by decide)),Z2061,Z2061⟩,⟨Z2872,(zp false [17,27,53] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨Z344,(R (zp true [19,38] [32] 0 1 (by decide)) u84 84),Z344,Z344⟩,⟨Z1430,(zp true [14,37,62] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,17,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3102,(R (R (zp false [20,53,63] [] 0 0 (by decide)) u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z596,(zp true [38,62] [16] 0 0 (by decide)),Z596,Z596⟩,⟨(R (R Z1674 u94 94) u128 128),(zp true [26,35,47] [] 0 0 (by decide)),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R (R Z2484 u110 110) u128 128),(zp false [5,20,24] [] 0 0 (by decide)),(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩,(zb 14 0 (by decide))⟩,⟨⟨(R Z907 u26 26),(R (zp true [7,31,47] [] 0 0 (by decide)) u72 72),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1890,(zp true [35,55,62] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2668,(R (R (R (zp false [15,17,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Z2668,Z2668⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨Z154,(R (zp true [7,62] [32] 0 1 (by decide)) u72 72),Z154,Z154⟩,⟨Z1220,(zp true [11,37,59] [] 0 0 (by decide)),Z1220,Z1220⟩,⟨Z2087,(R (R (zp false [20,63] [46] 0 1 (by decide)) u64 64) u128 128),Z2087,Z2087⟩,⟨Z2949,(R (R (zp false [17,53,63] [] 0 0 (by decide)) u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R Z379 u16 16),(zp true [26,41] [32] 0 1 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u29 Z1467 29),(R (zp true [19,26,37] [] 0 0 (by decide)) u84 84),(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R (R (zp false [23,53,63] [] 0 0 (by decide)) u64 64) u128 128),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [59,62] [16] 1 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1754,(zp true [26,47,59] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨(R u113 Z2521 113),(zp false [5,27,53] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 26 0 (by decide))⟩,⟨⟨Z997,(R (zp true [7,37,62] [] 0 0 (by decide)) u72 72),Z997,Z997⟩,⟨Z1959,(zp true [38,41,59] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨bk113.2.2.2.1.1,(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 52 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 59 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u22 Z1101 22),(zp true [11,14,37] [] 0 0 (by decide)),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1996,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z1996,Z1996⟩,⟨(R Z2810 u23 23),(zp false [17,18,27] [] 0 0 (by decide)),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [11,55] [32] 0 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R (R u90 Z1355 90) u94 94),(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R Z2202 u110 110),(R (R (zp false [51,63] [40] 1 0 (by decide)) u64 64) u128 128),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨bk43.2.2.2.2.2.2,(zp false [18,51,53] [] 0 0 (by decide)),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨(R u78 Z503 78),(zp true [31,55] [32] 0 1 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u29 Z1588 29),(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,51,53] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3327,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3327,Z3327⟩⟩,⟨⟨Z756,(R (zp true [7,14,38] [] 0 0 (by decide)) u72 72),Z756,Z756⟩,⟨bk107.1.1.2.2.1.1,(zp true [31,38,55] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.1.2.1,(zp false [6,17,20] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 34 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zp true [11] [16,32] 0 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R u87 Z1176 87),(zp true [11,26,31] [] 0 0 (by decide)),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2049,(zp false [17,20] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨Z2841,(zp false [17,23,27] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(zp true [14,47] [32] 0 1 (by decide)),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1408,(zp true [14,31,47] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z3073 u64 64),(R (R (zp false [20,27,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [37,38] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1646 u16 16),(R (zp true [19,47,59] [] 0 0 (by decide)) u84 84),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [5,17,23] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3399,(R (R (zp false [33,51,63] [] 0 0 (by decide)) u64 64) u128 128),Z3399,Z3399⟩⟩,⟨⟨(R u78 Z819 78),(R (zp true [7,26,31] [] 0 0 (by decide)) u72 72),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1875,(zp true [35,37,55] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2639,(R (R (zp false [9,20,63] [] 0 0 (by decide)) u64 64) u128 128),Z2639,Z2639⟩,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(R (zp true [7,37] [32] 0 1 (by decide)) u72 72),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨(R u87 Z1197 87),(zp true [11,31,62] [] 0 0 (by decide)),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2065,(R (R (zp false [18,63] [40] 1 0 (by decide)) u64 64) u128 128),Z2065,Z2065⟩,⟨Z2879,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z2879,Z2879⟩⟩,⟨⟨Z357,(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),Z357,Z357⟩,⟨(R Z1435 u26 26),(zp true [14,38,59] [] 0 0 (by decide)),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,18,23] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z609,(zp true [41,59] [16] 1 0 (by decide)),Z609,Z609⟩,⟨Z1678,(zp true [26,37,47] [] 0 0 (by decide)),Z1678,Z1678⟩,⟨bk113.1.1.1.2.1,(zp false [5,20,51] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 14 4 (by decide))⟩,⟨⟨Z960,(R (zp true [7,35,37] [] 0 0 (by decide)) u72 72),Z960,Z960⟩,⟨bk45.1.2.1.1.2.1,(zp true [37,38,55] [] 0 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R Z2677 u84 84),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),(R Z2677 u84 84),(R Z2677 u84 84)⟩,(zb 47 4 (by decide))⟩⟩,⟨⟨⟨Z160,(R (zp true [11,19] [32] 0 1 (by decide)) u84 84),Z160,Z160⟩,⟨Z1254,(zp true [11,38,59] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R Z2097 u72 72),(zp false [23,53] [46] 0 1 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R (R Z2972 u26 26) u62 62),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [26,55] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u29 Z1473 29),(R (zp true [19,26,55] [] 0 0 (by decide)) u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R Z3234 u64 64),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [7,11,19] [] 0 0 (by decide)) u72 72) u84 84),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1772,(zp true [26,59,62] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 28 0 (by decide))⟩,⟨⟨Z1001,(R (zp true [7,38,59] [] 0 0 (by decide)) u72 72),Z1001,Z1001⟩,⟨Z1965,(zp true [38,55,59] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 54 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 59 4 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u22 Z1105 22),(zp true [11,14,59] [] 0 0 (by decide)),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2018,(R (R (zp false [5,63] [40] 1 0 (by decide)) u64 64) u128 128),Z2018,Z2018⟩,⟨Z2819,(zp false [17,18,53] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [11,62] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1360,(zp true [14,26,31] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk43.1.2.2.2.2.1,(R (R (zp false [54,63] [46] 0 1 (by decide)) u64 64) u128 128),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(zp true [31,62] [32] 0 1 (by decide)),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨Z1605,(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),Z1605,Z1605⟩,⟨bk109.1.2.1.2.1,(zp false [5,6,17] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3351,(R (R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z773,(R (zp true [7,14,59] [] 0 0 (by decide)) u72 72),Z773,Z773⟩,⟨Z1841,(zp true [31,41,55] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk49.2.1.1.1.2.1,(zp false [6,18,30] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zp true [31] [16,32] 0 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u87 Z1180 87),(zp true [11,26,41] [] 0 0 (by decide)),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2053,(zp false [17,27] [40] 1 0 (by decide)),Z2053,Z2053⟩,⟨Z2852,(zp false [17,23,53] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨Z309,(zp true [14,62] [32] 0 1 (by decide)),Z309,Z309⟩,⟨Z1412,(zp true [14,35,47] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [3,15,54] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R Z3077 u64 64),(R (R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z565,(zp true [37,55] [32] 0 1 (by decide)),Z565,Z565⟩,⟨(R (R Z1650 u16 16) u64 64),(zp true [26,31,35] [] 0 0 (by decide)),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2456 u64 64),(zp false [5,17,39] [] 0 0 (by decide)),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3417,(R (R (zp false [39,57,63] [] 0 0 (by decide)) u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,26,41] [] 0 0 (by decide)) u72 72),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1882,(zp true [35,38,59] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2647,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z2647,Z2647⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (zp true [7,47] [16] 1 0 (by decide)) u72 72),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u22 Z1212 22),(zp true [11,35,47] [] 0 0 (by decide)),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2069,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z2069,Z2069⟩,⟨(R Z2888 u128 128),(zp false [17,30,53] [] 0 0 (by decide)),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z365,(R (zp true [19,59] [32] 0 1 (by decide)) u84 84),Z365,Z365⟩,⟨Z1445,(zp true [14,47,55] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,18,54] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨Z614,(zp true [47,55] [16] 1 0 (by decide)),Z614,Z614⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [26,38,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.1.1.2.1,(zp false [5,23,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 17 4 (by decide))⟩,⟨⟨(R Z986 u84 84),(R (zp true [7,35,55] [] 0 0 (by decide)) u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨bk109.1.1.2.2.2.2,(zp true [37,41,59] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 48 1 (by decide))⟩⟩,⟨⟨⟨Z176,(zp true [11,31] [16] 1 0 (by decide)),Z176,Z176⟩,⟨(R Z1306 u93 93),(zp true [11,41,59] [] 0 0 (by decide)),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R Z2101 u72 72),(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u126 (R u90 Z2979 90) 126),(zp false [18,23,24] [] 0 0 (by decide)),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z463,(zp true [31,35] [32] 0 1 (by decide)),Z463,Z463⟩,⟨(R u29 Z1489 29),(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨bk45.1.2.2.2.2.1,(R (R (zp false [3,27,63] [] 0 0 (by decide)) u64 64) u128 128),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨(R Z3258 u128 128),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u78 Z708 78),(R (zp true [7,11,37] [] 0 0 (by decide)) u72 72),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1780,(zp true [31,35,47] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,30,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 31 0 (by decide))⟩,⟨⟨Z1005,(R (zp true [7,41,59] [] 0 0 (by decide)) u72 72),Z1005,Z1005⟩,⟨Z1975,(zp true [41,47,59] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨(R Z2755 u62 62),(R (R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R Z2755 u62 62),(R Z2755 u62 62)⟩,(zb 54 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(m.conC 7 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u22 Z1109 22),(R (zp true [11,19,35] [] 0 0 (by decide)) u84 84),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z2025,(R (R (zp false [6,63] [46] 0 1 (by decide)) u64 64) u128 128),Z2025,Z2025⟩,⟨(R u87 Z2823 87),(zp false [17,20,24] [] 0 0 (by decide)),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z247,(zp true [14,31] [16] 1 0 (by decide)),Z247,Z247⟩,⟨Z1383,(zp true [14,26,47] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,5,53] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk107.2.2.2.2.2.2,(zp false [20,24,51] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk43.1.1.2.1.1,(zp true [35,41] [32] 0 1 (by decide)),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨(R u87 Z1615 87),(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3359,(R (R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z804 78),(R (R (zp true [7,19,35] [] 0 0 (by decide)) u72 72) u84 84),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1853,(zp true [31,47,59] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 37 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [7,14] [32] 0 1 (by decide)) u72 72),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u87 Z1184 87),(zp true [11,26,62] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2057,(zp false [17,30] [46] 0 1 (by decide)),Z2057,Z2057⟩,⟨(R Z2866 u64 64),(zp false [17,24,53] [] 0 0 (by decide)),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u87 Z340 87),(R (zp true [19,31] [32] 0 1 (by decide)) u84 84),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1420,(zp true [14,37,41] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,17,23] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3098,(R (R (zp false [20,33,63] [] 0 0 (by decide)) u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R Z588 u16 16),(zp true [38,41] [32] 0 1 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1659,(zp true [26,31,47] [] 0 0 (by decide)),Z1659,Z1659⟩,⟨(R (R Z2460 u16 16) u64 64),(zp false [5,18,20] [] 0 0 (by decide)),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(zb 11 2 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,31,35] [] 0 0 (by decide)) u72 72),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1886,(zp true [35,41,62] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2659,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),Z2659,Z2659⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [7,59] [32] 0 1 (by decide)) u72 72),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u22 Z1216 22),(zp true [11,37,38] [] 0 0 (by decide)),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2080,(zp false [20,51] [46] 0 1 (by decide)),Z2080,Z2080⟩,⟨bk113.2.2.2.1.2.1,(R (R (zp false [17,39,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z374 u16 16),(zp true [26,35] [32] 0 1 (by decide)),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u90 Z1452 90),(zp true [14,55,62] [] 0 0 (by decide)),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,20,51] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u126 Z3189 126),(zp false [23,30,51] [] 0 0 (by decide)),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z618,(zp true [55,59] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1742,(zp true [26,41,47] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [5,24,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 18 2 (by decide))⟩,⟨⟨Z993,(R (zp true [7,37,41] [] 0 0 (by decide)) u72 72),Z993,Z993⟩,⟨Z1944,(zp true [37,47,62] [] 0 0 (by decide)),Z1944,Z1944⟩,⟨bk113.2.2.1.2.1,(R (R (R (zp false [15,23,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(zp true [11,35] [32] 0 1 (by decide)),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u90 Z1341 90),(zp true [11,47,62] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u90 Z2987 90),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [31,38] [32] 0 1 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u29 Z1573 29),(R (zp true [19,31,55] [] 0 0 (by decide)) u84 84),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨bk45.1.2.2.1.1,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3263,(R (R (zp false [27,33,63] [] 0 0 (by decide)) u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R (zp true [7,11,55] [] 0 0 (by decide)) u72 72),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨bk43.1.1.2.1.2.2,(zp true [31,37,38] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.2.1.2.1,(zp false [5,51,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 31 5 (by decide))⟩,⟨⟨Z1009,(R (zp true [7,47,62] [] 0 0 (by decide)) u72 72),Z1009,Z1009⟩,⟨Z1982,(zp true [41,59,62] [] 0 0 (by decide)),Z1982,Z1982⟩,⟨(R u126 Z2774 126),(R (R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R u126 Z2774 126),(R u126 Z2774 126)⟩,(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 57 4 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u22 Z1098 22),(zp true [11,14,26] [] 0 0 (by decide)),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R Z1993 u110 110),(zp false [3,20] [46] 0 1 (by decide)),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2795,(R (R (R (zp false [15,57,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [11,47] [32] 0 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u90 Z1349 90),(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2177,(zp false [30,53] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [31,55] [16] 0 0 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1582,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1582,Z1582⟩,⟨bk45.2.1.1.2.2.2,(R (R (zp false [3,33,63] [] 0 0 (by decide)) u64 64) u128 128),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3323,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z3323,Z3323⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [7,14,31] [] 0 0 (by decide)) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1807,(zp true [31,37,62] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 33 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 62 3 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u22 Z1114 22),(R (zp true [11,19,55] [] 0 0 (by decide)) u84 84),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2046,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),Z2046,Z2046⟩,⟨(R u87 Z2833 87),(zp false [17,20,53] [] 0 0 (by decide)),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z269 u14 14),(zp true [14,38] [32] 0 1 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1395,(zp true [14,31,37] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,6,51] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3056,(zp false [20,27,39] [] 0 0 (by decide)),Z3056,Z3056⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [35,59] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1625,(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),Z1625,Z1625⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3392,(R (R (zp false [30,53,63] [] 0 0 (by decide)) u64 64) u128 128),Z3392,Z3392⟩⟩,⟨⟨Z813,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u72 72) u84 84),Z813,Z813⟩,⟨Z1863,(zp true [35,37,38] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2626,(zp false [6,51,54] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [7,31] [16] 1 0 (by decide)) u72 72),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u87 Z1191 87),(zp true [11,31,47] [] 0 0 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2062,(R (R (zp false [17,63] [40] 1 0 (by decide)) u64 64) u128 128),Z2062,Z2062⟩,⟨Z2873,(R (R (zp false [17,27,63] [] 0 0 (by decide)) u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u87 Z346 87),(R (zp true [19,41] [16] 1 0 (by decide)) u84 84),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1431,(zp true [14,38,41] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,17,54] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R Z3103 u128 128),(R (R (zp false [20,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z599,(zp true [38,62] [32] 0 1 (by decide)),Z599,Z599⟩,⟨(R (R Z1675 u94 94) u128 128),(zp true [26,35,55] [] 0 0 (by decide)),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R (R Z2485 u110 110) u128 128),(zp false [5,20,27] [] 0 0 (by decide)),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,(zb 14 1 (by decide))⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (zp true [7,31,55] [] 0 0 (by decide)) u72 72),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨bk45.1.1.2.2.1,(zp true [35,59,62] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2671,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),Z2671,Z2671⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨Z156,(zp true [11,14] [16] 1 0 (by decide)),Z156,Z156⟩,⟨Z1221,(zp true [11,37,62] [] 0 0 (by decide)),Z1221,Z1221⟩,⟨Z2089,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z2089,Z2089⟩,⟨Z2960,(R (R (zp false [17,54,63] [] 0 0 (by decide)) u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨Z406,(zp true [26,47] [16] 1 0 (by decide)),Z406,Z406⟩,⟨(R u29 Z1468 29),(R (zp true [19,26,38] [] 0 0 (by decide)) u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨bk107.2.1.2.1.1,(zp false [3,23,30] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [59,62] [32] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1755,(zp true [26,47,62] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨Z2522,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u128 128),Z2522,Z2522⟩,(zb 26 2 (by decide))⟩,⟨⟨Z998,(R (zp true [7,38,41] [] 0 0 (by decide)) u72 72),Z998,Z998⟩,⟨Z1960,(zp true [38,41,62] [] 0 0 (by decide)),Z1960,Z1960⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 53 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 59 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u22 Z1102 22),(zp true [11,14,41] [] 0 0 (by decide)),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2006,(zp false [5,17] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨Z2815,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2815,Z2815⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [11,55] [32] 0 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R (R u90 Z1356 90) u94 94),(R (zp true [14,19,55] [] 0 0 (by decide)) u84 84),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R Z2203 u110 110),(R (R (zp false [51,63] [46] 0 1 (by decide)) u64 64) u128 128),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨bk43.2.2.2.2.2.1,(zp false [18,51,54] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [31,59] [16] 1 0 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1591,(R (zp true [19,35,62] [] 0 0 (by decide)) u84 84),Z1591,Z1591⟩,⟨bk109.2.1.1.1.2,(zp false [3,51,54] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3328,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3328,Z3328⟩⟩,⟨⟨Z758,(R (zp true [7,14,41] [] 0 0 (by decide)) u72 72),Z758,Z758⟩,⟨bk107.1.1.2.2.2.2,(zp true [31,38,59] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 34 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zp true [14] [16,32] 0 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u87 Z1177 87),(zp true [11,26,35] [] 0 0 (by decide)),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2050,(zp false [17,20] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨Z2843,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z2843,Z2843⟩⟩,⟨⟨Z300,(zp true [14,55] [32] 0 1 (by decide)),Z300,Z300⟩,⟨Z1409,(zp true [14,31,55] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R Z3074 u64 64),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [37,41] [16] 1 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1647 u64 64),(R (zp true [19,47,62] [] 0 0 (by decide)) u84 84),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [5,17,24] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3401,(R (R (zp false [39,51,63] [] 0 0 (by decide)) u64 64) u128 128),Z3401,Z3401⟩⟩,⟨⟨Z822,(R (zp true [7,26,35] [] 0 0 (by decide)) u72 72),Z822,Z822⟩,⟨Z1876,(zp true [35,37,59] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2643,(R (R (zp false [9,27,63] [] 0 0 (by decide)) u64 64) u128 128),Z2643,Z2643⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [7,38] [32] 0 1 (by decide)) u72 72),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u87 Z1198 87),(zp true [11,35,37] [] 0 0 (by decide)),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2066,(R (R (zp false [18,63] [46] 0 1 (by decide)) u64 64) u128 128),Z2066,Z2066⟩,⟨Z2882,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z2882,Z2882⟩⟩,⟨⟨Z359,(R (zp true [19,55] [16] 1 0 (by decide)) u84 84),Z359,Z359⟩,⟨(R u90 Z1440 90),(zp true [14,38,62] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z611,(zp true [41,59] [32] 0 1 (by decide)),Z611,Z611⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [26,37,55] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.1.2.2.1,(zp false [5,20,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 14 5 (by decide))⟩,⟨⟨(R u87 Z979 87),(R (zp true [7,35,38] [] 0 0 (by decide)) u72 72),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨bk45.1.2.1.1.1,(zp true [37,38,62] [] 0 0 (by decide)),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨(R Z2678 u84 84),(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),(R Z2678 u84 84),(R Z2678 u84 84)⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨Z161,(zp true [11,26] [16] 1 0 (by decide)),Z161,Z161⟩,⟨(R Z1278 u26 26),(zp true [11,38,62] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2098 u72 72),(R (R (zp false [23,63] [46] 0 1 (by decide)) u64 64) u128 128),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u126 Z2973 126),(zp false [18,20,30] [] 0 0 (by decide)),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [26,59] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u29 Z1477 29),(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨bk107.2.1.1.2.2.2,(zp false [3,27,30] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R Z3235 u64 64),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z698 78),(R (zp true [7,11,26] [] 0 0 (by decide)) u72 72),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1775,(zp true [31,35,37] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk49.1.2.1.2.1,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 28 1 (by decide))⟩,⟨⟨Z1002,(R (zp true [7,38,62] [] 0 0 (by decide)) u72 72),Z1002,Z1002⟩,⟨Z1966,(zp true [38,55,62] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨Z2734,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),Z2734,Z2734⟩,(zb 54 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 59 5 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u22 Z1106 22),(zp true [11,14,62] [] 0 0 (by decide)),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z2020,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z2020,Z2020⟩,⟨(R u87 Z2820 87),(zp false [17,18,54] [] 0 0 (by decide)),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [14,19] [32] 0 1 (by decide)) u84 84),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1362,(zp true [14,26,35] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,5,17] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk107.2.2.2.1.2.1,(zp false [20,23,51] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [35,37] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u87 Z1606 87),(R (zp true [19,37,59] [] 0 0 (by decide)) u84 84),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨bk109.1.2.1.1.2,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3352,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3352,Z3352⟩⟩,⟨⟨Z774,(R (zp true [7,14,62] [] 0 0 (by decide)) u72 72),Z774,Z774⟩,⟨Z1843,(zp true [31,41,59] [] 0 0 (by decide)),Z1843,Z1843⟩,⟨bk49.2.1.1.1.1,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 35 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zp true [62] [16,32] 0 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u87 Z1181 87),(zp true [11,26,47] [] 0 0 (by decide)),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2054,(zp false [17,27] [46] 0 1 (by decide)),Z2054,Z2054⟩,⟨(R Z2861 u64 64),(R (R (zp false [17,23,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z315,(R (zp true [19,26] [16] 1 0 (by decide)) u84 84),Z315,Z315⟩,⟨Z1413,(zp true [14,35,55] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk107.1.2.2.1.2.1,(R (R (R (zp false [3,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R Z3078 u64 64),(zp false [20,30,51] [] 0 0 (by decide)),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z579,(zp true [37,59] [32] 0 1 (by decide)),Z579,Z579⟩,⟨(R (R Z1651 u16 16) u64 64),(zp true [26,31,37] [] 0 0 (by decide)),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R Z2457 u16 16),(zp false [5,17,51] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3418,(R (R (zp false [51,54,63] [] 0 0 (by decide)) u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,26,47] [] 0 0 (by decide)) u72 72),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1883,(zp true [35,38,62] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨Z2648,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z2648,Z2648⟩,(zb 42 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [7,47] [32] 0 1 (by decide)) u72 72),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u22 Z1213 22),(zp true [11,35,55] [] 0 0 (by decide)),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2076,(zp false [20,30] [46] 0 1 (by decide)),Z2076,Z2076⟩,⟨(R Z2890 u128 128),(R (R (zp false [17,30,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z366,(R (zp true [19,62] [32] 0 1 (by decide)) u84 84),Z366,Z366⟩,⟨Z1446,(zp true [14,47,59] [] 0 0 (by decide)),Z1446,Z1446⟩,⟨bk43.2.1.2.2.2.2,(R (R (zp false [3,18,63] [] 0 0 (by decide)) u64 64) u128 128),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨Z615,(zp true [47,55] [32] 0 1 (by decide)),Z615,Z615⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [26,38,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.1.2.2,(zp false [5,23,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 17 5 (by decide))⟩,⟨⟨Z990,(R (zp true [7,35,59] [] 0 0 (by decide)) u72 72),Z990,Z990⟩,⟨bk109.1.1.2.2.2.1,(zp true [37,41,62] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 48 4 (by decide))⟩⟩,⟨⟨⟨Z182,(zp true [11,31] [32] 0 0 (by decide)),Z182,Z182⟩,⟨(R u90 Z1335 90),(zp true [11,41,62] [] 0 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u126 Z2983 126),(zp false [18,23,27] [] 0 0 (by decide)),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z474,(zp true [31,37] [16] 1 0 (by decide)),Z474,Z474⟩,⟨(R u29 Z1492 29),(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨bk45.1.2.2.2.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R Z3260 u128 128),(R (R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),(R (zp true [7,11,38] [] 0 0 (by decide)) u72 72),(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1781,(zp true [31,35,55] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk49.1.2.2.2.2.1,(R (R (zp false [5,30,63] [] 0 0 (by decide)) u64 64) u128 128),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 31 2 (by decide))⟩,⟨⟨Z1006,(R (zp true [7,41,62] [] 0 0 (by decide)) u72 72),Z1006,Z1006⟩,⟨Z1976,(zp true [41,47,62] [] 0 0 (by decide)),Z1976,Z1976⟩,⟨(R u126 Z2762 126),(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),(R u126 Z2762 126),(R u126 Z2762 126)⟩,(zb 55 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 62 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u22 Z1110 22),(R (zp true [11,19,37] [] 0 0 (by decide)) u84 84),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z2032,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z2032,Z2032⟩,⟨Z2827,(zp false [17,20,27] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z251,(zp true [14,31] [32] 0 1 (by decide)),Z251,Z251⟩,⟨Z1384,(zp true [14,26,55] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨bk43.1.2.2.1.1,(R (R (zp false [3,5,63] [] 0 0 (by decide)) u64 64) u128 128),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨bk107.2.2.2.2.2.1,(zp false [20,24,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(zp true [35,47] [16] 0 0 (by decide)),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨(R u87 Z1616 87),(R (zp true [19,38,55] [] 0 0 (by decide)) u84 84),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk45.2.2.1.1.1,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3372,(R (R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z806 78),(R (R (zp true [7,19,37] [] 0 0 (by decide)) u72 72) u84 84),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1856,(zp true [31,47,62] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.1.2.1.1,(R (R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 37 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (R (zp true [7,19] [16] 1 0 (by decide)) u72 72) u84 84),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u87 Z1186 87),(zp true [11,31,35] [] 0 0 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2058,(zp false [17,39] [40] 1 0 (by decide)),Z2058,Z2058⟩,⟨Z2867,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Z2867,Z2867⟩⟩,⟨⟨Z341,(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),Z341,Z341⟩,⟨Z1421,(zp true [14,37,47] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,17,27] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R Z3099 u128 128),(R (R (zp false [20,39,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z589,(zp true [38,47] [32] 0 1 (by decide)),Z589,Z589⟩,⟨Z1668,(zp true [26,31,55] [] 0 0 (by decide)),Z1668,Z1668⟩,⟨Z2479,(zp false [5,18,53] [] 0 0 (by decide)),Z2479,Z2479⟩,(zb 11 3 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [7,31,37] [] 0 0 (by decide)) u72 72),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1887,(zp true [35,47,55] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2660,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z2660,Z2660⟩,(zb 44 4 (by decide))⟩⟩,⟨⟨⟨Z139,(R (zp true [7,62] [16] 0 0 (by decide)) u72 72),Z139,Z139⟩,⟨(R u22 Z1217 22),(zp true [11,37,41] [] 0 0 (by decide)),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2081,(zp false [20,53] [40] 1 0 (by decide)),Z2081,Z2081⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,51,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R Z375 u16 16),(zp true [26,37] [32] 0 1 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u90 Z1455 90),(zp true [14,59,62] [] 0 0 (by decide)),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk43.2.2.1.1.1,(zp false [3,20,53] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R (R u126 (R Z3205 u110 110) 126) u128 128),(zp false [23,30,53] [] 0 0 (by decide)),(R (R u126 (R Z3205 u110 110) 126) u128 128),(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(zp true [55,62] [16] 0 0 (by decide)),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1745,(zp true [26,41,55] [] 0 0 (by decide)),Z1745,Z1745⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [5,27,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 18 4 (by decide))⟩,⟨⟨Z994,(R (zp true [7,37,47] [] 0 0 (by decide)) u72 72),Z994,Z994⟩,⟨Z1949,(zp true [37,55,62] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨bk113.2.2.1.1.2.2,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 51 2 (by decide))⟩⟩,⟨⟨⟨(R Z191 u84 84),(zp true [11,37] [32] 0 1 (by decide)),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u90 Z1342 90),(zp true [11,55,59] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (R (zp false [29,63] [40] 0 0 (by decide)) u64 64) u94 94) u128 128),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u126 (R u90 Z2990 90) 126),(zp false [18,27,51] [] 0 0 (by decide)),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R u78 Z486 78),(zp true [31,41] [16] 1 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u29 Z1575 29),(R (zp true [19,31,59] [] 0 0 (by decide)) u84 84),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨bk45.1.2.2.1.2.1,(R (R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3317,(R (R (zp false [27,39,63] [] 0 0 (by decide)) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(R (zp true [7,11,59] [] 0 0 (by decide)) u72 72),(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨bk43.1.1.2.2.1.2,(zp true [31,37,41] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(m.conC 11 (by decide))⟩,⟨⟨(R u29 (R u22 Z1050 22) 29),(R (zp true [7,55,59] [] 0 0 (by decide)) u72 72),(R u29 (R u22 Z1050 22) 29),(R u29 (R u22 Z1050 22) 29)⟩,⟨Z1985,(zp true [47,55,59] [] 0 0 (by decide)),Z1985,Z1985⟩,⟨(R u126 Z2777 126),(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),(R u126 Z2777 126),(R u126 Z2777 126)⟩,(zb 55 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(m.conC 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u22 Z1099 22),(zp true [11,14,31] [] 0 0 (by decide)),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R Z1994 u110 110),(R (R (zp false [3,63] [40] 1 0 (by decide)) u64 64) u128 128),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2801,(zp false [17,18,20] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [11,55] [16] 0 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u90 Z1353 90),(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2178,(R (R (zp false [30,63] [46] 0 1 (by decide)) u64 64) u128 128),Z2178,Z2178⟩,⟨bk43.2.2.2.1.2.1,(R (R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z498 78),(zp true [31,55] [16] 1 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u29 Z1584 29),(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u45 Z2312 45),(zp false [3,39,51] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3325,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [7,14,35] [] 0 0 (by decide)) u72 72),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨bk107.1.1.2.1.2.2,(zp true [31,38,41] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.1,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 33 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 62 4 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u22 Z1115 22),(R (zp true [11,19,59] [] 0 0 (by decide)) u84 84),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2047,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),Z2047,Z2047⟩,⟨Z2834,(R (R (zp false [17,20,63] [] 0 0 (by decide)) u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u78 Z282 78),(zp true [14,41] [32] 0 1 (by decide)),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1397,(zp true [14,31,38] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp false [3,6,63] [] 0 0 (by decide)) u64 64) u128 128),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3061,(zp false [20,27,51] [] 0 0 (by decide)),Z3061,Z3061⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [35,62] [16] 1 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1626,(R (zp true [19,41,62] [] 0 0 (by decide)) u84 84),Z1626,Z1626⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (R (zp false [5,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3395,(zp false [33,39,51] [] 0 0 (by decide)),Z3395,Z3395⟩⟩,⟨⟨(R u78 Z815 78),(R (R (zp true [7,19,59] [] 0 0 (by decide)) u72 72) u84 84),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1870,(zp true [35,37,41] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨Z2628,(R (R (zp false [6,51,63] [] 0 0 (by decide)) u64 64) u128 128),Z2628,Z2628⟩,(zb 38 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [7,31] [32] 0 1 (by decide)) u72 72),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u87 Z1193 87),(zp true [11,31,55] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2063,(R (R (zp false [17,63] [46] 0 1 (by decide)) u64 64) u128 128),Z2063,Z2063⟩,⟨Z2876,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z2876,Z2876⟩⟩,⟨⟨(R Z348 u72 72),(R (zp true [19,41] [32] 0 1 (by decide)) u84 84),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1432,(zp true [14,38,47] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨(R u107 Z2241 107),(R (R (zp false [3,17,63] [] 0 0 (by decide)) u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3104 u128 128),(zp false [23,24,53] [] 0 0 (by decide)),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z602,(zp true [41,47] [32] 0 1 (by decide)),Z602,Z602⟩,⟨(R Z1676 u128 128),(zp true [26,35,62] [] 0 0 (by decide)),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 14 2 (by decide))⟩,⟨⟨Z936,(R (zp true [7,31,59] [] 0 0 (by decide)) u72 72),Z936,Z936⟩,⟨bk45.1.1.2.2.2.2,(zp true [37,38,41] [] 0 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨Z2675,(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),Z2675,Z2675⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨Z158,(zp true [11,14] [32] 0 1 (by decide)),Z158,Z158⟩,⟨(R u87 Z1236 87),(zp true [11,38,47] [] 0 0 (by decide)),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2092,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z2092,Z2092⟩,⟨(R Z2970 u26 26),(R (R (zp false [17,57,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [26,47] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u29 Z1471 29),(R (zp true [19,26,41] [] 0 0 (by decide)) u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3211,(R (R (R (zp false [24,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [59,62] [32] 0 1 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1756,(zp true [26,55,59] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 26 4 (by decide))⟩,⟨⟨Z999,(R (zp true [7,38,47] [] 0 0 (by decide)) u72 72),Z999,Z999⟩,⟨Z1962,(zp true [38,47,55] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨bk113.2.2.1.2.2.1,(R (R (R (zp false [15,27,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 53 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(m.conC 8 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u22 Z1103 22),(zp true [11,14,47] [] 0 0 (by decide)),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z2008,(zp false [5,23] [46] 0 1 (by decide)),Z2008,Z2008⟩,⟨(R u87 Z2817 87),(zp false [17,18,39] [] 0 0 (by decide)),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [11,59] [32] 0 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R (R u90 Z1358 90) u94 94),(R (zp true [14,19,59] [] 0 0 (by decide)) u84 84),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R Z2204 u110 110),(R (R (zp false [53,63] [46] 0 1 (by decide)) u64 64) u128 128),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨bk107.2.2.2.2.1.1,(R (R (zp false [18,53,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R u90 Z505 90),(zp true [31,59] [32] 0 1 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u87 Z1603 87),(R (zp true [19,37,38] [] 0 0 (by decide)) u84 84),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [3,51,63] [] 0 0 (by decide)) u64 64) u128 128),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3337,(R (R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z767,(R (zp true [7,14,47] [] 0 0 (by decide)) u72 72),Z767,Z767⟩,⟨bk107.1.1.2.2.2.1,(zp true [31,38,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.1.2.1.1,(zp false [6,17,53] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,(zb 35 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [19] [16,32] 0 1 (by decide)) u84 84),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u87 Z1178 87),(zp true [11,26,37] [] 0 0 (by decide)),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2051,(zp false [17,23] [40] 1 0 (by decide)),Z2051,Z2051⟩,⟨Z2846,(zp false [17,23,30] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨Z302,(zp true [14,59] [16] 1 0 (by decide)),Z302,Z302⟩,⟨Z1410,(zp true [14,31,59] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨bk107.1.2.2.2.1.2,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R Z3075 u64 64),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [37,41] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R (R Z1648 u16 16) u64 64),(R (zp true [19,55,62] [] 0 0 (by decide)) u84 84),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [5,17,27] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3412,(R (R (zp false [39,53,63] [] 0 0 (by decide)) u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R Z828 u72 72),(R (zp true [7,26,37] [] 0 0 (by decide)) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1880,(zp true [35,37,62] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨Z2645,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),Z2645,Z2645⟩,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(R (zp true [7,41] [16] 1 0 (by decide)) u72 72),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R u87 Z1200 87),(zp true [11,35,38] [] 0 0 (by decide)),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2067,(zp false [20,23] [46] 0 1 (by decide)),Z2067,Z2067⟩,⟨Z2885,(R (R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z2885,Z2885⟩⟩,⟨⟨Z360,(R (zp true [19,55] [32] 0 1 (by decide)) u84 84),Z360,Z360⟩,⟨(R u90 Z1442 90),(zp true [14,41,47] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,18,51] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z612,(zp true [41,62] [16] 1 0 (by decide)),Z612,Z612⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [26,37,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.1.1.2.2.2,(R (R (zp false [5,20,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 17 0 (by decide))⟩,⟨⟨(R u87 Z980 87),(R (zp true [7,35,41] [] 0 0 (by decide)) u72 72),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨bk109.1.1.2.1.1,(zp true [37,41,47] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2679 u84 84),(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),(R Z2679 u84 84),(R Z2679 u84 84)⟩,(zb 47 5 (by decide))⟩⟩,⟨⟨⟨Z163,(zp true [11,26] [32] 0 1 (by decide)),Z163,Z163⟩,⟨(R u90 Z1283 90),(zp true [11,41,47] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z2099 u72 72),(R (R (zp false [27,63] [40] 1 0 (by decide)) u64 64) u128 128),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u90 Z2976 90),(zp false [18,20,51] [] 0 0 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z455,(zp true [26,62] [32] 0 1 (by decide)),Z455,Z455⟩,⟨(R u29 Z1479 29),(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,27,51] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R Z3236 u64 64),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u78 Z699 78),(R (zp true [7,11,31] [] 0 0 (by decide)) u72 72),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1778,(zp true [31,35,38] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 28 4 (by decide))⟩,⟨⟨Z1003,(R (zp true [7,41,47] [] 0 0 (by decide)) u72 72),Z1003,Z1003⟩,⟨Z1967,(zp true [38,59,62] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨Z2737,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),Z2737,Z2737⟩,(zb 54 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u22 Z1107 22),(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2021,(zp false [6,20] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨Z2821,(R (R (zp false [17,18,63] [] 0 0 (by decide)) u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [14,26] [16] 1 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1365,(zp true [14,26,38] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk43.2.1.1.1.1,(zp false [3,5,23] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk107.2.2.2.1.1,(R (R (zp false [20,23,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(zp true [35,38] [32] 0 1 (by decide)),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨(R u87 Z1607 87),(R (zp true [19,37,62] [] 0 0 (by decide)) u84 84),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨bk109.2.1.2.1.1,(zp false [5,6,39] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3353,(R (R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z775,(R (R (zp true [7,19,26] [] 0 0 (by decide)) u72 72) u84 84),Z775,Z775⟩,⟨Z1849,(zp true [31,41,62] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.1.2.1.2.2,(zp false [6,20,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [7,11] [16] 1 0 (by decide)) u72 72),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u87 Z1182 87),(zp true [11,26,55] [] 0 0 (by decide)),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2055,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z2055,Z2055⟩,⟨(R Z2864 u64 64),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z318,(R (zp true [19,26] [32] 0 1 (by decide)) u84 84),Z318,Z318⟩,⟨Z1418,(zp true [14,35,59] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,17,18] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3082,(R (R (zp false [20,30,63] [] 0 0 (by decide)) u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨(R Z586 u16 16),(zp true [37,62] [32] 0 1 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1656,(zp true [26,31,38] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨(R (R Z2458 u16 16) u64 64),(zp false [5,17,53] [] 0 0 (by decide)),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3420,(R (R (zp false [51,57,63] [] 0 0 (by decide)) u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,26,55] [] 0 0 (by decide)) u72 72),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1884,(zp true [35,41,47] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2650,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z2650,Z2650⟩,(zb 42 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zp true [7,55] [16] 1 0 (by decide)) u72 72),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u22 Z1214 22),(zp true [11,35,59] [] 0 0 (by decide)),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2077,(zp false [20,39] [40] 1 0 (by decide)),Z2077,Z2077⟩,⟨(R Z2891 u128 128),(R (R (zp false [17,33,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z369,(zp true [26,31] [16] 1 0 (by decide)),Z369,Z369⟩,⟨Z1449,(zp true [14,47,62] [] 0 0 (by decide)),Z1449,Z1449⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,20,27] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨bk109.2.2.2.2.2.2,(zp false [23,30,33] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z616,(zp true [47,59] [32] 0 1 (by decide)),Z616,Z616⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [26,38,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.2.2.1,(R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 18 0 (by decide))⟩,⟨⟨Z991,(R (zp true [7,35,62] [] 0 0 (by decide)) u72 72),Z991,Z991⟩,⟨Z1939,(zp true [37,47,55] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨bk49.2.2.1.2.1,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 48 5 (by decide))⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(zp true [11,31] [32] 0 1 (by decide)),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u90 Z1336 90),(zp true [11,47,55] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨(R u126 Z2984 126),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [31,37] [32] 0 1 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u29 (R u22 Z1521 22) 29),(R (zp true [19,31,41] [] 0 0 (by decide)) u84 84),(R u29 (R u22 Z1521 22) 29),(R u29 (R u22 Z1521 22) 29)⟩,⟨bk45.2.1.1.1.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R Z3261 u128 128),(R (R (zp false [27,30,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R (zp true [7,11,41] [] 0 0 (by decide)) u72 72),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1782,(zp true [31,35,59] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [5,33,63] [] 0 0 (by decide)) u64 64) u128 128),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 31 3 (by decide))⟩,⟨⟨Z1007,(R (zp true [7,47,55] [] 0 0 (by decide)) u72 72),Z1007,Z1007⟩,⟨Z1979,(zp true [41,55,59] [] 0 0 (by decide)),Z1979,Z1979⟩,⟨(R u126 Z2768 126),(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),(R u126 Z2768 126),(R u126 Z2768 126)⟩,(zb 55 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(m.conC 6 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1111 22),(R (zp true [11,19,38] [] 0 0 (by decide)) u84 84),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2038,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z2038,Z2038⟩,⟨(R u87 Z2828 87),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z260,(zp true [14,35] [32] 0 1 (by decide)),Z260,Z260⟩,⟨Z1385,(zp true [14,26,59] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk43.2.1.1.1.2.2,(zp false [3,6,17] [] 0 0 (by decide)),bk43.2.1.1.1.2.2,bk43.2.1.1.1.2.2⟩,⟨bk107.2.2.1.2.2.1,(R (R (zp false [20,24,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [35,47] [32] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1617,(R (zp true [19,38,59] [] 0 0 (by decide)) u84 84),Z1617,Z1617⟩,⟨bk45.2.1.2.2.1,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3373,(R (R (zp false [30,33,63] [] 0 0 (by decide)) u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z807 78),(R (R (zp true [7,19,38] [] 0 0 (by decide)) u72 72) u84 84),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1858,(zp true [31,55,59] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk113.2.1.1.2.2.1,(R (R (zp false [6,30,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (R (zp true [7,19] [32] 0 1 (by decide)) u72 72) u84 84),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u87 Z1187 87),(zp true [11,31,37] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2059,(zp false [17,39] [46] 0 1 (by decide)),Z2059,Z2059⟩,⟨Z2869,(zp false [17,27,39] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R u87 Z342 87),(R (zp true [19,37] [32] 0 1 (by decide)) u84 84),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1422,(zp true [14,37,55] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R Z3100 u128 128),(zp false [20,51,53] [] 0 0 (by decide)),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z590 u16 16),(zp true [38,55] [32] 0 1 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1672 u94 94),(zp true [26,31,59] [] 0 0 (by decide)),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R (R Z2482 u110 110) u128 128),(R (R (zp false [5,18,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,(zb 11 4 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,31,38] [] 0 0 (by decide)) u72 72),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1888,(zp true [35,47,62] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2665,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z2665,Z2665⟩,(zb 44 5 (by decide))⟩⟩,⟨⟨⟨Z141,(R (zp true [7,62] [16] 1 0 (by decide)) u72 72),Z141,Z141⟩,⟨Z1218,(zp true [11,37,47] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z2083,(zp false [20,54] [46] 0 1 (by decide)),Z2083,Z2083⟩,⟨Z2942,(zp false [17,51,54] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R Z377 u16 16),(zp true [26,38] [32] 0 1 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1458,(R (zp true [19,26,31] [] 0 0 (by decide)) u84 84),Z1458,Z1458⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,20,54] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),(R (R (zp false [23,30,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(zp true [55,62] [32] 0 1 (by decide)),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1748,(zp true [26,41,62] [] 0 0 (by decide)),Z1748,Z1748⟩,⟨bk113.1.2.1.1.2.2,(zp false [5,27,30] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 18 5 (by decide))⟩,⟨⟨Z995,(R (zp true [7,37,55] [] 0 0 (by decide)) u72 72),Z995,Z995⟩,⟨Z1955,(zp true [37,59,62] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(zp true [11,38] [32] 0 1 (by decide)),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u90 Z1343 90),(zp true [11,55,62] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94) u128 128),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u126 (R u90 Z2991 90) 126),(zp false [18,27,53] [] 0 0 (by decide)),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [31,41] [32] 0 1 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u29 Z1576 29),(R (zp true [19,31,62] [] 0 0 (by decide)) u84 84),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨bk45.1.2.1.2.2.2,(R (R (zp false [3,30,63] [] 0 0 (by decide)) u64 64) u128 128),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3319,(R (R (zp false [27,53,63] [] 0 0 (by decide)) u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z724,(R (zp true [7,11,62] [] 0 0 (by decide)) u72 72),Z724,Z724⟩,⟨bk43.1.1.2.2.1.1,(zp true [31,37,47] [] 0 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 33 0 (by decide))⟩,⟨⟨(R (R Z1093 u86 86) u93 93),(R (zp true [7,55,62] [] 0 0 (by decide)) u72 72),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z1988,(zp true [47,55,62] [] 0 0 (by decide)),Z1988,Z1988⟩,⟨(R Z2783 u86 86),(R (R (R (zp false [15,51,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R Z2783 u86 86),(R Z2783 u86 86)⟩,(zb 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 59 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u22 Z1100 22),(zp true [11,14,35] [] 0 0 (by decide)),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R Z1995 u110 110),(R (R (zp false [3,63] [46] 0 1 (by decide)) u64 64) u128 128),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2804,(zp false [17,18,23] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [11,55] [16] 1 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R (R u90 Z1354 90) u94 94),(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2201,(zp false [39,53] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨bk43.2.2.2.1.1,(zp false [18,39,51] [] 0 0 (by decide)),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [31,55] [32] 0 0 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u29 Z1585 29),(R (zp true [19,35,55] [] 0 0 (by decide)) u84 84),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨bk109.2.1.1.2.1,(R (R (zp false [3,39,63] [] 0 0 (by decide)) u64 64) u128 128),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3326,(R (R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z3326,Z3326⟩⟩,⟨⟨Z750,(R (zp true [7,14,37] [] 0 0 (by decide)) u72 72),Z750,Z750⟩,⟨bk107.1.1.2.2.1.2,(zp true [31,38,47] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 62 5 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R u87 Z1175 87),(R (zp true [11,19,62] [] 0 0 (by decide)) u84 84),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2048,(R (R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64) u128 128),Z2048,Z2048⟩,⟨Z2840,(zp false [17,23,24] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R u78 Z291 78),(zp true [14,47] [16] 1 0 (by decide)),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1407,(zp true [14,31,41] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨(R u43 Z2225 43),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3067,(zp false [20,27,53] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [35,62] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1636,(R (zp true [19,47,55] [] 0 0 (by decide)) u84 84),Z1636,Z1636⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [5,17,20] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3397,(R (R (zp false [33,39,63] [] 0 0 (by decide)) u64 64) u128 128),Z3397,Z3397⟩⟩,⟨⟨(R u78 Z816 78),(R (R (zp true [7,19,62] [] 0 0 (by decide)) u72 72) u84 84),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1873,(zp true [35,37,47] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨Z2636,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z2636,Z2636⟩,(zb 38 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [7,35] [32] 0 1 (by decide)) u72 72),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u87 Z1194 87),(zp true [11,31,59] [] 0 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2064,(zp false [18,20] [46] 0 1 (by decide)),Z2064,Z2064⟩,⟨Z2878,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z2878,Z2878⟩⟩,⟨⟨Z354,(R (zp true [19,47] [16] 1 0 (by decide)) u84 84),Z354,Z354⟩,⟨Z1433,(zp true [14,38,55] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨Z2242,(zp false [3,18,20] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3105,(zp false [23,27,51] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z608,(zp true [41,55] [32] 0 1 (by decide)),Z608,Z608⟩,⟨(R (R Z1677 u94 94) u128 128),(zp true [26,37,41] [] 0 0 (by decide)),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u49 Z2505 49),(zp false [5,20,39] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 14 3 (by decide))⟩,⟨⟨(R Z959 u23 23),(R (zp true [7,31,62] [] 0 0 (by decide)) u72 72),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨bk45.1.1.2.2.2.1,(zp true [37,38,47] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R Z2676 u84 84),(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),(R Z2676 u84 84),(R Z2676 u84 84)⟩,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨Z159,(R (zp true [11,19] [16] 1 0 (by decide)) u84 84),Z159,Z159⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),(zp true [11,38,55] [] 0 0 (by decide)),(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨Z2096,(zp false [23,39] [40] 1 0 (by decide)),Z2096,Z2096⟩,⟨(R (R Z2971 u26 26) u62 62),(zp false [18,20,23] [] 0 0 (by decide)),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z429,(zp true [26,55] [16] 1 0 (by decide)),Z429,Z429⟩,⟨(R u29 Z1472 29),(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨bk107.2.1.2.2.2.2,(R (R (zp false [3,23,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨(R Z3232 u64 64),(R (R (zp false [24,39,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,11,14] [] 0 0 (by decide)) u72 72),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1768,(zp true [26,55,62] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk49.1.2.2.1.1,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 27 1 (by decide))⟩,⟨⟨Z1000,(R (zp true [7,38,55] [] 0 0 (by decide)) u72 72),Z1000,Z1000⟩,⟨Z1964,(zp true [38,47,62] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨bk113.2.1.2.2.2.2,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 53 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 59 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u22 Z1104 22),(zp true [11,14,55] [] 0 0 (by decide)),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z2017,(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),Z2017,Z2017⟩,⟨Z2818,(zp false [17,18,51] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [11,62] [16] 1 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R (R u90 Z1359 90) u94 94),(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R Z2206 u110 110),(R (R (zp false [54,63] [40] 1 0 (by decide)) u64 64) u128 128),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨bk107.2.2.2.2.1.2,(zp false [20,23,24] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z512,(zp true [31,62] [16] 1 0 (by decide)),Z512,Z512⟩,⟨Z1604,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),Z1604,Z1604⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [3,53,63] [] 0 0 (by decide)) u64 64) u128 128),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3339,(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),Z3339,Z3339⟩⟩,⟨⟨Z772,(R (zp true [7,14,55] [] 0 0 (by decide)) u72 72),Z772,Z772⟩,⟨Z1837,(zp true [31,41,47] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [6,17,63] [] 0 0 (by decide)) u64 64) u128 128),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [26] [16,32] 0 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u87 Z1179 87),(zp true [11,26,38] [] 0 0 (by decide)),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2052,(zp false [17,23] [46] 0 1 (by decide)),Z2052,Z2052⟩,⟨Z2847,(zp false [17,23,51] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨Z305,(zp true [14,59] [32] 0 1 (by decide)),Z305,Z305⟩,⟨Z1411,(zp true [14,31,62] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk107.2.1.1.1.1,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3076,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z3076,Z3076⟩⟩,⟨⟨Z559,(zp true [37,47] [32] 0 1 (by decide)),Z559,Z559⟩,⟨(R (R Z1649 u16 16) u64 64),(R (zp true [19,59,62] [] 0 0 (by decide)) u84 84),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2435,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),Z2435,Z2435⟩,⟨Z3413,(R (R (zp false [39,54,63] [] 0 0 (by decide)) u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,26,38] [] 0 0 (by decide)) u72 72),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1881,(zp true [35,38,41] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨Z2646,(R (R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z2646,Z2646⟩,(zb 42 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [7,41] [32] 0 1 (by decide)) u72 72),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1201,(zp true [11,35,41] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2068,(zp false [20,27] [46] 0 1 (by decide)),Z2068,Z2068⟩,⟨(R Z2887 u128 128),(zp false [17,30,51] [] 0 0 (by decide)),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z363,(R (zp true [19,59] [16] 1 0 (by decide)) u84 84),Z363,Z363⟩,⟨(R u90 Z1443 90),(zp true [14,41,55] [] 0 0 (by decide)),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk43.2.1.2.1.1,(zp false [3,18,53] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨Z613,(zp true [41,62] [32] 0 1 (by decide)),Z613,Z613⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [26,38,41] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 17 1 (by decide))⟩,⟨⟨Z982,(R (zp true [7,35,47] [] 0 0 (by decide)) u72 72),Z982,Z982⟩,⟨bk109.1.1.2.1.2,(zp true [37,41,55] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R Z2680 u84 84),(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),(R Z2680 u84 84),(R Z2680 u84 84)⟩,(zb 48 0 (by decide))⟩⟩,⟨⟨⟨Z164,(zp true [11,31] [16] 0 0 (by decide)),Z164,Z164⟩,⟨(R u90 Z1284 90),(zp true [11,41,55] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2100 u72 72),(R (R (zp false [27,63] [46] 0 1 (by decide)) u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u126 Z2978 126),(zp false [18,20,53] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z459,(zp true [31,35] [16] 1 0 (by decide)),Z459,Z459⟩,⟨(R u29 Z1483 29),(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨bk107.2.2.1.1.1,(zp false [3,27,53] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3237,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u78 Z702 78),(R (zp true [7,11,35] [] 0 0 (by decide)) u72 72),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1779,(zp true [31,35,41] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk49.1.2.2.1.2.1,(R (R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨Z1004,(R (zp true [7,41,55] [] 0 0 (by decide)) u72 72),Z1004,Z1004⟩,⟨Z1969,(zp true [41,47,55] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨(R u22 Z2750 22),(R (R (R (R (zp false [15,29,63] [] 0 0 (by decide)) u16 16) u64 64) u94 94) u128 128),(R u22 Z2750 22),(R u22 Z2750 22)⟩,(m.conC 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(m.conC 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u22 Z1108 22),(R (zp true [11,19,31] [] 0 0 (by decide)) u84 84),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2022,(R (R (zp false [6,63] [40] 1 0 (by decide)) u64 64) u128 128),Z2022,Z2022⟩,⟨(R u87 Z2822 87),(zp false [17,20,23] [] 0 0 (by decide)),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [14,26] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1371,(zp true [14,26,41] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,5,39] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [35,41] [16] 1 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1608,(R (zp true [19,38,41] [] 0 0 (by decide)) u84 84),Z1608,Z1608⟩,⟨(R (R u109 Z2328 109) u110 110),(zp false [5,6,53] [] 0 0 (by decide)),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3357,(R (R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z776,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u72 72) u84 84),Z776,Z776⟩,⟨Z1850,(zp true [31,47,55] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.2.2.1,(zp false [6,27,30] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [7,11] [32] 0 1 (by decide)) u72 72),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u87 Z1183 87),(zp true [11,26,59] [] 0 0 (by decide)),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2056,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z2056,Z2056⟩,⟨(R Z2865 u64 64),(zp false [17,24,51] [] 0 0 (by decide)),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z323 u23 23),(R (zp true [19,31] [16] 1 0 (by decide)) u84 84),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1419,(zp true [14,35,62] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk107.1.2.2.1.1,(zp false [3,17,20] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3087,(zp false [20,33,39] [] 0 0 (by decide)),Z3087,Z3087⟩⟩,⟨⟨(R Z587 u16 16),(zp true [38,41] [16] 1 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1657,(zp true [26,31,41] [] 0 0 (by decide)),Z1657,Z1657⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (zp false [5,17,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(zb 11 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,26,62] [] 0 0 (by decide)) u72 72),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1885,(zp true [35,41,55] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2651,(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),Z2651,Z2651⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [7,55] [32] 0 1 (by decide)) u72 72),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u22 Z1215 22),(zp true [11,35,62] [] 0 0 (by decide)),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2078,(zp false [20,39] [46] 0 1 (by decide)),Z2078,Z2078⟩,⟨bk49.2.2.2.1.1,(zp false [17,39,51] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z372,(zp true [26,31] [32] 0 1 (by decide)),Z372,Z372⟩,⟨(R u90 Z1451 90),(zp true [14,55,59] [] 0 0 (by decide)),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk109.2.2.2.2.2.1,(zp false [23,30,39] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z617,(zp true [47,62] [32] 0 1 (by decide)),Z617,Z617⟩,⟨Z1731,(zp true [26,38,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 18 1 (by decide))⟩,⟨⟨Z992,(R (zp true [7,37,38] [] 0 0 (by decide)) u72 72),Z992,Z992⟩,⟨Z1943,(zp true [37,47,59] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2705,(R (R (R (zp false [15,20,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Z2705,Z2705⟩,(zb 51 0 (by decide))⟩⟩,⟨⟨⟨(R Z189 u72 72),(zp true [11,35] [16] 1 0 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u90 Z1337 90),(zp true [11,47,59] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u126 (R u90 Z2985 90) 126),(zp false [18,23,51] [] 0 0 (by decide)),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [31,38] [16] 1 0 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1572,(R (zp true [19,31,47] [] 0 0 (by decide)) u84 84),Z1572,Z1572⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R Z3262 u128 128),(zp false [27,33,39] [] 0 0 (by decide)),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R (zp true [7,11,47] [] 0 0 (by decide)) u72 72),(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨Z1784,(zp true [31,35,62] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk113.1.2.2.1.1,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 31 4 (by decide))⟩,⟨⟨Z1008,(R (zp true [7,47,59] [] 0 0 (by decide)) u72 72),Z1008,Z1008⟩,⟨Z1981,(zp true [41,55,62] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨(R u126 Z2771 126),(R (R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R u126 Z2771 126),(R u126 Z2771 126)⟩,(zb 55 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.2,(zb 62 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u22 Z1112 22),(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2043,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z2043,Z2043⟩,⟨Z2830,(zp false [17,20,39] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R u22 Z263 22),(zp true [14,37] [32] 0 1 (by decide)),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1392,(zp true [14,26,62] [] 0 0 (by decide)),Z1392,Z1392⟩,⟨bk43.2.1.1.1.2.1,(zp false [3,6,18] [] 0 0 (by decide)),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,⟨Z3047,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z3047,Z3047⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [35,47] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u87 Z1618 87),(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3375,(zp false [30,39,53] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨Z809,(R (R (zp true [7,19,41] [] 0 0 (by decide)) u72 72) u84 84),Z809,Z809⟩,⟨Z1859,(zp true [31,55,62] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk113.2.1.1.2.2.2,(zp false [6,39,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 38 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [7,26] [16] 1 0 (by decide)) u72 72),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u87 Z1188 87),(zp true [11,31,38] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2060,(zp false [17,53] [40] 1 0 (by decide)),Z2060,Z2060⟩,⟨Z2870,(zp false [17,27,51] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨(R u87 Z343 87),(R (zp true [19,38] [16] 1 0 (by decide)) u84 84),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1423,(zp true [14,37,59] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,17,51] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R Z3101 u128 128),(R (R (zp false [20,51,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z591 u16 16),(zp true [38,59] [32] 0 1 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1673 u94 94) u128 128),(zp true [26,31,62] [] 0 0 (by decide)),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R Z2483 u110 110),(zp false [5,20,23] [] 0 0 (by decide)),(R Z2483 u110 110),(R Z2483 u110 110)⟩,(zb 11 5 (by decide))⟩,⟨⟨Z883,(R (zp true [7,31,41] [] 0 0 (by decide)) u72 72),Z883,Z883⟩,⟨Z1889,(zp true [35,55,59] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2666,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z2666,Z2666⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨Z148,(R (zp true [7,62] [32] 0 0 (by decide)) u72 72),Z148,Z148⟩,⟨Z1219,(zp true [11,37,55] [] 0 0 (by decide)),Z1219,Z1219⟩,⟨Z2086,(R (R (zp false [20,63] [40] 1 0 (by decide)) u64 64) u128 128),Z2086,Z2086⟩,⟨Z2946,(R (R (zp false [17,51,63] [] 0 0 (by decide)) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z378 u16 16),(zp true [26,41] [16] 1 0 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1464 u84 84),(R (zp true [19,26,35] [] 0 0 (by decide)) u84 84),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [3,20,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128),(R (R (zp false [23,39,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(zp true [59,62] [16] 0 0 (by decide)),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1749,(zp true [26,47,55] [] 0 0 (by decide)),Z1749,Z1749⟩,⟨bk113.1.1.1.1.1,(zp false [5,27,51] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 24 0 (by decide))⟩,⟨⟨Z996,(R (zp true [7,37,59] [] 0 0 (by decide)) u72 72),Z996,Z996⟩,⟨Z1956,(zp true [38,41,55] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨bk113.2.2.1.1.1,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(zp true [11,41] [32] 0 1 (by decide)),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u90 Z1347 90),(zp true [11,59,62] [] 0 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2175,(R (R (R (zp false [29,63] [46] 0 0 (by decide)) u64 64) u94 94) u128 128),Z2175,Z2175⟩,⟨(R u90 Z2992 90),(R (R (zp false [18,27,63] [] 0 0 (by decide)) u64 64) u128 128),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u78 Z492 78),(zp true [31,47] [16] 1 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1578,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z1578,Z1578⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3321,(R (R (zp false [27,57,63] [] 0 0 (by decide)) u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [7,14,19] [] 0 0 (by decide)) u72 72) u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨bk43.1.1.2.2.2.2,(zp true [31,37,55] [] 0 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp false [5,54,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 33 1 (by decide))⟩,⟨⟨(R u22 Z1096 22),(R (zp true [7,59,62] [] 0 0 (by decide)) u72 72),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z1990 u110 110),(zp true [47,59,62] [] 0 0 (by decide)),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2787,(R (R (R (zp false [15,53,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Z2787,Z2787⟩,(zb 57 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
