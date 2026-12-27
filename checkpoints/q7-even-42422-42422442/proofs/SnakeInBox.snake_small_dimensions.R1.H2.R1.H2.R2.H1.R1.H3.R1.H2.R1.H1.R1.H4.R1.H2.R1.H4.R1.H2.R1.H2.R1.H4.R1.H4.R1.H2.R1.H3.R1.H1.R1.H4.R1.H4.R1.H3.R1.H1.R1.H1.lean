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
private def s34292 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293461) (lf 1062940782262845478) (lf 57349)) (node (lf 31338833174565) (lf 900806791724777488) (lf 1153035866567475262) (lf 31338833174565)) (node (lf 8560262138234951729288) (lf 139651399532616) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642281) (lf 639585917903945736) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 40134926082057) (lf 3440973) (lf 8707628904894762926116) (lf 40134926082057)) (node (lf 1071961176731369614) (lf 1144050653250650128) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62127843434513) (lf 8855446074954330406990) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114718415) (lf 1062924286098374664) (lf 17114718415) (lf 17114718415))) (node (node (lf 10134659219) (lf 3473791) (lf 8560226090190170095654) (lf 10134659219)) (node (lf 1515577) (lf 1144001175226744862) (lf 1515577) (lf 1515577)) (node (lf 9076798002143725928598) (lf 14966587452) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2007269) (lf 6789167508031340363788) (lf 2007269) (lf 2007269))) (node (node (lf 2080595987) (lf 12886237248) (lf 1098975073886765104) (lf 2080595987)) (node (lf 1153027620231053472) (lf 1116998268757737512) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1013431976446263456) (lf 950363986791481392) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 14093884496544902398014) (lf 140748226936846) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1335435) (lf 3309861) (lf 1062946279820984368) (lf 1335435)) (node (lf 57728186064937) (lf 136347495235600) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928551661581) (lf 131956428636256) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117024664621465828) (lf 6125057697579801018376) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9597722763) (lf 3408225) (lf 828752495416639524) (lf 9597722763)) (node (lf 16107700401) (lf 1008889885857480728) (lf 16107700401) (lf 16107700401)) (node (lf 132505178595529) (lf 936823494854443016) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107241) (lf 8781713103371979554824) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14295441557) (lf 112163272884240) (lf 8560090984400371990570) (lf 14295441557)) (node (lf 16711622839) (lf 7379562407478526738462) (lf 16711622839) (lf 16711622839)) (node (lf 15101272265) (lf 116009483075620) (lf 15101272265) (lf 15101272265)) (node (lf 16577781943) (lf 8560081960708442816524) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302559) (lf 15033983072) (lf 1062947375842558002) (lf 1302559)) (node (lf 117111747322053) (lf 1117005965339246632) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 122608297689148) (lf 1892515) (lf 1892515)) (node (lf 141304358969585) (lf 882783596854083598) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 17181179964) (lf 10000343173)) (node (lf 4094042149) (lf 900825483422728208) (lf 4094042149) (lf 4094042149)) (node (lf 1062963875027697860) (lf 8855365002464456196160) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16846250155) (lf 8560036922513145774088) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 3195245) (lf 1153025969217847332) (lf 1171471)) (node (lf 16443187365) (lf 123155503644696) (lf 16443187365) (lf 16443187365)) (node (lf 1744981) (lf 116007872462860) (lf 1744981) (lf 1744981)) (node (lf 141303419314385) (lf 738678309214519308) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12282175639) (lf 900827138058944536) (lf 140748897353770) (lf 12282175639)) (node (lf 106115691372703) (lf 8265069173412979130398) (lf 106115691372703) (lf 106115691372703)) (node (lf 1007643) (lf 116009617293350) (lf 1007643) (lf 1007643)) (node (lf 141303956283625) (lf 855760899175579660) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12953329823) (lf 954870336271843392) (lf 1153035866164822072) (lf 12953329823)) (node (lf 15503843527) (lf 139650191573046) (lf 15503843527) (lf 15503843527)) (node (lf 6778560549) (lf 1071979319612260414) (lf 6778560549) (lf 6778560549)) (node (lf 3162371) (lf 765693304540315668) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 6272640672762163413028) (lf 10134560903)) (node (lf 16040468647) (lf 1080976068271767568) (lf 16040468647) (lf 16040468647)) (node (lf 131405532717199) (lf 9371873840927309676616) (lf 131405532717199) (lf 131405532717199)) (node (lf 13503521126143666995278) (lf 7231916385199915925512) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 26939175854093) (lf 3309941) (lf 8707628905994274553894) (lf 26939175854093)) (node (lf 93696104730989123407855638) (lf 8265096191712208519192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974871) (lf 1062972117136277518) (lf 974871) (lf 974871)) (node (lf 2007157) (lf 738667308729532428) (lf 2007157) (lf 2007157))) (node (node (lf 88520954929289) (lf 548904) (lf 1153051258388316202) (lf 88520954929289)) (node (lf 1441187619047702576) (lf 1116992771199516712) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1040479) (lf 950367284923760682) (lf 1040479) (lf 1040479)) (node (lf 2089211) (lf 8707908114877520871436) (lf 2089211) (lf 2089211))) (node (node (lf 1466531) (lf 1080987068958376032) (lf 140751447654460) (lf 1466531)) (node (lf 99135754527527676485877768) (lf 9371954895824997842998) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6912794663) (lf 6051162634893771505672) (lf 6912794663) (lf 6912794663)) (node (lf 3211529) (lf 801730904363253796) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548883) (lf 3424537) (lf 93469226270762) (lf 548883)) (node (lf 26940786663433) (lf 1080950779503951888) (lf 8560226106682844512324) (lf 26940786663433)) (node (lf 5302231115) (lf 131955086458956) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205487820840) (lf 9002650693891923230728) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 79791760605869319544422404) (lf 3408207) (lf 6789194542823244169252) (lf 79791760605869319544422404)) (node (lf 4362477609) (lf 7084261376612771282968) (lf 4362477609) (lf 4362477609)) (node (lf 62128917192781) (lf 9150593983432754987092) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 8707718961494147710984) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 46730922074131) (lf 89620398407696) (lf 1153051258119880742) (lf 46730922074131)) (node (lf 31339772715033) (lf 7600878300367170224158) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120901717) (lf 129756533358700) (lf 8120901717) (lf 8120901717)) (node (lf 8523817079) (lf 7674611223571009454092) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269899) (lf 13422362691) (lf 1153025970023153712) (lf 1269899)) (node (lf 581699) (lf 954873077803057192) (lf 581699) (lf 581699)) (node (lf 843877) (lf 1044957720908464176) (lf 843877) (lf 843877)) (node (lf 141304358985975) (lf 738668408241160206) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 1089541) (lf 3227943) (lf 101165807665208) (lf 1089541)) (node (lf 1342130965958639626) (lf 900819985864507408) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100344827939109294114947084) (lf 139654083887216) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117024664621449416) (lf 738665109706276872) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 10403045515) (lf 3514795) (lf 8707691955289546227748) (lf 10403045515)) (node (lf 11289920813158002606098) (lf 7084369463003828371480) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 132506252353741) (lf 1044957718224109576) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419363561) (lf 6051171644292049518604) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1745045) (lf 136352529055760) (lf 7674674290458467172394) (lf 1745045)) (node (lf 16711688377) (lf 8265006123018195828766) (lf 16711688377) (lf 16711688377)) (node (lf 14564270233) (lf 950373881590972452) (lf 14564270233) (lf 14564270233)) (node (lf 66528440393785) (lf 1153018271025725452) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10551960982613777367054) (lf 16107724912) (lf 936849882932019256) (lf 10551960982613777367054)) (node (lf 117111478853765) (lf 1117015860944044072) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 127557509644348) (lf 1990851) (lf 1990851)) (node (lf 141304358904001) (lf 1098956382189092878) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 11074117765) (lf 3178809) (lf 140750240350270) (lf 11074117765)) (node (lf 7315365937) (lf 1008911876090232848) (lf 7315365937) (lf 7315365937)) (node (lf 1062963875027648652) (lf 9150539929242110165056) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7584194637) (lf 6494019600652427411464) (lf 7584194637) (lf 7584194637))) (node (node (lf 43432789794827) (lf 3244399) (lf 8560226089090658467876) (lf 43432789794827)) (node (lf 134152768077988) (lf 7527136356769936703512) (lf 134152768077988) (lf 134152768077988)) (node (lf 102762974726248130400632852) (lf 140751649472524) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445818464107210014928) (lf 828750301762093068) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12282224791) (lf 878307491057238046) (lf 7674728333653995716650) (lf 12282224791)) (node (lf 12819292319) (lf 8855446048566051340318) (lf 12819292319) (lf 12819292319)) (node (lf 1728715) (lf 1062965521677123622) (lf 1728715) (lf 1728715)) (node (lf 141303956185273) (lf 1062926485121630220) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12953329817) (lf 1008916278633300040) (lf 1044939574134423612) (lf 12953329817)) (node (lf 1646665) (lf 9371810780636921724982) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 1062965524495695952) (lf 15638241445) (lf 15638241445)) (node (lf 3227907) (lf 792714902304587796) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 7674593222366639472676) (lf 11208351879)) (node (lf 11476983951) (lf 1008919572671741968) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092566125265038) (lf 9150666034429723279432) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735783) (lf 1153018270757289992) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 44533509398543) (lf 3408249) (lf 8707655927592038826022) (lf 44533509398543)) (node (lf 105015777091751) (lf 9150593950447406153752) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777863) (lf 950352989795991572) (lf 1777863) (lf 1777863)) (node (lf 13724918087124272316500) (lf 8560027917512914272268) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 101715094446217) (lf 113260637044776) (lf 828759092486406192) (lf 101715094446217)) (node (lf 106115691389089) (lf 13690830888) (lf 106115691389089) (lf 106115691389089)) (node (lf 2089183) (lf 1044957720505810986) (lf 2089183) (lf 2089183)) (node (lf 17114816747) (lf 1153051256375050252) (lf 17114816747) (lf 17114816747))) (node (node (lf 125355399856260) (lf 711652306021711888) (lf 140753058463804) (lf 125355399856260)) (node (lf 128106595147913) (lf 113262583201856) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 6789032397843495747592) (lf 15638257831) (lf 15638257831)) (node (lf 3178765) (lf 882795697656070180) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 1044928582776586282) (lf 1204357)) (node (lf 57727112241161) (lf 327696) (lf 8781713142954398154832) (lf 57727112241161)) (node (lf 13758980235) (lf 123159127523406) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205353373736) (lf 738678308946083848) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 900803497552822404) (lf 3539279) (lf 7674638258362913259556) (lf 900803497552822404)) (node (lf 7583834161) (lf 8264852997332330070040) (lf 7583834161) (lf 7583834161)) (node (lf 53331750363153) (lf 9150666047623862812768) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722695761) (lf 8560226073697495678984) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1243039678052057092) (lf 107214597963792) (lf 7010555475006696325162) (lf 1243039678052057092)) (node (lf 66524816023593) (lf 9371765731446508404766) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510288921) (lf 17181696160) (lf 6510288921) (lf 6510288921)) (node (lf 16712130803) (lf 9002776796880513089548) (lf 16712130803) (lf 16712130803))) (node (node (lf 10805797005) (lf 13825761358) (lf 8560226095687728234544) (lf 10805797005)) (node (lf 1613893) (lf 1144024264971190312) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 1062965522482430002) (lf 1892581) (lf 1892581)) (node (lf 9445881521099733975230) (lf 6494019603950962294798) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630585349) (lf 3195179) (lf 140749837697080) (lf 4630585349)) (node (lf 3288686605) (lf 13422362640) (lf 3288686605) (lf 3288686605)) (node (lf 114912724082829) (lf 7822320312737077985344) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960491) (lf 8707601867903835865096) (lf 7449960491) (lf 7449960491))) (node (node (lf 1155085) (lf 3309923) (lf 936838887815741476) (lf 1155085)) (node (lf 1089971177395601554) (lf 8264961083723387158552) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1080987069898670284) (lf 1004380791624548364) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 141303419363505) (lf 7674485122781442850828) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1677910023) (lf 107212584583192) (lf 1153022671085568042) (lf 1677910023)) (node (lf 21206925373) (lf 8265042151815214858270) (lf 21206925373) (lf 21206925373)) (node (lf 761931) (lf 1062972118612672548) (lf 761931) (lf 761931)) (node (lf 13872496543863466164280) (lf 828739301277106188) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88521357582479) (lf 16644595832) (lf 1098979471933276216) (lf 88521357582479)) (node (lf 8412670170696942895236) (lf 105565330604086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 130856849883196) (lf 7315726437) (lf 7315726437)) (node (lf 17248952545) (lf 8707800029585975410702) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221798021) (lf 3244349) (lf 140751448309840) (lf 13221798021)) (node (lf 7315169293) (lf 927851479636181008) (lf 7315169293) (lf 7315169293)) (node (lf 100948774286038799349235726) (lf 9372062987713613070400) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175177957) (lf 7010528434717234380808) (lf 16175177957) (lf 16175177957))) (node (node (lf 113810124955787) (lf 3441009) (lf 8781695104366632828964) (lf 113810124955787)) (node (lf 1499191) (lf 7822320290746845429784) (lf 1499191) (lf 1499191)) (node (lf 1098997070630109332) (lf 950352989393338382) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9445818464106941382832) (lf 1044923083876270092) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 31337759301641) (lf 1008895937332641822) (lf 8560226092389193351210) (lf 31337759301641)) (node (lf 1144019871287656606) (lf 9372062969021915398174) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1663131) (lf 1004399485335765034) (lf 1663131) (lf 1663131)) (node (lf 9445854497302812360888) (lf 8707718963693170966540) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1008911880453079192) (lf 1144024269602144328) (lf 1044942872669356092) (lf 1008911880453079192)) (node (lf 57729796874309) (lf 8855355989767643299894) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 140753059438696) (lf 16443547845) (lf 16443547845)) (node (lf 3293443) (lf 936830091722719252) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7305658333200028598407) (lf 3162439) (lf 1153012775078117412) (lf 7305658333200028598407)) (node (lf 16040419471) (lf 1080980466318344208) (lf 16040419471) (lf 16040419471)) (node (lf 53331750412365) (lf 9150512914241415659596) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114734831) (lf 7674674271766769500168) (lf 17114734831) (lf 17114734831))) (node (node (lf 44533509398537) (lf 3506553) (lf 1153022670817132582) (lf 44533509398537)) (node (lf 105015642841239) (lf 864777994169024542) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023635) (lf 122606553661476) (lf 2023635) (lf 2023635)) (node (lf 16712114419) (lf 6272640659568023879692) (lf 16712114419) (lf 16712114419))) (node (node (lf 119309428007049) (lf 136352529055784) (lf 8707691961886615994416) (lf 119309428007049)) (node (lf 141300197744801) (lf 16107044904) (lf 141300197744801) (lf 141300197744801)) (node (lf 12986944728738600517712) (lf 1071979318270083114) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17248985325) (lf 738678309348737038) (lf 17248985325) (lf 17248985325))) (node (node (lf 10847144904496058220550) (lf 927825091356721168) (lf 1099009158747635772) (lf 10847144904496058220550)) (node (lf 128106595131529) (lf 136352327729216) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 8707493781512778776584) (lf 16577781927) (lf 16577781927)) (node (lf 3293455) (lf 1071946882005975076) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 828759099197292592) (lf 1204359)) (node (lf 31338833158153) (lf 113254932480016) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679437) (lf 123159530176596) (lf 1679437) (lf 1679437)) (node (lf 136905372803301) (lf 882793497022201864) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1138699) (lf 3359063) (lf 1153018272636338212) (lf 1138699)) (node (lf 62125695639569) (lf 864774695634141208) (lf 62125695639569) (lf 62125695639569)) (node (lf 114912858317001) (lf 1004396184519131144) (lf 114912858317001) (lf 114912858317001)) (node (lf 111225344864161882050265136) (lf 1153035862943596552) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1220755) (lf 1597456) (lf 8707655929791062081578) (lf 1220755)) (node (lf 11511308769138242404392) (lf 123155906297886) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 15101272277) (lf 950356289404665892) (lf 15101272277) (lf 15101272277)) (node (lf 17114783987) (lf 792710504258076684) (lf 17114783987) (lf 17114783987))) (node (node (lf 10738679956) (lf 14228676692) (lf 9003074054247129382960) (lf 10738679956)) (node (lf 46734412128261) (lf 1117004865827602472) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876131) (lf 1062972119954849848) (lf 1876131) (lf 1876131)) (node (lf 17249067257) (lf 7674638246268285353998) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 2483200005) (lf 3162419) (lf 127554087092284) (lf 2483200005)) (node (lf 7315218469) (lf 15033171984) (lf 7315218469) (lf 7315218469)) (node (lf 130306155323589) (lf 8265060184905422045248) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 6494001586253917896712) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887797105876965343236) (lf 3228009) (lf 1098968476816998436) (lf 9887797105876965343236)) (node (lf 12013838485) (lf 109961363914776) (lf 12013838485) (lf 12013838485)) (node (lf 1745107) (lf 950352989259120652) (lf 1745107) (lf 1745107)) (node (lf 132507057856689) (lf 6493920523659648335884) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3691241495) (lf 10939990040) (lf 1044928579018129450) (lf 3691241495)) (node (lf 69823350956063) (lf 7600977379558972555294) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007699) (lf 950352991003951142) (lf 1007699) (lf 1007699)) (node (lf 141303956300021) (lf 8560117989505461846028) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 8191210140627843104910) (lf 918841539252813888) (lf 8707718987882426777656) (lf 8191210140627843104910)) (node (lf 98531217785703672605851654) (lf 116560447045686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 1004417078864248894) (lf 7315693637) (lf 7315693637)) (node (lf 141303956250817) (lf 87970862825492) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 2617368583) (lf 3408193) (lf 1099008062188847212) (lf 2617368583)) (node (lf 11879669903) (lf 1117002666804314128) (lf 11879669903) (lf 11879669903)) (node (lf 131405666967755) (lf 8855355999663247949896) (lf 131405666967755) (lf 131405666967755)) (node (lf 1957999) (lf 8781415865796572561416) (lf 1957999) (lf 1957999))) (node (node (lf 13892706439) (lf 3178869) (lf 1153052357497307172) (lf 13892706439)) (node (lf 34638441930775) (lf 7600977376260437671960) (lf 34638441930775) (lf 34638441930775)) (node (lf 729111) (lf 116008006680590) (lf 729111) (lf 729111)) (node (lf 7852679219) (lf 6272631652368769122316) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330573028832560988180) (lf 100066497314856) (lf 8707908131370195288106) (lf 10330573028832560988180)) (node (lf 35738356228145) (lf 927841584031383592) (lf 35738356228145) (lf 35738356228145)) (node (lf 6510321741) (lf 116009885728810) (lf 6510321741) (lf 6510321741)) (node (lf 9445854496202495295672) (lf 1153029266142167052) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 417827) (lf 1008922877850550356) (lf 1044949469739221052) (lf 417827)) (node (lf 57729259970569) (lf 8265096208204882935862) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 140753462091886) (lf 7449944167) (lf 7449944167)) (node (lf 3449251) (lf 140747420958740) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40133852209157) (lf 3424585) (lf 765702100633337892) (lf 40133852209157)) (node (lf 16040583311) (lf 1117015860944044048) (lf 16040583311) (lf 16040583311)) (node (lf 62127843434569) (lf 9372026965513663807564) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040943823) (lf 855758700152324104) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035389090457605750792) (lf 3416479) (lf 1044926379994873894) (lf 10035389090457605750792)) (node (lf 9076653869361651925142) (lf 954849988058611742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826967) (lf 116010289201200) (lf 1826967) (lf 1826967)) (node (lf 16712114389) (lf 8707610877302113878028) (lf 16712114389) (lf 16712114389))) (node (node (lf 7969822186296669536392) (lf 927841584031383587) (lf 936845484885508144) (lf 7969822186296669536392)) (node (lf 141300197630113) (lf 918839882200645672) (lf 141300197630113) (lf 141300197630113)) (node (lf 123709622460577) (lf 950360688256548912) (lf 123709622460577) (lf 123709622460577)) (node (lf 16779215084) (lf 828750301896310798) (lf 16779215084) (lf 16779215084))) (node (node (lf 15503646887) (lf 1116976278524854288) (lf 8560172060188781084734) (lf 15503646887)) (node (lf 128107668906121) (lf 116561655005256) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642343) (lf 6051171642093026263048) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522833) (lf 801732003874881574) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 155653) (lf 3326229) (lf 792727003643379754) (lf 155653)) (node (lf 22542605918217) (lf 918821190502694928) (lf 8781713133058793504830) (lf 22542605918217)) (node (lf 8560262142083443769480) (lf 113263388508236) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129453998121) (lf 7231763262812585050120) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 79790579942186610048679940) (lf 3457357) (lf 8781415881189735350308) (lf 79790579942186610048679940)) (node (lf 1071961176731336846) (lf 711652306692849688) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 53331750395977) (lf 9150593980134220103758) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372026984762366017742) (lf 1071931485487333384) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12013707411) (lf 3506559) (lf 8707800042780114944038) (lf 12013707411)) (node (lf 35737953558569) (lf 100066161770526) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777753) (lf 122608298491966) (lf 1777753) (lf 1777753)) (node (lf 2007253) (lf 765688906493804556) (lf 2007253) (lf 2007253))) (node (node (lf 2080595979) (lf 13087801408) (lf 140749300006960) (lf 2080595979)) (node (lf 9445602264933327044768) (lf 1144019866924613672) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1153045214564909216) (lf 1004407182319927344) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 14093884496544365527102) (lf 6125057700878335901710) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1597579) (lf 3326245) (lf 140749300826160) (lf 1597579)) (node (lf 57727649128457) (lf 139646432772112) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939109294114947140) (lf 136354475212896) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992019110461640) (lf 6272631650169745866760) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10403029131) (lf 3440993) (lf 7010591500505180471332) (lf 10403029131)) (node (lf 1466419) (lf 1116976278524985368) (lf 1466419) (lf 1466419)) (node (lf 132506252353743) (lf 950373879711924232) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419363565) (lf 1153051256106614792) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10268876933) (lf 116559171977232) (lf 8707664936990316838954) (lf 10268876933)) (node (lf 136902151184567) (lf 7527136360068471586846) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711950553) (lf 122606552842276) (lf 16711950553) (lf 16711950553)) (node (lf 9372063017957968363702) (lf 8707655913298387664908) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10551960965571011592206) (lf 16107044899) (lf 140749434224690) (lf 10551960965571011592206)) (node (lf 125907840344261) (lf 1008922871206674472) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 116011630624828) (lf 1990891) (lf 1990891)) (node (lf 141304358969569) (lf 936826793187835918) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 11074084997) (lf 3408183) (lf 882809991307231294) (lf 11074084997)) (node (lf 3288637453) (lf 918839882200645648) (lf 3288637453) (lf 3288637453)) (node (lf 936861435992506508) (lf 9150512907644345892928) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15772246187) (lf 8707610875103090622472) (lf 15772246187) (lf 15772246187))) (node (node (lf 17043571204107) (lf 3309933) (lf 7674728330355460833316) (lf 17043571204107)) (node (lf 16443187349) (lf 131951596797976) (lf 16443187349) (lf 16443187349)) (node (lf 64327135043605) (lf 122604942229516) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419314353) (lf 747685508469276684) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10671546515) (lf 1080971123154092056) (lf 8560145027595900534826) (lf 10671546515)) (node (lf 140200686117047) (lf 9371873817837565493278) (lf 140200686117047) (lf 140200686117047)) (node (lf 1827019) (lf 122606687060006) (lf 1827019) (lf 1827019)) (node (lf 141303956283609) (lf 882782497342455820) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 15100813471) (lf 1080971125838446656) (lf 8707908139066776682552) (lf 15100813471)) (node (lf 13893165191) (lf 7527136373262611120182) (lf 13893165191) (lf 13893165191)) (node (lf 15906709733) (lf 140751649882174) (lf 15906709733) (lf 15906709733)) (node (lf 3187075) (lf 8707628896098669903892) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 6494001601647080685604) (lf 11208302727)) (node (lf 12819243151) (lf 1117004865827602448) (lf 12819243151) (lf 12819243151)) (node (lf 8781650092566125297862) (lf 8265096218100487585864) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503584176538450182222) (lf 7674638242969750470664) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 44531361898509) (lf 3342709) (lf 6789194543922755797030) (lf 44531361898509)) (node (lf 93696104703966975552176150) (lf 8855392002071987912728) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038938879508502) (lf 1071979316391034894) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528306159701) (lf 7010501415318493364236) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 101715631349911) (lf 1597480) (lf 9003083058147849257002) (lf 101715631349911)) (node (lf 1441187619047669808) (lf 1144014369366392872) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778271) (lf 950373881993625642) (lf 778271) (lf 778271)) (node (lf 2056435) (lf 1153049057351761932) (lf 2056435) (lf 2056435))) (node (node (lf 1351717) (lf 1117015865977405536) (lf 1062977062656868412) (lf 1351717)) (node (lf 99135754527527676485861384) (lf 9372026953419035902006) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040927463) (lf 6272523563778688778248) (lf 16040927463) (lf 16040927463)) (node (lf 3227913) (lf 828752502127525924) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473689) (lf 855777398426681386) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 1116979577059786768) (lf 8707800059272789360708) (lf 57727649128487)) (node (lf 7181279307) (lf 136353133035596) (lf 7181279307) (lf 7181279307)) (node (lf 108807456308923179341512744) (lf 1152999579059339272) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 110511187370119) (lf 3440975) (lf 792723698397610020) (lf 110511187370119)) (node (lf 3288670225) (lf 7379409281792660979736) (lf 3288670225) (lf 3288670225)) (node (lf 53331750395921) (lf 9371954912317672259668) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946225) (lf 1153025967338799112) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46730922074117) (lf 10939072528) (lf 6567833617236861780010) (lf 46730922074117)) (node (lf 66524279136297) (lf 7822239229252087496734) (lf 66524279136297) (lf 66524279136297)) (node (lf 5973385241) (lf 129757338665068) (lf 5973385241) (lf 5973385241)) (node (lf 8121147447) (lf 8560054939110678544396) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671579283) (lf 13423370312) (lf 7674728336952530599984) (lf 10671579283)) (node (lf 1614019) (lf 1008916274136809512) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 1062965522348212272) (lf 876647) (lf 876647)) (node (lf 141304358985967) (lf 8560027918612425900046) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 872488965) (lf 3260711) (lf 855785095008075832) (lf 872488965)) (node (lf 128654337392778) (lf 954863182198259728) (lf 128654337392778) (lf 128654337392778)) (node (lf 100344827939107644646129676) (lf 139654620758136) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1925227) (lf 7231862342004387381256) (lf 1925227) (lf 1925227))) (node (node (lf 11476787339) (lf 3539297) (lf 1153022670682914852) (lf 11476787339)) (node (lf 1378164161560985618) (lf 7379517368183718068248) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 132506252353737) (lf 1062965519663857672) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074449) (lf 6493893502061884063756) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14295408773) (lf 139648916504592) (lf 8560118005998136262698) (lf 14295408773)) (node (lf 16711622809) (lf 8855301933377975222302) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 1004417077119418404) (lf 16711884953) (lf 16711884953)) (node (lf 66528440295481) (lf 801717703512834060) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 86441664369572064459407374) (lf 16643981347) (lf 1044936275599523896) (lf 86441664369572064459407374)) (node (lf 8412670172896167502018) (lf 1117024657037197352) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1597603) (lf 127558314950716) (lf 1597603) (lf 1597603)) (node (lf 17249018097) (lf 140747018305550) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221601413) (lf 3211577) (lf 1062957274937262148) (lf 13221601413)) (node (lf 7315267597) (lf 1080969471201902608) (lf 7315267597) (lf 7315267597)) (node (lf 1695823) (lf 8855446067257749012544) (lf 1695823) (lf 1695823)) (node (lf 13429734148749317144652) (lf 6567806576947399835656) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9961376916589078724614) (lf 3285391) (lf 8707800041680603316260) (lf 9961376916589078724614)) (node (lf 134152768077972) (lf 8265006119719660945432) (lf 134152768077972) (lf 134152768077972)) (node (lf 134704470204565) (lf 140752454778892) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445818464107210014896) (lf 87970325954572) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12282159239) (lf 900809546275553310) (lf 8707746001783609655338) (lf 12282159239)) (node (lf 17114325175) (lf 9150593953745941037086) (lf 17114325175) (lf 17114325175)) (node (lf 2056403) (lf 140751649685542) (lf 2056403) (lf 2056403)) (node (lf 141303956054201) (lf 1071933684510588940) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 15100813465) (lf 1008916280780783688) (lf 1062953972912341052) (lf 15100813465)) (node (lf 57729259987013) (lf 7822320307239519846454) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 140752455336016) (lf 16443613413) (lf 16443613413)) (node (lf 3252619) (lf 8707655917696434176020) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 8560036937906308562980) (lf 13355835527)) (node (lf 16040419495) (lf 1080977167783411728) (lf 16040419495) (lf 16040419495)) (node (lf 8781650092016033906830) (lf 9372026963314640552008) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192058063) (lf 7674647250169005228040) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 26939175837705) (lf 3424633) (lf 828753594928267302) (lf 26939175837705)) (node (lf 101717107859607) (lf 9150666008041444212760) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023641) (lf 116008409333780) (lf 2023641) (lf 2023641)) (node (lf 1675403390463279188) (lf 8707601870102859120652) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 101715631349897) (lf 131952334995496) (lf 7231952435987167510576) (lf 101715631349897)) (node (lf 141300197744825) (lf 13825065000) (lf 141300197744825) (lf 141300197744825)) (node (lf 1826975) (lf 1062965521945559082) (lf 1826975) (lf 1826975)) (node (lf 17249034485) (lf 1153052355886694412) (lf 17249034485) (lf 17249034485))) (node (node (lf 1368103) (lf 10200743952) (lf 1071986461069115452) (lf 1368103)) (node (lf 128107132035269) (lf 116561118134336) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 630578718649188360) (lf 16577847527) (lf 16577847527)) (node (lf 3195149) (lf 936838893184614436) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 1062942981286101034) (lf 1335429)) (node (lf 31339370061861) (lf 105557411561488) (lf 1153051260938453072) (lf 31339370061861)) (node (lf 15772278987) (lf 131955220676686) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803303) (lf 765699906710355976) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 109960357789828) (lf 3244369) (lf 8560081973902582349860) (lf 109960357789828)) (node (lf 7583703057) (lf 9371657641756916432920) (lf 7583703057) (lf 7583703057)) (node (lf 62127843385361) (lf 1004392885984198664) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722695729) (lf 8707800026287440527368) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1243039678253408260) (lf 286736) (lf 7231916403891613597738) (lf 1243039678253408260)) (node (lf 66524816023577) (lf 105563719991326) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120901705) (lf 1004393987374891044) (lf 8120901705) (lf 8120901705)) (node (lf 17114800375) (lf 1153014972490792972) (lf 17114800375) (lf 17114800375))) (node (node (lf 10403094669) (lf 13826023502) (lf 8707800048277673082928) (lf 10403094669)) (node (lf 46734412161093) (lf 927853678659469352) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 122607895019576) (lf 1925349) (lf 1925349)) (node (lf 9445881521099197104318) (lf 765690006005432334) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1409392645) (lf 3244331) (lf 104464342564924) (lf 1409392645)) (node (lf 7315267627) (lf 13690830864) (lf 7315267627) (lf 7315267627)) (node (lf 130305886871749) (lf 8265042170506912530496) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 8781388844198808289288) (lf 16040960235) (lf 16040960235))) (node (node (lf 42332338626571) (lf 3342691) (lf 1044925280483246116) (lf 42332338626571)) (node (lf 12416606373) (lf 9150404799263056248856) (lf 12416606373) (lf 12416606373)) (node (lf 1080987069898670280) (lf 122606285062156) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507191877809) (lf 8707502790911056789516) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3691192343) (lf 819744752580083736) (lf 855777391849996330) (lf 3691192343)) (node (lf 1564735) (lf 8855337962174994251806) (lf 1564735) (lf 1564735)) (node (lf 1007709) (lf 1071979317867429924) (lf 1007709) (lf 1007709)) (node (lf 13872496543863466033208) (lf 7010591487311040937996) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 105014166282391) (lf 17047249022) (lf 140749836877880) (lf 105014166282391)) (node (lf 8412670172895966150788) (lf 109963377180726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 134154579509308) (lf 7852597349) (lf 7852597349)) (node (lf 17248952513) (lf 8781587005880947834894) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1006706695) (lf 3244351) (lf 1062977066146562152) (lf 1006706695)) (node (lf 7315365901) (lf 954873077803057168) (lf 7315365901) (lf 7315365901)) (node (lf 100949364644900102929465358) (lf 7600977402648716738632) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177933) (lf 7674611221371986198536) (lf 16175177933) (lf 16175177933))) (node (node (lf 13892706443) (lf 3457393) (lf 1153049058962374692) (lf 13892706443)) (node (lf 34638441930803) (lf 8265042148516679974936) (lf 34638441930803) (lf 34638441930803)) (node (lf 1098995421161226388) (lf 1004396184921784334) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445818463007429755056) (lf 1062937482385784844) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 31337759285257) (lf 1008913529518686238) (lf 8707800044979138199594) (lf 31337759285257)) (node (lf 1581121) (lf 12214255656) (lf 1581121) (lf 1581121)) (node (lf 2056347) (lf 950357389318963242) (lf 2056347) (lf 2056347)) (node (lf 9445854497302812229816) (lf 1153025967607234572) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 303139) (lf 1008918479804039244) (lf 1062957271447273532) (lf 303139)) (node (lf 44535120437257) (lf 9371864823832450269238) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 1099008065611399276) (lf 16443547813) (lf 16443547813)) (node (lf 3318163) (lf 1044916484390223892) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 3211591) (lf 6494019616045590200356) (lf 1122313)) (node (lf 12819161231) (lf 1117009263874179088) (lf 12819161231) (lf 12819161231)) (node (lf 62127843434573) (lf 9150539935839179931724) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194319) (lf 8560117987306438590472) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035244958226898321416) (lf 3539321) (lf 855775192826740774) (lf 10035244958226898321416)) (node (lf 135802505322675) (lf 900806791724859422) (lf 135802505322675) (lf 135802505322675)) (node (lf 1728663) (lf 122606687879206) (lf 1728663) (lf 1728663)) (node (lf 16443662549) (lf 6494001588452941152268) (lf 16443662549) (lf 16443662549))) (node (node (lf 6789122479188201341064) (lf 12215148598) (lf 1153022671488221232) (lf 6789122479188201341064)) (node (lf 106115288670369) (lf 16643981352) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457348696) (lf 1098994318964588586) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140754267570412) (lf 747685508603494414) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 88859811120682653817520134) (lf 954846689523597328) (lf 140753461166140) (lf 88859811120682653817520134)) (node (lf 128107668971721) (lf 139650862661696) (lf 128107668971721) (lf 128107668971721)) (node (lf 15503777959) (lf 1152998479547695112) (lf 15503777959) (lf 15503777959)) (node (lf 3375377) (lf 1098968479770247204) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 96767761154096) (lf 1335431)) (node (lf 57728185999397) (lf 116553870016528) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928820162629) (lf 131955623329876) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388489) (lf 936836692550746120) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1006739467) (lf 3424599) (lf 801730897652367396) (lf 1006739467)) (node (lf 62126769446929) (lf 900803493189976088) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709085573325) (lf 116007604027400) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488510795824) (lf 8707908112678497615880) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14295408787) (lf 105564055535632) (lf 9002803834970951778346) (lf 14295408787)) (node (lf 11511308765289750265880) (lf 131951999451166) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14564368585) (lf 1004399484933111844) (lf 14564368585) (lf 14564368585)) (node (lf 16577880247) (lf 7010555458514021908492) (lf 16577880247) (lf 16577880247))) (node (node (lf 10738679948) (lf 15033172003) (lf 1153051258790969392) (lf 10738679948)) (node (lf 97926681079912863791333380) (lf 954876376337989672) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 140751649833016) (lf 1925351) (lf 1925351)) (node (lf 17249067249) (lf 8707655914397899292686) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 4630683653) (lf 3195187) (lf 129753110380604) (lf 4630683653)) (node (lf 4093992973) (lf 16107044880) (lf 4093992973) (lf 4093992973)) (node (lf 114912724033677) (lf 8855355995265201438784) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846282987) (lf 6789149491433807593480) (lf 16846282987) (lf 16846282987))) (node (node (lf 13758472331) (lf 3260777) (lf 140748494700580) (lf 13758472331)) (node (lf 16443138213) (lf 112160387203096) (lf 16443138213) (lf 16443138213)) (node (lf 1728707) (lf 1004396184787566604) (lf 1728707) (lf 1728707)) (node (lf 141303419347153) (lf 666609714691473420) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10268893331) (lf 10201096216) (lf 1062942977796046890) (lf 10268893331)) (node (lf 69823216672799) (lf 8265060166213724373022) (lf 69823216672799) (lf 69823216672799)) (node (lf 679963) (lf 1004396186532397094) (lf 679963) (lf 679963)) (node (lf 136905775554745) (lf 8707691942095406694412) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8191210140627843072142) (lf 927847087293972544) (lf 1153025970560024632) (lf 8191210140627843072142)) (node (lf 13893181639) (lf 123157516910646) (lf 13893181639) (lf 13893181639)) (node (lf 7315693605) (lf 1044957721847988286) (lf 7315693605) (lf 7315693605)) (node (lf 141303956119745) (lf 6125057704176870785044) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 4764852231) (lf 3440961) (lf 140753327358060) (lf 4764852231)) (node (lf 16040468651) (lf 1144024264971190288) (lf 16040468651) (lf 16040468651)) (node (lf 114912858300559) (lf 7822347338732888768584) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826572574827) (lf 1153014972222357512) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 13892837519) (lf 3195253) (lf 1153055656032239652) (lf 13892837519)) (node (lf 31339772698647) (lf 8855355973274968883224) (lf 31339772698647) (lf 31339772698647)) (node (lf 778263) (lf 122605076447246) (lf 778263) (lf 778263)) (node (lf 16443662515) (lf 6493992581253686394892) (lf 16443662515) (lf 16443662515))) (node (node (lf 84628054252196339615170568) (lf 107214597963816) (lf 1153049059365027882) (lf 84628054252196339615170568)) (node (lf 35738222010417) (lf 954863182198259752) (lf 35738222010417) (lf 35738222010417)) (node (lf 6241820749) (lf 122606955495466) (lf 6241820749) (lf 6241820749)) (node (lf 2056315) (lf 8560226075896518934540) (lf 2056315) (lf 2056315))) (node (node (lf 1351843) (lf 1144030864524427348) (lf 1062963868517138492) (lf 1351843)) (node (lf 57729796874249) (lf 8855392018564662329398) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274567) (lf 5239505895649074839560) (lf 7047274567) (lf 7047274567)) (node (lf 3514795) (lf 747687708834709540) (lf 3514795) (lf 3514795)))) (node (node (node (lf 22541666230281) (lf 3457353) (lf 7010528450110397169700) (lf 22541666230281)) (node (lf 855780697633505422) (lf 1144037459110920208) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 44535523123217) (lf 8265096221399022469198) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203773452495) (lf 882780298319200264) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10035389090457605734408) (lf 3359103) (lf 1062940778772791334) (lf 10035389090457605734408)) (node (lf 9076626847213796245654) (lf 1008893184392364062) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023623) (lf 122607358967856) (lf 2023623) (lf 2023623)) (node (lf 2040053) (lf 1153012773467504652) (lf 2040053) (lf 2040053))) (node (node (lf 7969822190145161576584) (lf 927841584031490102) (lf 1044931877553012784) (lf 7969822190145161576584)) (node (lf 869299194036617376) (lf 927847081589604392) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 141302345441441) (lf 1004403883784994864) (lf 141302345441441) (lf 141302345441441)) (node (lf 17181868268) (lf 87970460172302) (lf 17181868268) (lf 17181868268))) (node (node (lf 127005875298439) (lf 86864103194640) (lf 1153029269497610302) (lf 127005875298439)) (node (lf 8560262142083443769540) (lf 123158724870216) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642341) (lf 6124958618387998687240) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178773) (lf 828753601639153702) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 90119) (lf 3375385) (lf 801734202898137130) (lf 90119)) (node (lf 57727112241189) (lf 927828389891653648) (lf 1153051259730493502) (lf 57727112241189)) (node (lf 8560262142083443753096) (lf 116561923440716) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66527500509225) (lf 7674485120582419595272) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 79791760533807327459983364) (lf 3490125) (lf 1153014974101405732) (lf 79791760533807327459983364)) (node (lf 1071961176328683662) (lf 6715326495137909162008) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62127843418185) (lf 9372062995410194464846) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 140746615652360) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 8707908129171172032550) (lf 7748434236364146507923)) (node (lf 35737953558553) (lf 7084369466302363254814) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288981) (lf 116012436684880) (lf 6510288981) (lf 6510288981)) (node (lf 16443547861) (lf 7010528436916257636364) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302683) (lf 13422362659) (lf 8560145030894435418160) (lf 1302683)) (node (lf 1153027619828400288) (lf 918844280247222312) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1153045214564843680) (lf 950373882396278832) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 14093884494345342271550) (lf 6272631653468280750094) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1597587) (lf 3162407) (lf 97867272781874) (lf 1597587)) (node (lf 57728185999369) (lf 12214255632) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344237589254090412032012) (lf 139653010145376) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117020816129425608) (lf 6493992579054663139336) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11476770955) (lf 3473761) (lf 7674674287159932289060) (lf 11476770955)) (node (lf 1378131176212152338) (lf 1143997876691861528) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 123709085556937) (lf 936823495659749384) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192107217) (lf 1153055654153191432) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1220741) (lf 123158389325840) (lf 828755793951522858) (lf 1220741)) (node (lf 136901614297241) (lf 7600923336363444011038) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101272217) (lf 950363985986175012) (lf 15101272217) (lf 15101272217)) (node (lf 2039929) (lf 8781442889593360089100) (lf 2039929) (lf 2039929))) (node (node (lf 10551960982613777399830) (lf 16107462768) (lf 855785088431390776) (lf 10551960982613777399830)) (node (lf 112713432342661) (lf 1117009263874179112) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 116012436029500) (lf 1925315) (lf 1925315)) (node (lf 141304358969537) (lf 1044913185855340558) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 1062953976402378814) (lf 13221568645)) (node (lf 7315267621) (lf 927847081589604368) (lf 7315267621) (lf 7315267621)) (node (lf 1062963875027697804) (lf 8265096213702441074752) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9224444023324234301610) (lf 8781397851398063046664) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 17043571204103) (lf 3162479) (lf 8560172045895129923620) (lf 17043571204103)) (node (lf 16443023509) (lf 136349643374616) (lf 16443023509) (lf 16443023509)) (node (lf 102762974726248130400632900) (lf 1004407179904008204) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132506789224625) (lf 765699906978791436) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12282159251) (lf 13087522846) (lf 8707718980185845383210) (lf 12282159251)) (node (lf 12953575583) (lf 8265096195010743402526) (lf 12953575583) (lf 12953575583)) (node (lf 2056415) (lf 1004407181648838694) (lf 2056415) (lf 2056415)) (node (lf 141303956283577) (lf 936825693676208140) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 106113677910169) (lf 1116998271643877440) (lf 1153051259327840312) (lf 106113677910169)) (node (lf 15503777927) (lf 7600923349557583544374) (lf 15503777927) (lf 15503777927)) (node (lf 16443580645) (lf 140752455188542) (lf 16443580645) (lf 16443580645)) (node (lf 3195139) (lf 8781415872393642328084) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 6789149506826970382372) (lf 13355786375)) (node (lf 16040583345) (lf 1144026463994478608) (lf 16040583345) (lf 16040583345)) (node (lf 8191291231262545068174) (lf 8855392028460266979400) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735787) (lf 8560081958509419560968) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 26939175854089) (lf 3252619) (lf 792724797909237798) (lf 26939175854089)) (node (lf 93696104730989123407757334) (lf 9150539907251877609496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777875) (lf 140751649488910) (lf 1777875) (lf 1777875)) (node (lf 66528306045013) (lf 7231862344203410636812) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 101715094462601) (lf 105564055535656) (lf 801737494722134064) (lf 101715094462601)) (node (lf 1441187618913452080) (lf 12885426216) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1843423) (lf 1004417077522071594) (lf 1843423) (lf 1843423)) (node (lf 2056427) (lf 8781713105571002810380) (lf 2056427) (lf 2056427))) (node (node (lf 10773348921001831055364) (lf 1117024662070427760) (lf 1071984262045827132) (lf 10773348921001831055364)) (node (lf 110514274869385) (lf 109964048269376) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 6493884492663606050824) (lf 16577798375) (lf 16577798375)) (node (lf 3293449) (lf 90170691387428) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1106053) (lf 3490073) (lf 882798996190953514) (lf 1106053)) (node (lf 31338833174537) (lf 1144001175226662928) (lf 1153035866970128452) (lf 31338833174537)) (node (lf 13893214411) (lf 139651667968076) (lf 13893214411) (lf 13893214411)) (node (lf 108807751456828358694338600) (lf 6272559592575707807752) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 110511187370117) (lf 3457359) (lf 7010555471708161441828) (lf 110511187370117)) (node (lf 7583703081) (lf 7526983234382605828120) (lf 7583703081) (lf 7583703081)) (node (lf 62127843418129) (lf 9150666041026793046100) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856913489) (lf 7674728314962298044424) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1243006692703223812) (lf 13086556176) (lf 6789194546121779052586) (lf 1243006692703223812)) (node (lf 66524279136281) (lf 8264961087021922041886) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288969) (lf 130856044986478) (lf 6510288969) (lf 6510288969)) (node (lf 8523800691) (lf 8707628891700623392780) (lf 8523800691) (lf 8523800691))) (node (node (lf 10671579275) (lf 13691805772) (lf 8560172052492199690288) (lf 10671579275)) (node (lf 1630403) (lf 1080973869248479272) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 1062972119417978928) (lf 942183) (lf 942183)) (node (lf 141304358887615) (lf 8707601871202370748430) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 1044936279357980728) (lf 1409359877)) (node (lf 3288686629) (lf 1144014369366392848) (lf 3288686629) (lf 3288686629)) (node (lf 100344827939109294114897932) (lf 7527172407557188288576) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976939) (lf 7674584199774221926408) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476885643) (lf 3162467) (lf 855774093315112996) (lf 11476885643)) (node (lf 12282388627) (lf 7527091320773662916632) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229322191048) (lf 140751649439752) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507192074417) (lf 6789041407241773760524) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1237015) (lf 139651063988240) (lf 8707691958588081111082) (lf 1237015)) (node (lf 136902151184537) (lf 9150449838557864919070) (lf 136902151184537) (lf 136902151184537)) (node (lf 9150593986187708924056) (lf 1044957720103157796) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 66528306077753) (lf 8707664920497642422284) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88521357615247) (lf 16644333688) (lf 1062950674377441336) (lf 88521357615247)) (node (lf 7822338331541218279556) (lf 1144046255204073512) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 129756532932668) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018081) (lf 8707718964792682594318) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11074183301) (lf 3277113) (lf 1044949473497514064) (lf 11074183301)) (node (lf 4093943821) (lf 1116998268757737488) (lf 4093943821) (lf 4093943821)) (node (lf 61028331806735) (lf 9150593972437638709312) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175177963) (lf 6789167505832317108232) (lf 16175177963) (lf 16175177963))) (node (node (lf 9961593089371192508422) (lf 3342703) (lf 1153035864822644772) (lf 9961593089371192508422)) (node (lf 134152365310100) (lf 9150449835259330035736) (lf 134152365310100) (lf 134152365310100)) (node (lf 1098997070630109380) (lf 122606285078542) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8892402629997261095088) (lf 855771899526365196) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 6715326495144419672198) (lf 927831144039825438) (lf 8781532978078582079530) (lf 6715326495144419672198)) (node (lf 140200551833759) (lf 9150666011339979096094) (lf 140200551833759) (lf 140200551833759)) (node (lf 1728667) (lf 140752454991910) (lf 1728667) (lf 1728667)) (node (lf 136904835801273) (lf 1098955282677465100) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15101075617) (lf 1080973874818842696) (lf 140750239547452) (lf 15101075617)) (node (lf 40136939708425) (lf 8265042165009354391606) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 1062977069569114216) (lf 15906676933) (lf 15906676933)) (node (lf 3260675) (lf 828743699323617300) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 8707610890496253411364) (lf 11208417415)) (node (lf 12819193999) (lf 1117005965339246608) (lf 12819193999) (lf 12819193999)) (node (lf 1712209) (lf 8265069198701746569292) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 828737102253850632) (lf 16175194343) (lf 16175194343))) (node (node (lf 44531361882121) (lf 3449251) (lf 8560118003799113007142) (lf 44531361882121)) (node (lf 135802102669479) (lf 819741997224230942) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777815) (lf 1062965520469164052) (lf 1777815) (lf 1777815)) (node (lf 1675405039932047444) (lf 9002749775282748817420) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 119307817394313) (lf 131954482479144) (lf 7674674293757002055728) (lf 119307817394313)) (node (lf 106115691323553) (lf 14227767336) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843297) (lf 1062972119015325738) (lf 1843297) (lf 1843297)) (node (lf 17249034477) (lf 1153055654421626892) (lf 17249034477) (lf 17249034477))) (node (node (lf 10846928731713944436742) (lf 900803493189845008) (lf 1099008059235991612) (lf 10846928731713944436742)) (node (lf 114912455598217) (lf 123158187999296) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 7010393326728413020168) (lf 16040911047) (lf 16040911047)) (node (lf 3244301) (lf 1044925284241702948) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 1098971778305130538) (lf 1597573)) (node (lf 26940786647049) (lf 109955994943504) (lf 1153055658985029712) (lf 26940786647049)) (node (lf 13893197963) (lf 136353267253326) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404873) (lf 792721504474628104) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 109961364447366) (lf 3391829) (lf 8707655926492527198244) (lf 109961364447366)) (node (lf 35737416572945) (lf 819738698689347608) (lf 35737416572945) (lf 35737416572945)) (node (lf 62128917192721) (lf 1004393985495842824) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129454063665) (lf 8781587002582412951560) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268876947) (lf 1335312) (lf 7674638261661448142890) (lf 10268876947)) (node (lf 66524279021593) (lf 109961766567966) (lf 66524279021593) (lf 66524279021593)) (node (lf 5973286937) (lf 950352990869733412) (lf 5973286937) (lf 5973286937)) (node (lf 16712130791) (lf 6567833600744187363340) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805747853) (lf 14227767331) (lf 1153035865627951152) (lf 10805747853)) (node (lf 55530505183301) (lf 1008918473160097832) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990885) (lf 1004407182856798264) (lf 1990885) (lf 1990885)) (node (lf 9445881518900173848766) (lf 8707628892800135020558) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 2483134469) (lf 3260715) (lf 107762877497404) (lf 2483134469)) (node (lf 4093992997) (lf 13825064976) (lf 4093992997) (lf 4093992997)) (node (lf 112713566560397) (lf 8855337980866691924032) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846266603) (lf 1153011673687425032) (lf 16846266603) (lf 16846266603))) (node (node (lf 42332338626565) (lf 3178857) (lf 1062939679261163556) (lf 42332338626565)) (node (lf 12416606357) (lf 9371765728147973521432) (lf 12416606357) (lf 12416606357)) (node (lf 1080987069898653896) (lf 950349690724188172) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419347177) (lf 1152999579327774732) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2080563219) (lf 878301993096364056) (lf 882798990016872490) (lf 2080563219)) (node (lf 35738356211743) (lf 9150485867354883948574) (lf 35738356211743) (lf 35738356211743)) (node (lf 761883) (lf 140751649669156) (lf 761883) (lf 761883)) (node (lf 13872496543862660726840) (lf 7231952416195958210572) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 8191075032088930599054) (lf 900825489529700416) (lf 7231979461982978293816) (lf 8191075032088930599054)) (node (lf 1630279) (lf 112162400469046) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 17181597756) (lf 7047258181) (lf 7047258181)) (node (lf 17248821441) (lf 1153035863346249742) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 140753058922600) (lf 2617319431)) (node (lf 11879669927) (lf 1008916274136809488) (lf 11879669927) (lf 11879669927)) (node (lf 100949364644900102929432590) (lf 7822338331533634011208) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906676941) (lf 8560054936911655288840) (lf 15906676941) (lf 15906676941))) (node (node (lf 10671480967) (lf 3482023) (lf 8781713118765142343716) (lf 10671480967)) (node (lf 31339772796967) (lf 9150485864056349065240) (lf 31339772796967) (lf 31339772796967)) (node (lf 729159) (lf 1004399483456716814) (lf 729159) (lf 729159)) (node (lf 1990771) (lf 140748226920460) (lf 1990771) (lf 1990771))) (node (node (lf 10330428896601853558792) (lf 1116982328389730334) (lf 8781587021274110623786) (lf 10330428896601853558792)) (node (lf 35738356260921) (lf 864791188308672552) (lf 35738356260921) (lf 35738356260921)) (node (lf 1126021966727823514) (lf 950360687853895722) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 9187586568371679461560) (lf 7674728317161321299980) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 319523) (lf 1144026468625399884) (lf 1071964470836232252) (lf 319523)) (node (lf 57730333745221) (lf 7822347328837284118582) (lf 57730333745221) (lf 57730333745221)) (node (lf 15369543845) (lf 140753327874156) (lf 15369543845) (lf 15369543845)) (node (lf 3326211) (lf 1062930883168141332) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13745036271623) (lf 3293511) (lf 6567806592340562624548) (lf 13745036271623)) (node (lf 16040583335) (lf 1144030862041055248) (lf 16040583335) (lf 16040583335)) (node (lf 44535523155985) (lf 8855446073854818779212) (lf 44535523155985) (lf 44535523155985)) (node (lf 140203773485263) (lf 8707691939896383438856) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10035389073414974177288) (lf 3187075) (lf 882796790993616934) (lf 10035389073414974177288)) (node (lf 7010591510958326464662) (lf 918821190502776862) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827015) (lf 116009886548010) (lf 1827015) (lf 1827015)) (node (lf 2007283) (lf 6789149493632830849036) (lf 2007283) (lf 2007283))) (node (node (lf 7969714099905612644488) (lf 13087719478) (lf 855780690384879664) (lf 7969714099905612644488)) (node (lf 141300197695665) (lf 17046683688) (lf 141300197695665) (lf 141300197695665)) (node (lf 1585320401457348688) (lf 140751649718314) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17181917428) (lf 792721504877281294) (lf 17181917428) (lf 17181917428))) (node (node (lf 10847144912192639614982) (lf 1008889885857349648) (lf 140753863868476) (lf 10847144912192639614982)) (node (lf 119311039013001) (lf 112163608428616) (lf 119311039013001) (lf 119311039013001)) (node (lf 9076870068535266164902) (lf 5460875831733246869512) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440913) (lf 140748495519780) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 855780696961564720) (lf 1597575)) (node (lf 57727112224777) (lf 123151745089552) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388872717) (lf 136353669906516) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803273) (lf 1062937482117349384) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 2885787659) (lf 3318163) (lf 8560090981101837107236) (lf 2885787659)) (node (lf 11216124835161333628944) (lf 918817891967893528) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 132505178595533) (lf 122604673794056) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488242360368) (lf 8781695088973470040072) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10268876933) (lf 107215269134352) (lf 1153018273038991402) (lf 10268876933)) (node (lf 12953526455) (lf 136350046027806) (lf 12953526455) (lf 12953526455)) (node (lf 16711885013) (lf 950360687451242532) (lf 16711885013) (lf 16711885013)) (node (lf 17114783975) (lf 7231916387398939181068) (lf 17114783975) (lf 17114783975))) (node (node (lf 10335977612) (lf 15033720928) (lf 936846584397135922) (lf 10335977612)) (node (lf 97926681115941660810297348) (lf 1008919572671741992) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 140752455139384) (lf 1990887) (lf 1990887)) (node (lf 17249067233) (lf 1153018271159943182) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4630814725) (lf 3227955) (lf 130852622024764) (lf 4630814725)) (node (lf 7315365931) (lf 16643981328) (lf 7315365931) (lf 7315365931)) (node (lf 130306155323533) (lf 9150503900445091135552) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943819) (lf 747672308961034248) (lf 16040943819) (lf 16040943819))) (node (node (lf 13758472325) (lf 3309929) (lf 8560145024297365651492) (lf 13758472325)) (node (lf 16443138197) (lf 113259898847256) (lf 16443138197) (lf 16443138197)) (node (lf 1990867) (lf 950356287794053132) (lf 1990867) (lf 1990867)) (node (lf 141303419347121) (lf 8707529812508821061644) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10671562903) (lf 13087473688) (lf 1071950177185005610) (lf 10671562903)) (node (lf 1432213955031851062) (lf 9150503881753393463326) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 1007691) (lf 1004399485067329574) (lf 1007691) (lf 1007691)) (node (lf 141303956299961) (lf 8781478918390379118604) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 8191210140077751713934) (lf 927848738507571264) (lf 7674728341350577111096) (lf 8191210140077751713934)) (node (lf 15503794375) (lf 131953610063926) (lf 15503794375) (lf 15503794375)) (node (lf 7852564549) (lf 1062965523287736382) (lf 7852564549) (lf 7852564549)) (node (lf 141303419248833) (lf 8560027921910960783380) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4765048839) (lf 3473729) (lf 140753461575790) (lf 4765048839)) (node (lf 12819243175) (lf 927853678659469328) (lf 12819243175) (lf 12819243175)) (node (lf 131405666967695) (lf 8855365006862502707272) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574823) (lf 6789194527430081380360) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 927828394254614662) (lf 3228021) (lf 765703200144965670) (lf 927828394254614662)) (node (lf 65424767508519) (lf 7822347312344609701912) (lf 65424767508519) (lf 65424767508519)) (node (lf 974919) (lf 1004407180038225934) (lf 974919) (lf 974919)) (node (lf 16846315699) (lf 6567779557548658819084) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330573028832560988168) (lf 327715) (lf 8781713122063677227050) (lf 10330573028832560988168)) (node (lf 11806208975238779568176) (lf 1008906378532012072) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 794719) (lf 950363986388828202) (lf 794719) (lf 794719)) (node (lf 8523833459) (lf 8707800028486463782924) (lf 8523833459) (lf 8523833459))) (node (node (lf 1368227) (lf 1144030866671910996) (lf 1071971067906097212) (lf 1368227)) (node (lf 99135754527527676485877828) (lf 9371900852629469298742) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274535) (lf 5460866824533992112136) (lf 7047274535) (lf 7047274535)) (node (lf 3547567) (lf 765702107344224292) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133852274697) (lf 3539273) (lf 7674611236765148987428) (lf 40133852274697)) (node (lf 1071961176731369638) (lf 1117024657037197328) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 62128917192783) (lf 9150539936938691559502) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718439) (lf 936823494652952584) (lf 17114718439) (lf 17114718439))) (node (node (lf 1204243) (lf 3383707) (lf 140748628918310) (lf 1204243)) (node (lf 9076653869361651826838) (lf 1080950779504033822) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1630359) (lf 122607895838776) (lf 1630359) (lf 1630359)) (node (lf 16712114405) (lf 6494019602851450667020) (lf 16712114405) (lf 16712114405))) (node (node (lf 7969822190145161560200) (lf 1008906383028650038) (lf 1062946276330930224) (lf 7969822190145161560200)) (node (lf 1153027620231119024) (lf 1008911876090232872) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 141302345375905) (lf 116010288382000) (lf 141302345375905) (lf 141302345375905)) (node (lf 2089087) (lf 1044923084010487822) (lf 2089087) (lf 2089087))) (node (node (lf 1035927981061849222) (lf 10603446288) (lf 8707800055974254477374) (lf 1035927981061849222)) (node (lf 7969930299079227113608) (lf 131954818023496) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500738633) (lf 6272532570977943535624) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195157) (lf 91270203015206) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155655) (lf 3408153) (lf 828755800662409258) (lf 155655)) (node (lf 31339370061863) (lf 1008893184392282128) (lf 1153052359242137662) (lf 31339370061863)) (node (lf 1663051) (lf 123158993305676) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820872) (lf 8559928836122088685576) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 79791760605864921497911300) (lf 3359055) (lf 6567833613938326896676) (lf 79791760605864921497911300)) (node (lf 1450033) (lf 86871619387416) (lf 1450033) (lf 1450033)) (node (lf 44535388905489) (lf 8855446078252865290324) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856946281) (lf 7674701293364533772296) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1220629) (lf 13086556195) (lf 8781695105466144456742) (lf 1220629)) (node (lf 66524816023607) (lf 7379517371482252951582) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973385289) (lf 122609506451536) (lf 5973385289) (lf 5973385289)) (node (lf 2023543) (lf 7231889365801174908940) (lf 2023543) (lf 2023543))) (node (node (lf 1269907) (lf 13423108168) (lf 8707718983484380266544) (lf 1269907)) (node (lf 565315) (lf 927851479636181032) (lf 565315) (lf 565315)) (node (lf 9445746397715736690848) (lf 1004417077924724784) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 115457101795695841518534718) (lf 6493992582353198022670) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 1044932980823097394) (lf 7158066364012550996100)) (node (lf 1400875) (lf 864791188308672528) (lf 1400875) (lf 1400875)) (node (lf 100344827885064449117683724) (lf 136355548954736) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1117024664621465800) (lf 6789140484234552836104) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 13624254603) (lf 3490145) (lf 8560118002699601379364) (lf 13624254603)) (node (lf 1378164161762451490) (lf 100065759117336) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 132505178579145) (lf 1004417075240370184) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107185) (lf 720654015100207116) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14295408773) (lf 131954482479120) (lf 7010591503803715354666) (lf 14295408773)) (node (lf 12953526425) (lf 7822284265248361283614) (lf 12953526425) (lf 12953526425)) (node (lf 16711885001) (lf 1004407181514620964) (lf 16711885001) (lf 16711885001)) (node (lf 66528440393833) (lf 9002803818478277361676) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10551960982613777399822) (lf 16107044931) (lf 882806686598266936) (lf 10551960982613777399822)) (node (lf 125908377215173) (lf 1080987063388209192) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 122609505796156) (lf 1925283) (lf 1925283)) (node (lf 141304358904033) (lf 1062927584633257998) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 10000375941) (lf 3506487) (lf 1071961175657136190) (lf 10000375941)) (node (lf 4094042125) (lf 954868679756480528) (lf 4094042125) (lf 4094042125)) (node (lf 1062962225558880396) (lf 8855392024062220468288) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941613) (lf 1153012773199069192) (lf 1941613) (lf 1941613))) (node (node (lf 43432789811215) (lf 3211631) (lf 1153029267752779812) (lf 43432789811215)) (node (lf 101167016476820) (lf 139648178307096) (lf 101167016476820) (lf 101167016476820)) (node (lf 102762089264516544363790356) (lf 1062965519932293132) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419117745) (lf 792721504743063564) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10671546503) (lf 864780749256523806) (lf 1153025969620500522) (lf 10671546503)) (node (lf 17114341567) (lf 9150539910550412492830) (lf 17114341567) (lf 17114341567)) (node (lf 1826971) (lf 1044957720237375526) (lf 1826971) (lf 1826971)) (node (lf 136905641238713) (lf 1044912086343712780) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 123705863954585) (lf 1116999922857476160) (lf 882809985133166652) (lf 123705863954585)) (node (lf 8486430125394151096454) (lf 9150449851752004452406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241477) (lf 1062965523690389572) (lf 15638241477) (lf 15638241477)) (node (lf 3219847) (lf 1153014973027663892) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134610055) (lf 3195205) (lf 747687702123823140) (lf 10134610055)) (node (lf 16040468623) (lf 954876376337989648) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092566125297806) (lf 8855446071655795523656) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194347) (lf 8707655911099364409352) (lf 16175194347) (lf 16175194347))) (node (node (lf 44531361898505) (lf 3375481) (lf 8560081975002093977638) (lf 44531361898505)) (node (lf 101717107957927) (lf 9371900836136794882072) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827033) (lf 140752454795278) (lf 1827033) (lf 1827033)) (node (lf 1675405039932162148) (lf 7674584201973245181964) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 88520954912905) (lf 109964249595944) (lf 8707664940288851722288) (lf 88520954912905)) (node (lf 106115691389105) (lf 13422362664) (lf 106115691389105) (lf 106115691389105)) (node (lf 1827023) (lf 1044951123436044330) (lf 1827023) (lf 1827023)) (node (lf 17114816755) (lf 9003074034455920082956) (lf 17114816755) (lf 17114816755))) (node (node (lf 15369281669) (lf 1144046259834699888) (lf 1099005860212703292) (lf 15369281669)) (node (lf 114912455614601) (lf 112163071557696) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 6567671468958578475016) (lf 15638257863) (lf 15638257863)) (node (lf 3326217) (lf 855774099891798052) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138821) (lf 3522841) (lf 936842191719497770) (lf 1138821)) (node (lf 57728185999399) (lf 100059182333968) (lf 8707908152260916215888) (lf 57728185999399)) (node (lf 15772262603) (lf 116562057658446) (lf 15772262603) (lf 15772262603)) (node (lf 108807751488355205487591464) (lf 7674512142180183867400) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 83572078723204) (lf 3490127) (lf 7231916400593078714404) (lf 83572078723204)) (node (lf 4362477585) (lf 7822131139562495524888) (lf 4362477585) (lf 4362477585)) (node (lf 62128917192777) (lf 9372026969911710318676) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913457) (lf 1153029265873731592) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10182981044251920580612) (lf 100066497314832) (lf 792726996932493354) (lf 10182981044251920580612)) (node (lf 35737953443865) (lf 8855256897381701435422) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120967257) (lf 130856850292846) (lf 8120967257) (lf 8120967257)) (node (lf 8523800631) (lf 8781415867995595816972) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805797013) (lf 13825064995) (lf 8707746005082144538672) (lf 10805797013)) (node (lf 1663171) (lf 1117002666804314152) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 116010422599730) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445881521099734106334) (lf 1153011674090078222) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2483101701) (lf 3326247) (lf 1062950677867495480) (lf 2483101701)) (node (lf 4094042155) (lf 12885426192) (lf 4094042155) (lf 4094042155)) (node (lf 130306155323595) (lf 7600959383852160712768) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742763) (lf 8560027915313891016712) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624500363) (lf 3228003) (lf 882795691481989156) (lf 13624500363)) (node (lf 16308953267) (lf 7822239225953552613400) (lf 16308953267) (lf 16308953267)) (node (lf 1080978823360118984) (lf 140752454746120) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 141303419363537) (lf 639588116927201292) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 2080579607) (lf 89620398538776) (lf 8781478934883053535274) (lf 2080579607)) (node (lf 1116998273120780440) (lf 9371810767442782191646) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 761939) (lf 1062965521542905892) (lf 761939) (lf 761939)) (node (lf 13872496543863466164312) (lf 1153019370537369612) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 105014166282395) (lf 16643981379) (lf 1071957873766400056) (lf 105014166282395)) (node (lf 8412634141899923931268) (lf 1144050653250650152) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 129757338239036) (lf 1876069) (lf 1876069)) (node (lf 17249018049) (lf 7674728318260832927758) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221666949) (lf 3178813) (lf 1062963872007028816) (lf 13221666949)) (node (lf 7315365925) (lf 918844280247222288) (lf 7315365925) (lf 7315365925)) (node (lf 100949364644900102929465414) (lf 9150666030031676768320) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726093) (lf 765686707470549000) (lf 15906726093) (lf 15906726093))) (node (node (lf 10671480971) (lf 3375473) (lf 8707908128071660404772) (lf 10671480971)) (node (lf 134152767963284) (lf 7527172385566955733016) (lf 134152767963284) (lf 134152767963284)) (node (lf 972894631594852500) (lf 1004392886386851854) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9445818464107209818288) (lf 936836692819181580) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1253401) (lf 954870333990141982) (lf 1153029268155433002) (lf 1253401)) (node (lf 17114325151) (lf 9372026940224896368670) (lf 17114325151) (lf 17114325151)) (node (lf 2056395) (lf 950356289807319082) (lf 2056395) (lf 2056395)) (node (lf 9445854497302812360920) (lf 140746884087820) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 123708011454617) (lf 1144024267454660680) (lf 936856480001851452) (lf 123708011454617)) (node (lf 57729796874311) (lf 9371846809433940754486) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 140753059340392) (lf 15906676901) (lf 15906676901)) (node (lf 3285391) (lf 7674674278363839266836) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 8781397866791225835556) (lf 13356032135)) (node (lf 16040583339) (lf 1144027563506122768) (lf 16040583339) (lf 16040583339)) (node (lf 44535523156041) (lf 8855365009061525962828) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203907735759) (lf 7010591485112017682440) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 44533509398541) (lf 3473785) (lf 8707691956389057855526) (lf 44533509398541)) (node (lf 105015642841255) (lf 10603528222) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728711) (lf 116009483894820) (lf 1728711) (lf 1728711)) (node (lf 16712114419) (lf 1153011673955860492) (lf 16712114419) (lf 16712114419))) (node (node (lf 119309428072601) (lf 136350381572136) (lf 8560118009296671146032) (lf 119309428072601)) (node (lf 141300197744817) (lf 15033172008) (lf 141300197744817) (lf 141300197744817)) (node (lf 12986944728738600517712) (lf 1071972721200316458) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16846332141) (lf 666610814203101198) (lf 16846332141) (lf 16846332141))) (node (node (lf 10847144912192706764834) (lf 918817891967762448) (lf 140753326932028) (lf 10847144912192706764834)) (node (lf 119310502109321) (lf 131954281152576) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 7674476113383164837896) (lf 16040911015) (lf 16040911015)) (node (lf 3162383) (lf 1062939682751217700) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 140748898172970) (lf 1138823)) (node (lf 57727649128485) (lf 112155286634512) (lf 1153055660595642472) (lf 57727649128485)) (node (lf 8634004080183119200394) (lf 139651802185806) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835915977) (lf 87970057519112) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 109961364447364) (lf 3473749) (lf 9002803831672416895012) (lf 109961364447364)) (node (lf 62126769446953) (lf 10200875032) (lf 62126769446953) (lf 62126769446953)) (node (lf 101553901283135817486237712) (lf 950352988990685192) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510992464) (lf 9002947931467330224136) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10268876947) (lf 548880) (lf 8560081977201117233194) (lf 10268876947)) (node (lf 11511056563710617518104) (lf 113260301500446) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 8120901657) (lf 1004396186398179364) (lf 8120901657) (lf 8120901657)) (node (lf 16712130743) (lf 6789194529629104635916) (lf 16712130743) (lf 16712130743))) (node (node (lf 87971266199692) (lf 14227767363) (lf 8707908134668730171440) (lf 87971266199692)) (node (lf 42336097181701) (lf 1080976068271767592) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876163) (lf 1044957721445335096) (lf 1876163) (lf 1876163)) (node (lf 9408965512754617893054) (lf 792711603769704462) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630618117) (lf 3178801) (lf 114359947362364) (lf 4630618117)) (node (lf 2885984269) (lf 14227767312) (lf 2885984269) (lf 2885984269)) (node (lf 130305886871693) (lf 7600977398250670227520) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726091) (lf 6272640657369000624136) (lf 15906726091) (lf 15906726091))) (node (node (lf 5167521805) (lf 3211625) (lf 1071946878650122276) (lf 5167521805)) (node (lf 16443187379) (lf 105563317338136) (lf 16443187379) (lf 16443187379)) (node (lf 696403) (lf 1004392886252634124) (lf 696403) (lf 696403)) (node (lf 132507057856721) (lf 6272559594774731063308) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2080563207) (lf 10200834072) (lf 936842186350624810) (lf 2080563207)) (node (lf 69823350956087) (lf 9371846796239801221150) (lf 69823350956087) (lf 69823350956087)) (node (lf 680011) (lf 140752454975524) (lf 680011) (lf 680011)) (node (lf 13872496542763149099064) (lf 7674674273965792755724) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 8191210140627843104918) (lf 900827140743299136) (lf 7674701319752812838968) (lf 8191210140627843104918)) (node (lf 5302198343) (lf 113261912113206) (lf 5302198343) (lf 5302198343)) (node (lf 7047258149) (lf 17181696060) (lf 7047258149) (lf 7047258149)) (node (lf 141303956250849) (lf 765699907515662356) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 1071986464424575084) (lf 4764803079)) (node (lf 12819243179) (lf 1080973869248479248) (lf 12819243179) (lf 12819243179)) (node (lf 100949364644899552838074382) (lf 8265060189303468556360) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1080994218402152652) (lf 8707628889501600137224) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 113810124955783) (lf 3506545) (lf 1153051257985663012) (lf 113810124955783)) (node (lf 34638441930791) (lf 9371846792941266337816) (lf 34638441930791) (lf 34638441930791)) (node (lf 974937) (lf 1004403881503293454) (lf 974937) (lf 974937)) (node (lf 8255348851) (lf 6125057699778824273932) (lf 8255348851) (lf 8255348851))) (node (node (lf 10330573011789929414664) (lf 1116999920575774750) (lf 1153035865225297962) (lf 10330573011789929414664)) (node (lf 35738356260913) (lf 900819985864507432) (lf 35738356260913) (lf 35738356260913)) (node (lf 6510321749) (lf 1004403883382341674) (lf 6510321749) (lf 6510321749)) (node (lf 9445854497302006923448) (lf 8707745985290935238668) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 352291) (lf 1008922875703066708) (lf 140750642249788) (lf 352291)) (node (lf 48933166948361) (lf 9371873831031705026614) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892455) (lf 140753461993582) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 1071938082557100052) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13745036271621) (lf 3342663) (lf 6789167521225479897124) (lf 13745036271621)) (node (lf 16040386703) (lf 1080987063388209168) (lf 16040386703) (lf 16040386703)) (node (lf 53331750412361) (lf 9150593979034708475980) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718443) (lf 1153022668803866632) (lf 17114718443) (lf 17114718443))) (node (node (lf 10035389090457605750796) (lf 3219847) (lf 936839987327369254) (lf 10035389090457605750796)) (node (lf 9076653869361651925158) (lf 927828389891735582) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023647) (lf 122606956314666) (lf 2023647) (lf 2023647)) (node (lf 16712114405) (lf 747674507984289804) (lf 16712114405) (lf 16712114405))) (node (node (lf 7969822190145161576596) (lf 900819991971561526) (lf 882802288551755824) (lf 7969822190145161576596)) (node (lf 141300197695649) (lf 900825483422728232) (lf 141300197695649) (lf 141300197695649)) (node (lf 1585320401457315920) (lf 140752455024682) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17181917420) (lf 801728704132038670) (lf 17181917420) (lf 17181917420))) (node (node (lf 12282290311) (lf 1080947480969019408) (lf 7674728344649111994430) (lf 12282290311)) (node (lf 128107132035209) (lf 113263120072776) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 720654014831771656) (lf 1908841) (lf 1908841)) (node (lf 3490065) (lf 765703206855852070) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204363) (lf 3260709) (lf 936845490254381104) (lf 1204363)) (node (lf 31339370061833) (lf 131948911853584) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928820162573) (lf 139652204838996) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052579048063176) (lf 140748226887688) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2885804043) (lf 3375457) (lf 8707664933691781955620) (lf 2885804043)) (node (lf 16174817457) (lf 954846689523728408) (lf 16174817457) (lf 16174817457)) (node (lf 123709085573321) (lf 1004407179635572744) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312604388730732592) (lf 1153049057083326472) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1253525) (lf 109964249595920) (lf 801734196187250730) (lf 1253525)) (node (lf 12416639129) (lf 139648580960286) (lf 12416639129) (lf 12416639129)) (node (lf 14564368537) (lf 1004403882979688484) (lf 14564368537) (lf 14564368537)) (node (lf 17114783927) (lf 7674638245168773726220) (lf 17114783927) (lf 17114783927))) (node (node (lf 10738630796) (lf 15033172035) (lf 1044932977064640562) (lf 10738630796)) (node (lf 97926681115943859833552900) (lf 1080977167783411752) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 116011227922492) (lf 1892547) (lf 1892547)) (node (lf 17249067201) (lf 828740400788733966) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 9463472261) (lf 3277107) (lf 134151156957244) (lf 9463472261)) (node (lf 7315218445) (lf 17046683664) (lf 7315218445) (lf 7315218445)) (node (lf 130305886822541) (lf 8265069192104676802624) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 7674593206973476683784) (lf 16040943787) (lf 16040943787))) (node (node (lf 112159649513604) (lf 3342697) (lf 8707718976887310499876) (lf 112159649513604)) (node (lf 12416491669) (lf 116558433779736) (lf 12416491669) (lf 12416491669)) (node (lf 1728659) (lf 1004399483322499084) (lf 1728659) (lf 1728659)) (node (lf 132507057660081) (lf 1153002877862707212) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268893319) (lf 900809545872900120) (lf 1098971775351881770) (lf 10268893319)) (node (lf 12953575607) (lf 7822347315643144585246) (lf 12953575607) (lf 12953575607)) (node (lf 614427) (lf 1004403883113906214) (lf 614427) (lf 614427)) (node (lf 136905775456441) (lf 1153022669072302092) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805829785) (lf 954868685058244672) (lf 8707800052675719594040) (lf 10805829785)) (node (lf 13490512007) (lf 136351656640566) (lf 13490512007) (lf 13490512007)) (node (lf 7852564517) (lf 1062972120357503038) (lf 7852564517) (lf 7852564517)) (node (lf 9482770504547611443392) (lf 6494019607249497178132) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 140753864228980) (lf 9597689991)) (node (lf 11879637135) (lf 1008918473160097808) (lf 11879637135) (lf 11879637135)) (node (lf 113813078204559) (lf 9150512912042392404040) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826572574799) (lf 792708305234821128) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9346855575561) (lf 3277173) (lf 8560054953404329705510) (lf 9346855575561)) (node (lf 34638307680295) (lf 9371873814539030609944) (lf 34638307680295) (lf 34638307680295)) (node (lf 581655) (lf 1062965520066510862) (lf 581655) (lf 581655)) (node (lf 9224480056519836713138) (lf 6789140486433576091660) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573028832560971784) (lf 1335336) (lf 9003074050948594499626) (lf 10330573028832560971784)) (node (lf 1441187619047702584) (lf 1080963973643681832) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778319) (lf 1004407181917274154) (lf 778319) (lf 778319)) (node (lf 8523833451) (lf 1153035863212032012) (lf 8523833451) (lf 8523833451))) (node (node (lf 1400995) (lf 1080987066810892384) (lf 1098992666072973372) (lf 1400995)) (node (lf 99135164195684672269221896) (lf 8855446061760190873654) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927719) (lf 720652915320127496) (lf 7449927719) (lf 7449927719)) (node (lf 3178761) (lf 792723705108496420) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40134926016521) (lf 3391821) (lf 8560054952304818077732) (lf 40134926016521)) (node (lf 1071953479747289230) (lf 1144046255204073488) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 53331750412305) (lf 9371900865823608832078) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911055) (lf 1044909887320457224) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422724115) (lf 3441023) (lf 8707718977986822127654) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 1116979577059868702) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023575) (lf 14161281084) (lf 2023575) (lf 2023575)) (node (lf 16443547861) (lf 6567806579146423091212) (lf 16443547861) (lf 16443547861))) (node (node (lf 1269787) (lf 1008913531129298998) (lf 1071953475719888944) (lf 1269787)) (node (lf 1153027620231119008) (lf 1080969471201902632) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1153045214564909264) (lf 122607358148656) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 14093884496544902529118) (lf 1062937482520002574) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 26940786663461) (lf 864777994168942608) (lf 8781587032269226901566) (lf 26940786663461)) (node (lf 8560226109437932765320) (lf 136352864600136) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642313) (lf 6493893499862860808200) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277077) (lf 1044926383753330726) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p34292 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a340f24e1b8d72386c150400583ea001411452939cfa4a7c9498e52a53f06bc716825719433284731529d814a08aa94dc0ad0aa94a5e29385009c37386c1bc8e98903f1ae42e185e90c4107be0e98849109a23d44658825103e07bc0f685890002079294ac0670a0115e627484eb0af14a4e0d782351c59162e2c581f4a523093c73e486d913a21b2946c7cb10354a2e21b8554a50f10d42aa528583c206bc7168e7d049a08d41278def1ca63a4c93bc0a52521383e1df8026994b0e1c261839c8767172c0d78e2d005200f401c80351d1a383c6f7838b09960eca650c2411cf9238e35086228faf01bc0fe47598fae238a3a8c75109d61d6245cc8e511711fae47b87ea91bf18c474a47c18f82002a3e2c7c5001523761c7855491b71a3c30448b38c821552331c8db11ee22da14ec663053920e61c583b3887e0eca1cfc3870b7a130c1cf4433886615520d7c1af1cc6076c41c81e9009237bc1238e7c907306bc73185cf1d26092473e480f91ea20e23eec15d0fba203a428c54f08891f4e3e988e08f9f1f3c41c483780d61402418c38b076520a643587d99196237a3e7c8f5109d1f2e47a88248f871f2c41446d78b1e1f5c45946d58c6a18dc2aa4663904a23d441b41fb8b5a009c0fd85ad004e1c840a582fc87971dc474c42db91ee20c20d7c1af250e4a1493a8e8d07963a5c93b8e7103b60b6c02481e90b923a443968e7d1c1e130c2de8e7106aa1bb446e87cb10a20cc216dc2db035d0f2e0d781db0ba607a402482db9bde39f411d82551ca506be0d78e7c854b03fc15241af9c7e0b6c74381af1ca649dc738835505ae075412d82591d2a38142ef805903ea20943e1884f066106be0d78e970ba6076c1e542db9cfa06bc74b85d303b60b6a1e5c23b1bde01240f442dd907223d442441af9c7e49dc73881db251a0b5c7438e7d035e3a442e482db83d201246f78257252506be93b8e71041e177439685b3250a383c36a860d07924a5c37688d90f86209493b8e710e5a16cc9428e0f041e177436a860d07924a5c37688df0f9e21ac30482dd05b60b5c9458e6b0dc206bc1ea83cb1d190f561c580510baa0eba1e5d2851c1e0f2494b92771ce2083c2d98ca519420e1c01d83d507960e7c271889b0fb2222c47f86630c923a4a331c8c5115a1a142ee85b303aa32942e786570c5618cc31c858f1d2a394c36b92710f02198c2048450835f4a147078419035e3a341c3803b073d06be93b8e7105ae3a1c94281db1946329c1c580510baa0ec4268851d0a32147c94d8e9308664a5436e85550eea386c1b781af03a14a6e34286871d323a541b792998f1a1efa94bc4c109863a343e3c38b00a217541d846d5a4ee39c439685b305ae3a1c9458e6b250a383c0ed88b70f8e236c37686e70982130c36a8e8d071601442ea83b31cfa4a54749823d04ae394a94ace7d05a210fc6f7823b0562394c00f9290a51b38fc9428e0f24ee39c493a8e8d0b7a130c9468e910e5a4a54376480183aa07ba3e9c7d310014a5610785dd03aa23643e1882503dd4a360ed85c903d2012473e9295251a37ba94ac5c903b607a40248def1cfa003c94892938476394a948c63904554a3e31c8656a51b094c749528b83aa4a1470792771ce203fc36c82d5055220e43e1886511b249d474683870b7a00ec26186e9073a1c9439683c91d223a643618626a50b076c02692851d26173c0f45289904e20ee47b883aa50f0974743400783b2083c16a8006a50b4a146f781951c354a161298e7c800f101400382a8a50713b417e52818822111293fd253033949f628d84d0a4f71fb4434c8e510d149de93a8e8d24f600a40268e0f05660b047358e9703b203fc36c84c3022249dc3fd527ba4ea3a340ed81e9057e0acc16085af1c1e39ac74b927981fe130c0ec86d90dd6236493bc7c310720aaa93ac1db00a217540f452738c8602bc115527183ae01640f8526f8fe649b647e8810a4d7138c40988ed1135317662e926d24d612142378a6a98bb31749358a5708e6294262ed26f18b211d462e526f891a12046294a9586220c1c1898a9495530c2c18a8aa8a4db124c243847b18dd49ae52e8a6108f2293a934c0550bba07c2933c4e709ca06240578554a4cb1c2439a926386c6498647588ed10b515e62b2857b0af21e3c2a78462969b2d345798b350c022cca43dc8d510f52d365a68aff0bfe2bf25a6c6030c0a2d32314c6c10c4f18a42c88626a4bf082c0ff8e2ea4bb06140da525b8ace491292cc1d503a6075c83052578c761a0a31ed233037a063401344058bba07ca1ffc40509d20ffa31dc63d0c76155292ac52902f1494e0c38189004d4946294817aa49f2284308c8f91129183e30885890c1d49362048424911f105423547db8fb6223a925c34f1801136e27084db0f0149262b383bb081a126423252478aca127c922c3bb08d1490e1dd8565093e1192920c565094a15fa91fc40d088148f671c8e5d041e399291dc5630a2e04bc18981a92473057491bc81111fa20120bec781102e22a4481417382fa13b40b952358bb218c433052338286062c0de52318b8a187a917c64f245b19542d6522b8a2e0c343995229866a488a913c55d0a0a155c2b95225830a06da911c139034948862ac848b0849487e2ae84950a2215da90ec5590aba122c90dc5110add486605180a70aa9) (ReplayFast.packedGroup 6 0x4bc0d248d38ad2216c42e88ed11aa23ac46987350d3a1c1c32c878e86bb49841ae537d8df61d4a408c60110214dee969815c907f20fc1b153798eca1d8c2d653778aa61de243cc8ed10f14dd696a8154a6e319449b853738a2a05729add35b02b94dc632685aca5671e6c3b092b2a6df1d841a793428b0715943d8858291fb1cd447388fb91fa158447d8780a56715a4959483d91ca20f29b6cca10e694dae3d587610ad21c4c95952bf8e2e1bec95f4e719ce2136426b817ca6d31c5c1928756a6cf1bec1958750a6cb0c2c9b1c70b0e694d863238776a6bf181403f839307c54d4628f9350a6bb03dc10f80f4a48b15ac06d9244898f12dc26348af8ac622ba408c56306c6215c42d88fd11da204447581a526b7138439a53598c664c4a9abc31106c5234634f88eb11da23429a3c51d268d4d560ed82c8a6a71d5c2f38500a6671e643898752a5970b2496582caa64f0ce438483110ac604bc28b9333264d1f46005889d0fa14b6e2b192daa6a31c0c960534f825e05629a0c07b02b9488e2b1833b24454b2e02681e89c8b0eec9654e3389fa05d2405c87b1015218e39a865f268223ba3fcc8630ff11fd696987f4910f3a7471982051c89057e47e888682ab057c26c8154a69b1ec498453438ad24d0a9a5c4a708914d26969885aa68f12e426852c789724b1a412c4b910494d164308364a6871e6c3388792a6831a7499fc8d511a54cf627684ff0ea5133638a86130e9d0e9e1d384cca6771c043bc53398ad21e64389879089a31be4268533790ae0d8a960c4b9258148f6873822524794cd632f869ca66723f442b88e7100a0d8c39a822302b94cc6250925a91bf158c46f4835863e20d20bec56102f90bde28b82f6a59f4c7c39952858ac24a12095c12b259d4cbe3d9932d853e0df2995c40d0aa90b9e16782e705994ca605e819ca64f204447d81a50a821e0217bc159080a1cca17ac2f509fe0bda976d2ed0e5d05f60be81a4a64b1c7c982c5690f3e4c12991c70309a14c8629292eb82820c7c97548af834a22bc1b1531f8c2223a293ec4b924f94c7625b839309894c6e01f80be908323f442053198cee4c4a98bc2c303314c5695288e6913323f444c84e2a6271c6438e85aca6231dd43bb8633261f172c32b530d8a824a4a985c4b90242147c26853098aca12ac290857e90c3218c43053079202223646a888ca60b1d843c8530380fa0572980c7030ee94bfe1938172a5fb1ed42c152fb8f3a160a97cc51325ef17fc39a52f18aca070c9784341830a0d022b7c50d091e15ba97ac5e90c454bce90c8026a5e305241a49224a5df1d8c3ba52ed89ba0f82975c11f02ed4ba638b8752a5cf12a42bf52e58c324b7c2d652e389be055a970c07d02ad4b7e32687650ee54b7628684910ae14ae642b885f11fa22a440888a72572069296dd291025e22ac0d2881990c6206296cc5530ee921164768844a5af056496ac8a325a723b440452d18e2a1c442d652cf8236009a46fc8df03494b3642b885f11fa22a440888a7034a14d42b94e97866e3a5c950483f907e23ea965c66f08c54abe9578810a5531da43b385ac902f205c9548360a59312e426852c78742133280ed02b06b64072962c4b909994b0e45488a6a583048426852bf86421d4a95ec6330d42074a91bd23702b1025e2b4834f0ce21e5204ac095001a025a716c6191c59238e2f185c311c54aee32c869ca57313642b952b78bee0c043ab52b58cee19f42d652b38ce21e3a334c7a10e2615a437786f70ec21e3c332c6650cd216b2958c52b02ed39c62b08e70a55f23f444f43418ad60d040a481b69ce315cc44f88fd102223ec73852ad8a56386a403c50b096e201a955c8a7255322a442f52a78a4e18743ab47bb8aca148c3dd52a591fa23ea951c6530eed4a862b0870f066e1e0294fc89f244d4a7608f8198a5271584387833b0f011eee0e687baa52314442b952858f023a5e47d88fd10ae0d7a74ac11d022a009a651c56519453a4e2b285829d0f0eec20147bb8f76160a44ac4b70a0a13249279226900f13240ac889511f2201a738c1a509c21e02651c523194539ae09e81769c7f178c3c74e2d8e2615a430985ad0ed219943c74e1b828205da702c6ef0dee16b2653c8a9102d328e3d685829943229c45488f091bf0d7c457c811107f23f442b483582821c7c17c48338a36133a412c3a1099d2036189851702b91f5e043882511ea1f7a2f9c5f30be214022c5c1dd0be61f5a002c1af1c5a0014650440591e20f2e454880c8767170c31041d38b86195a004c1df253900169428e6b07663a5c36c81af1c5a16fc9498e8703a6328c65383cb1ca6001471f81dd04c2097c2028e951c0a027c114883311ca20f445782a705560b4416980091ce2163c11c85d70bb23a4c0fe8e91103e01bc036873f0e9a1402002c3cb1ca64a1473583b31d2e1b640d78e2d25263a1c0e982df054e20fc465882b106a162c70282671d2a18c42ef80048b17027c02c858b04510f2e9428e6b07663a5c36c81af1c5a4a4c74381d304b2095412d8e051c7e3a5416f80590bbe0a9c94481f4876706bc71683b30b760f2c749440584aa098446f8e5287670ecc74981af252238b21d9c3b31c363a442028e7c83cb074c0f24405a5263a1c9428e6b035e38b40e982351ca6096412a8e051c7e016416f8205080a)) (q (ReplayFast.packedGroup 6 0x519e9298198a8cb0edca11523f893a48fa976c07f0c0a4bb2a31c7990ec25186389878ea8bf13a427e8178a7d302f49f4545d8baa20c2940c653094e02ec940545b89be1142a2cc47124d1515e3708778a897047ca2554558cbe115422984df28a714fc0d15451877612c2a27c67d0cee3812a26c6330cad512e1958172a89313ec23554478ec2500e3cd9402a88b194c25384412887153c3bc5441a5ae15c2a1fc04b075d50f609780c702ae50ee96993faa873028405f543789424fc2a1ac4ab286714842c05431830a50be0a481b7869206daa16c3b7018e4fec43c83e0a5c70f8c1f084c325c54dee9bd93faa7ef145437084d307220f8c9fb83dea857153c223542980e61002a13c05f0121505e3849416a84b04bca11c0c711c950863c8878f066619640d48453283f223440a541da6f21552a0dc43d017d50662708732a82f197c3bf5415818203d2a09c4fb0ead504632992a3271a153c222844100960ec2a07c71b055e1b7aa06c53d0efd502e2a08780a813486405f530da4da4a94911d30d2445501e28c9322a80b1e743b094038e3e0d2c3c854018a3215fa9ffc7090efd4ff69f2840526c54f1e0208090828b05149e353e781764f9a9fdc813111623929fcd3e5080a48aa9fbc4df0e5a05729fac6470d354fce3848780a74303049d05363861a4d8a9f8c3bb08c94fbe28d9322a7db1d843df53eba6f21dd29f4c0bb004d4f9e2088442a7cb04cc186815ca7c70edc22853e18bfe4bb2476c5d5059d052e0a588eca7bf148c3db857ea7bb148c3d6857ea7b720c42e685d10ef14f663398466a7af489c927d24f09894f5630888a10ae54f4e4418896a7a3131c30893cf914215c23edc7db11ad4f360a18026a79714442bb525fa4be10029e4c07307bd4f1e1568104a78b17441d7531fa63e13129e1c40d08c54f0629f8450a77f15c492784c8a77b050c08253bb89a60f5416753b98c8e1dea9dbc7610f254ed63e88870a767171c1d752e5a5ca1cba9d8c7c10ff54ebe31f822aa5bb057496992dca73b1d843c8535f994215da972c4dd07b94b764518576a59b49b444f8576a5731d843c752698812113a92fc4fb0ea939160af844e9c5b013c1d74aa9885e155247cc02d0212021c3e287e091ef0eec1fd48f580ca1402476c145004d23ae30992e491cb157c9ce48a78a56229a2aec55d259923562ae92b88c7b15ac31e48cd8a0e4d7a465c7a11c5922562ab8894918b128472248c18aba4b7245fc311155122c6104925e854b076415248a9842249a20d3c563034d07b60ea81ec8aef15742bb42a983b20aa2153c1d9054d0aae0ec82aa83e307540f841f583aa07d2114c1d704510e6e1c3839a873b0e1c1ce44518abe1142264c4b70991131625b84c48aeb15742ba47818ac21e020d5c5630355068e2b181a28353158c0d447838ac21e0a3bfc5610efd1e1e2b0878688af157c22b44558abe1152227c55f089d114e2af84528fef22a43fb47c991ca1f223f1c8e50fc51f1647b87c490cf23dc43347fd91ee1ff240ec8f7103922b647b88c09107235444144e391da138a43fc8ed11d5215647c887e8fab21543ea489d90aa233244dc855117d21be42a886e90eb227443a47f1913a1fc23f2c89d0fc92136465884c8fff232c3ff458f91ea163a1dcc8f507711f0647a87c090ef23d446247ef91ea1fba2c7c8ad0b1d21c6458858e89c7226c27143b990e20ee243ac875077121ce43983b88fab21dc1dc400b8faa002a3e6c7cd00151f263e4800aa75b17740f9c1d503e515be2ae856ea75704e40d2c56303494ea628885718aba15c2963c51b258d4da60c281bf027a06da3c2c5610f0948ae385922aa453158c9144e3f8ad238fa9adc52b26d14d0e3b09342a643072c99052ad864a4ab2419c4b910654bee2b492faa5fb159497e439f80760e7a92ec56b24b9223e2b3888e87570e2c1d543b187160ec236fc4bd0dbd041625f810483d3076c0f441fd83ba07f22c2c5650b0916062b285808aff15942bf44d38972134a267c4b9099d105e1c78416875b0e2c1d643af87160eba232c56708c9161e2b28586878f0e341e3422b83be08aa233c56708cd118e2b3846288d3159c234446b8ace11aa3cbc5690f2d1e3e2b4878e8f2715a43c942b183c20ac20ddc56b037548962b59224836b15ac0da41b78ad606da0dcc56b03711e462b487908f2b15a43ca53398a424d6a1a0c1c106814c963b0933886870d0c992527783be49da939c1df24e549062909240a46715ac91953a7874a110a9afc48726bd4e9605880faa74705249d0c349037b15ac0de44d18a3a12e409484d0a73f0ef4280539d834614fc228521b8a2215740ae92d524354e6e28892270fba22aa9ccc5270f5618743a744cd8f561bec2668775271a4de29cbc1f90be94e5601f808e8dff167431043a789721bfc1d34e3f8e3a38fa9c9d38d271e1dda9c8c6f50cc94c8e25c812926454e3e32693128c4b1794312538d8ca21c043bd538b8ace0eec28053898422419a9c3c07307220ff29adc565094a1602442c8a911094b9e2b292e6a523172431148a78e260cac3a987570de238b2404c55d2522229c45188a911da23c44048517062a0204302935a8ae715742b9538589fa100a9c1c30b0e161cca9c0c15d080a1cd29bfc49b08811a663a787730bee191c34c52618ac6) (ReplayFast.packedGroup 6 0x450cac295692392461412090bcaad31a841d95143a016563c3cf87610f2618cc982871d264a1a9c12d91432ad256428a1d4e30b9e450aac8d56d03d2450e8a190bd046a4722abdc1df0c7e55ec115558f8f3e56063b08776a0171e7c3b0900b0eed3c16ac08f05228a08ec7a84f05847a094c7825581a39644cc11f8f40a0171d843cf87932b0218cc12d930520165614860558da24e469411d8f32ab0f278c2ff89caa0175604ac3900aab1710f4258500ba01608d481955898bfe12cc5c58b87142a11fc82849718bee007400a838b12da25c404784010bfe259aac3c20503c61e7c3b087930d4e18cc15193050e3a1c642788373058e0b2438086570ec215a40c78555071e257c916558382ce023a846d111211a08d48ba5581a60a1e7c1be87612b021e4c31995832b0b173cab481e8ab071e7c8c490c1048247324b5c96b12da48b2ac0c77b058255feabf9581217e09248565581848209148e5557fa11a461c1279174aafb173c0f4557b80464c4a9dfc505277d55e63fc88aaaaef0c2c84f55759e9e55ce11b9140aae317fc8f4556f839e4bf2ab6d4e30c4155ae76282351d8153661289078a2471e7c3b094d8a0c70844831509f8a1e18049b68572a10f448c8439167045a427a843c2330472421a891d1232216091483a55698026005498955678a323a4a56dc5e50e4527de4fb848b092a2b6a4fbc9f7091227baab2c1c12631558e2878572aac3114caafc5310ae155763c987950e3a4aa2a79c5590ae153362ac84890ae14ec6288849100fa15dc96a93e4a6bf04e4385850f067653d497bd4cd0ae504460169261035214ec0c1818100a6138c088838927611b4e25386530da52096287848f26be4bda171c51b258e2094370810729e507660ea81d905c5556e99f869aaab31ffc088480b877e0ff229bc815111a204c2b1853687c7145c2ff807d02ba202c1f14537818e0edc271853708a1555e28b8158aaab14f42275553a54a1dfaa79c70b29e54c461bb93432621554639993150efd553e33887950f2613ac38e84cf259217449545233a466553c0de863d0aa20f0c232554f89fa051c232954d882a009aaa5c46908ce13f42a881bcaa93146c41255478c6e105aaa2c51b0805550e2cd861eaa83011c02584cea63306140cd48b3845649cc4594875a6261e52438c79126321e4a205c5370812102c44c887100ae21d2a9fc5110ae54f3e1c98557249a21549e7553d8a9e1102a9dc4ed09fa1002a9cc7b325454f562ab93d4a8830704a9b53bd8aae1414a20418b83164ef20a1c143244954de0c28198a45b18cc91655358c16021ca99c7e5117954c622e84b0a883122ca20552f8812114aa96c54f0f254f360a393ccaa5719643c741bb868a06eaa94c5ff20a9161e29084ab0b0d549e06d81b8a59f0e4c96784c4aa4b168c32b5523868e1e5291bc139246e4eaaa1ec3b72879548611582710ed21e5aa8dd51b2a465484887824d1df9548e116824304823c0aa90c235046e3c62a8dd51b21163b6c11d9072aa37546c76c824720f1547e1168245048244eaa8ec235047245f2a8dc231045e3b82a8cd1811e4e08ec88d55138a1e544aa8bc04f106150f603e943caa2b14cc2b955138a12145c57055118ab61322a87c5e70bca1402a86d50d08c932266448ae50a1e145c2898ad299131414285850715a52b9657285111911543613c8462aa17215421454e38b8a538aa84c23504824472a83c653017d541638794eba9d615c2a81c7090e1628b296bd2d7243954060998158a9ff0e4c26354fd8e121c2c5ee54fb8e6632842b854f98e121c2c55a4be18e121c2c5f054f789461612a7ac5350a6605f2a79c13305ed53c62908e929eeb3a9c6fb80eb1ee90ea624a8574824f0ea40938832a9df11a4274857ea9db194c91f54b986461c5ca5c54eb91f6227aa74c6130ea1539e3298440a9cb149c30e83faa6231d841b49311260a1dd43bb864f0b964c4a974c32325d14ee637093b8a9c7170c3bd54e181b611aaa6fc58f10c953762e481e8a9b7128c33986d0a9b319c43c954d78f661bec1be94c7a98e1deaa6ac31d29a70cfc9975341862a4d02a68c6e110fe48aaa67d227299b4c3444f54cb893a119aa64c0632729531e35c8750a7234e443c754c5a71e19943c754c38ce21e52a60c07f01f152fe1c88442a97b1ee4a5dc323053e524aa5cc7b9254d52de37e8750a96b154ca59c43d033952c62ab8570a95f19bc23153118ec20da49888792a95b0d1c99254ab8bc64aa2a54c4ff0379529e4238845194e488e47f92228fab1f540055359a94a1d843cf87770b964c149ac8792a94b1e7c3b08774a94721c4436839aa943003ca4e549f80f6526c18a88f107960572a4ec0bb24fd526e18a86010e6d52663408796a8a7031ca29845281eb03d40d180b102fe0672a4bc0c701e9525606381a2a9270cfc1be549190de208a0c6c5cd075d03460c680d103694f8e06393e2a91f0e44223545ba8b6068aa46c5d10755522e47892c30ae5522609f8092a90f50fc0ce548589f6100aa41c3bb08c5520691793790ee551fe96484cf0dc20e44972547d8a7a10a29c7c651271d51ee02583aca8f313fc0bb54778aa21112a3ac5d1076149a61db9268a7ab4f542645473837a51c606780d5004d51be396902ea8db4ddc0cc546b818251a624e840d27b1))) (q (q (ReplayFast.packedGroup 6 0x2bbeae285690aca15ac2738b6f16ea2d4c5779323299e2db2ae2c3532b8a587e2b2856b063e0742ae2c3530aca13e42b584e703a257740bc95f52bae566c66e4d83ab8a360ab0eccf119f608b467b561b8b92586602481e899af15a42b58d0319e233f41a8820105de33ca66accd719b60d6c66a5617ac2a32fc6618241196d5856b0a8d1b048e348ab0ac243049a35faae3c5650ad6571ab09cd9d1a6e08046a650638a26418ab08c5c92c1d58163df87710ea957f6afe9604ac1f010c0f455d189ee15a427c856b2ba1583643b88b49b07360c6ca835b1b4157f61a995de9b8b57f46e2560b8b36195ab04cd2706aa347ab03c5450ef158162a3819aac071b1415056018d720a82affccf119e6080467e55fd9b3a0d546db55fb84f617bc34155f98ace15941fb84b2abef0fdc04955f5ab3a577aaf0c5e903f933360638ccc9a7b15a42b595e11a7a57545f94d3dabc22ec2109c2131af6346c1008d3c842757d468982131a7d57d610381ff1a3d57ce2f495f180c607f29c0c12f270157be6db83791a0157b61b6836f1a2156a627b84f92b5157ae6e283791a05376632f8dd906f2343aaf4c44d246955b6194956cabcf4a34adf55c5ab8a35fc1aa8d7aabcb197c6ec55e18ad65784af1c339066e2c0aaf0c569178215a42b58335163d577e2a3819d2bbb15942b595db823e0742aeccd0119f60d6c67e55d78ad215acadb55d586762c4aae9c0552b5d57461a8825d05f5573e16982a6ab9b01540f955cb8a8a15a42b287bf0df61de2acec5670ad65672ae4c5650ad6340c64f8d952b8f05ac0e855c586ae0d646c955c38d1e57062ec860aab7f0164ad755bd80c6009aaddc05903d956e62b38569182e0cec5db55b796ca2bbcadac33916e9566eacd8a10ab67178c2b385690c661a8434155b18f7e34daad7c5df03e156b605080dcab5701642ee81f0ab530c7417e55a788fe12545cf55a5857e0672ad1c11f02f156862a3819cab3f0b140ce559d81425642a58c5052961566e2b3856b15de031c5b55599818e2d62acbc1f12b2b182cac9c89b105d564602f80dcab1f28642388a169b1336246cb8d7b042e347aac4c5251d253626ac48d890436346aac4c213044234b293dc037073649ec05c406f80de01a423255858f664272abdc08710de1f9aabac1c9033d55b63d7937ca59b031c23f92cd034d556e1db847708a1554628e86f9258919ae33583c108c5525e1f885c7008a0ec292fc52724bd4d6623a9496a60b170c2e5874ea33f14342bb512389aa137c2b892af0349448678c908b04a245f284ec639204f173c32b4eff8c0217fc5c54edd8e12554219ec79f067a56024b8c121099d25ae3538656867b0cf44b59359224616942cb865686870d0c853906b041a38ba1a1c3430402086472043439ce6080c876433d8ec21e7c4b59359260a165c3c9957b12d64d6400a859703d21d843cf92a30ad225ac9ac838f260a13c42aa8775003a0cf438e84fb09d64c941a18edd03220dfc0fe82b7064e55b477f8971204d3b764b59359260a009419e871906860ac476e496f8a1e25bc2bb5087a67e22924b7d55b114925ae19e879f0ec207840ed81df12d63b740098021017e10fc3bb496b83be076c0f0833d260a1c743cf87610f264c944b595692ada1ab4843496b83be076c009802103ba078419e93050e3a1c6427d84f109d61e7c3b08793264a15a484e8edd017e4a8c3bb928b087a06442bf83fb0d023bfc4b7958912d542760ef81e103b642748cf823522414f3e2e685d10ef5418e24193ce9c7338e410b820b0446388271cd063043a081471c509ba13655d48c15063a0c63892abad099049a3ca288fd097049a3c9a84dd09b2176090c7a7509b8482091c7775075a0ea44e4859822d22f541d683a822f048241fa83ad093046a445a7fccfe121663d1c121917a9fc33f8479082411dd13f86126824721253bfe7f08ff9040a409a76ecedd20ea447c1268efea0eb08d411b8f2a9dbb41d484d823b1db95366a6c90851e2609348a054d9a9b208ec11a8eeea9b355d485d5311a62242c411b8f44a62308ec11a8ee69e1344dc784824d20f9040e1678103056148b68208ed5049a3fd28c2d185245a3c0c11c8ee0a45b08fca6c51859e9242d411b913aa287450c11d824d2101450e78682351dd542f611f91daa017173c3bd433da60a1c741a1833d03ba07f400e9358867b1e7c3b087932b1e18cc19e81df0456008c9ac433da64a1e7c3b08793260a1c74ac795690c66561419e900b230a450c4d689b1217946164b1895f26b1450e33886330ec21e7c30089a9134a42f698987010ee9402e87c906b046a437a19ec79f0ec20cf43bb483d92e625d4989433da60a1c743cf87610f264c94ab4879f0ec21e4c319900b05be0a8c982871d0e320d0cac2833d06fa0b2435387010cae25cc4ba922c867b4c143cf87610f2618ccac2900b264a0d0c19e825b107a47a47ded15b046a434a41ec2df10790cf680582df260a4c941a1833d107b20f45a94853840a082c845483d92e625d45df938f0c022ef219ec79f0ec24c143c986332b0a0cf4849917b049a08d47909277222d0cf63cf876107024c143c986332b0a402c16f877d06a642f419e8853107a0a943ba82c31f7942f61a181ff12b2256c988500ba60a1c743cf87610f264c94805958f0c66) (ReplayFast.packedGroup 6 0x30ca577c66d0cce16b215accfb1a02092468542139b06012402695a082f705ecaf6817b04ae084c2a282b52bbe01240f485cf1527174c3bc42b599ee340411d8a92842705ec12b821306da3352109c2a102f6095c1098d370d7a364a109c17b04ae099410982b504c609742b38d171a46333c11e823b1a620a8435f86b91a5611345bd8c931a06571c54942b59b6235c411a8d3282f70ad41098b0902f6159c577825919ba2c3c5a78b510d7e29146dc80e72b912d4658482a0969f2c3c0bd8b0915de096466e825b1b8211346dc8b118d7e0a82587c17b1b4258846df42b584262c240bd856b15de2c3c12c825519ba351415a8af1018e284a587c213161205ec2b38aef16f6095415a8d44961305ecaf54aef9b42357cb10823b19892a4e67b823d046a32ca15ac20f040208346dd8d272c22327a0bdca9302f6084c15a825f04aa338466942b5952634f4549833309ee159427c856b05fa0bfc18f82b503a23652549c17b06662a4c5a795a916120cecadc8a2516220dcc1bc8dd115dd2c261998b4f2b520a7c2b3856b161e096c5844a93995205ec5498b4f84aa2c3e67b83791aed2a4e14f83330ad256a45498b0f147e11fc5888373169e0de46584b4f853e15a412c8d651aae34ec16b8b63041a083c64c95f91ad12c46666825919ed2c3e2b38569182d2a4e19995a90ad215ac5808b4f141a2c445878cb706520c9c5a88a930c02143c03d93fc996332dc5774b0f86ea332a577c56719ce35346ce8aef2b32283a577c20d0402083c5774b09961e32c45844b0f8ad632c46ec8b0e996332c465b8ccb86f233f416b8cf2996f367416b8d4c99630dd41b98d10995315a42b28c250aca15ac58c829f0666159c2b2833b147230846088bbb0cbe031cad4826104be338a0bdc3330ace15a42b28ca9053e32dc0bd8ccb184a28e4608833b018e2eec6a18cb0999732a414f8cb70ad233c41bc823d0476332c6148dd5147d332e65b8ca9053e05ec6788379047608f42b38dd119624a3451a8a3b08fa332a946c567018e304c6eac4951995374619d829f0666099c12f95a92b7257945de4cf1996e08d411e823b196733c465996231a15372e2b385652b15350e12f95a882f70a1c2b385690aca13e42b584e7163e2c6c58b8b1913fa08f411d847d0cbe1a6c46b92c30fee487c543832719960de40bd807301f5332e2b385651b963754ac58cca996f57bc654c333044e13dc27c8d3d2bae374417e82ff06420acc6a18285196e32a4691959d046e330a65bc235047a08ec6988cb72c0256746494d43844e15a42b28d43046a08f469886a72b61350e6a18d231a6e0814ad98daa9ba3084c12f8cb119c3159c2b58cdb96262fa40638a2e9963336c11a823d0476333c6709623196136fe6628da104a636fa6c4c0492c4935b66808d0b049e33c26a3c771059d34de69b8d5b047236ba69bc235049e35b2696c6450b59344e67d8d01048233c2454c1d5115132a664e8d230406350a64ad28d03c9324e64a8d131a5a08446494c959a6e32541028ca89a6f080c10e8d46995f018c0474aef9a6e32bcb088dd084270d4c2b485650ad62bbc1a88213063e07446c44d9983be08ac2d280269b13084cafe85470a8a36240cc9317057e1de493b961c9b2f08b46914d89842634446c485470a8a1af498b87789b1315ac2b4835315de0d44109831f064215943df83530aca15ac0e88d1099ab340467b823519e10af66d78d7f048a348a109c2bd2bb2084c2b583530aca13e427395dd03a205e4afa959b19a9335e0ca82ce857b0d4c5778257057a362466b86c32b95362615e83532c010af62b5856906a62bbc1a895d1055e099412e84f509ee17d415e8d889b2736dc6bb82351a6d0af60f095fd06a615142b284f90ad6139c6c98775057a172c6ca81d1054205e4329864d007e02fc01185ac9b2b151c0cc4d9389ee15a42b284e70d7a58126c4c4f715de15ac2b4835304ba13d413285f506a2574415781e104ae57f42a285430c8a581c3bb87012b9616b43638023002a0e2c22080be99af36dc6bb823d1ba9084e1a98aef2bfa151410995d92ba2097466b8d03009207a415d8d3f8b9e1de266bcaef06a6084caec95d1066657f4b0d8cd6842715ac2b4835315de0d44afe8d3f04260bbc6c4961b2bba0b1a6c4cd890092360e0f485cf0ba6581a109c56b0ad20d4c57783512bfa13dc27c82fb042601240f482bb0b9e581a69fc56b06a62bbcafe856509f2139cae8825d03a257741508179007e34fc35c957d1a0534fe69f8d832c22584a6c1cd9d1a9a083c6e84d3f8d86581c15d8d039a0634fc69682011a8d34fe107821b1a25340e69f8d97040a347a577c35309ee13e45778d932b8a37146c18d0306aa34f417e82550542355c35e823d1b31340e6c18dc52bfa0d4c27c84e71b2a340c99195dd054205e436186bd007e581c6dd821b2c1258962e981e8ab8b364cafe95c52c4358846df92771abe08d46939623809255f2b10c23d049e357c693961f814a08ac024859303d157166c983530a8a15a42b28d3d06ae0c84ae28cfb1a221efc35e8d0b0ef2093c1608cf0ab8b0d4cb0f8d3ca64715942b581d09b272bbc1a985650ad6368469e82891afe364c18f81d11a01364e1a984f709f237146c982f905421b0c35e8dab2c0e086c15d8d2295df2bbc1a995d71a05)) (q (ReplayFast.packedGroup 6 0xccc5ab932e868f143c2ac8b0b0ae2228c9698419068e2f3c55a8a2d101204bc5ab95a8868f143c2ac8b0b0ae2228c9698419277a1ea428783470cca243c488954e8ccb04bc8498b5727761c144ac895b068e1ea4332952096af0c040ae807d16ad57ae9f78882ab8b061c0a255218f5253e61a394c2a4271b849274b0b8906122c5144883a9aa220a581d52122b1277e05289de955f47848ab823d24250e0614f83809107220c512870909c21564287857311464b4c19e94f921262d8a441c5590a1e15cc45192d3110628ac5578b0b025e424c5ad4883944a2a9c3d985590a1e15cc45192d310fe531439986e10ef6191c05b888309864d3c58154c5862a2d4a9dec7a9126624d4a528761271a4c8e37a94c50eed4b5e2509322837357140dc89e1837e061494e41b9ab8a06e45f749df809202fa0dcc1b913be27840e09441024a55941a28100837306e4a2093bd020e143c0948ae3061a04cc96b8a70a77b0d040948bda837351040dc8a3b020e2b0c1868133277906e61a08bbc8203061491281b901420402af2d12307b95146200945107fd5716ae28beeabc74fbc41c83fea5ff072408f92feabbb14a4aee55178b9a545aaefc3932419577601f82fd2bb3018c049524f89060e4c9278570abaf119c23583bb0969575603e93f6aba34b2428d93baab970f5426955c5a6665712ae4c1db058d571e2418a56a66710640e4811f253a0c9caba81892665571658d8ac3184204bcace88a325a628ecadcd09316e156ce097810702a603d2a68d4d1294956c69af8bbcab5304a438193baab43324c3c0559d8ab254faa2bc64728ad566e1488362aa9b51ecaa683acab3317fc3008a14ab070cd45e04b1fabc62c7aa95c72d06c53a1e290849f1d0d4a4e42d885d10fe4cfc399869b0e0e54aa932c33911f6136493248d191a21cd23facb75016e01ec84987f501f54a1693692a52b0541be19a812f062641bc91588e711e649b4430929291bf0ce446f854125094a4e0d480e506c548de0998159246e20142a092a52525562606f81a2a8fb14cca3e48fb8e120ce41b188af10ae150447d558786c622bc42c85350a7e542aac1c3392aef4fcc2a09260aadf406c8c1857d22f1491e93692a5034e15049f952438a2e0c4c39a48858c92490c92384070cb210a444294e6a703145c9c04fcfa37a130c7e75569891a02dc324842d0d3e221644288d6a73b1e749ce5555a12a3a7488c4bc98e161c245e4554d824a067a7cacfa71f1a08d47ca5521a25a1cb48af551d871a12ec28054e78c921a6aa72c3b30b86582aa6bc26104ba1e5a960c9710a3e4f1496054af84ae095417e4f279e4e130c75c549b82760412a3cc4e509e605da9fec4eb28f14fe609f8070a7cb07840ee82faa7a3154c0cd53bfa2ee46042618fc89c6713a471953a5877e01c29bfc05f26c700fc0495341823e25c428f92c10ba20ebcaa0819ea6674c6c0b94e45830e078415885a924a5218e246848908e629a239bc65f0e6e1a7426a8e45119d1f6ea9787db0d391cde38488628e631cc426b8736a64719cca41531f8e124c4632f8785260e54ba97dc55b0a1217fc1c9931f0e6d4b6e16782c70db60ac2957c0d3111d4ab619a8a24a51b04fc0458174a437148424f8580a20f28fc19b8a24828f158495288990a724fca080c1470202009a41ec71f1079439e3859576a1a302aca9050938a2e4d02837c51727f141ae28b949a914f1e84453501d866e57527bbc0412b053c262ab93be9d3b08b4a8e4ae5aa262b92735c32929ad376628b93629bab145c9f243b987120ee2439c38910e5364e2b48d92899717442654dd18bc655a2462c56911893706282855727a1133e28c84ce9b7f072cac44dbb8a4a55ba1d3c51b074d36e632f95550f0536c62348467078655326d0c185037e06626cec56f091e229499f869e8ccb1c7438c92a90cca1e4a6cbc1bf1cd5365603283e5078d220e245842d110652c26c9c4bb071a14ac389850086af40741aa835720310cf61a3833c9b1b1ebc6c1c6fb0ef535de8a99193045e476a6b8c5110a1627626b4c0b1033d357e08f92ac9aaf0e2c1c7937e9a77146496248879a76221c108821d20dd3536094870328d9351608f819e9a87154c0cc4d3d8aa61dda69dce9d220e080c8684ce1ab0e2782458ce3919c222c483582151c8134de9888f089a671e04698c4e10349349e03d921a9a37078c8c2824f2285345e2b484bb071a332e38f8cca9a171274681c38b071e539a67ec53108a525c628f897099e71d842b48cf1871e12ec0c285549107220c4524ce787160e3c329844699c70e3c1c694ae99c338e473290930406439a66ec38b071a539266ac52b257d334e28e84ce999f14ac25d838d0e2e332e0a08500998b031c7bb49dd8df614ac1959332937326e41c989c093ab27544e8839313b932de189955699671e84a304cb1894223da654d3a524fd132e26583b0993f149497d4c99a55e069a649c5330a824b6a5a8c3b108812d3e5a78b511ab6090468b4b51845e365a5a7cd7f1a3608d46a84b0f801a005c05f42bd857a2c3c120824f1b192c3e68d82491a6120e602585cd1071084e0bd82132c2e2c3c6bf8d1b046a093c6a892771b192c3e0bd82132c2e2c3c691822f0492345c93b8d30961f05ec1099617048208b415e92771ab52c265248c39090e) (q (ReplayFast.packedGroup 6 0x31ca978891111a206448081a30a821dfa440c709025e0f8c5f28521091a156c1dd849f246e23fc440963b270e1b843bc8647110a14fc211839107f654841fe563d8b9a170c1fd53878a2e1ccc47488f10c220f2c262938702b958ee3ad854f27fe1964a4152378a2e21fc969873502ba17dc0398e8687c712341f149bd945e2fac20c934d0f622f94af58487072648dc251920c93771d8462089bb137a4e4a48dc761123624749c98a4a87c70e4c1f156398fd61f82b1bc313025e1c2c19a963591f2216c1b156338e3e0d2c3cb54c38f4e530aac3c8552a9f123405b926f8c9210a2442c48d016e0a4c44280c1034649bc07b45798f4e19bc25194f70af215fa9bdc71f0f1d101628b807d0bfe05742028730a46f04bc5178be517d201f406383b726f532de11690ba8f9b1f343ff810c97c31c2c1838732933f0a6c457461f8b86187a088c1111581266e351827e91f30c4c43f92d3108a37649158cb7101a0b8417286d901fe58ca088d6312c6a5884189812f11a22f8491b811118420a3c05b8649091a561a088d621062604bc28b85631776267c4cd8c210e160a4445783630306215c42d926d108221fc96981a905ca1cd497c8cb7101a014c10888f90221529e45480550fad48de4d0899d2c5d2f86189812f0a2e589c5f08bbb184a55dcaa794a7246e239c40280ff05ca1ccc39a880d0db258ca9c8d38f272158d6b1888d103421064b1a87610696511c38f87970d023084148886303a212c4150901eac6b30949938b6eac670aac94488a88e0b04a4382563191a22fb2b17c76127271e6c9c992b2a7231d843cd938d27221dd2b16c7010dea4ad2382c70525910f161e285f4aaef49b49529576ac571d84959879b271e1dcab14c1890aa9589e5f683391849588619a8bbaac3b154c0ce56138be607f2b04c5970b3e1882b03d0cf2386080488256058b3e16a4391951cabfb165c2cf861ea6672d5ca1c828491a34ccc4684e1f88d61abc2324d4d82820bf2468cd4d1c3e23424f9ca9f00fe27caafac39314615176028945c9c3f073470f92fd0f6a148420c95eb2be957e6352878eabeb025454b89eb157201fc7478393157d387e0e6841925fa1ed429080952bd6387cafa8a372bde28c270fca111c3e01f45b355f580f6387aaf7c39301023a3aaf6c0951c3d57ae9e783aaaba307343da8384ab97164c2cd8620ab53172c94755a18c921a7a468c8d11581553ea53833b05c1234619e88d1062a2dba468cc250e1223424acc07b270123461a981a105ee28e42468d4d2a26256432488d10c022dbaa90c0730bee4e028d7c3f70c4d44be897822f235d040e08182c8a90f08aca8d5217809606726a6cd4d242e1b8420c94870ef60ddca8854879a9a485c37084192a420ddc3ba8553025221ce269927d10e6521a6a6cd4d242e1b8420c812909a649f40cf8873287d54962cc85a70cad548620c92170dc2544609495d0a42f544490b53c5831208aa267c51925924f142675511839a146497e54f38326155290bc129242d53462ca9524885b18e41154427884e14c42165217a9a2485c3818d4d06ee1deaa69cc2506762eea90bd4d106a6068417b868508321c94439870327de134c77f8627287e485c1bb819ea9a3106448754c589d613b417d548b85321a7a9d9c6010d3d4c5698a92f887d70fac9d953bd877e10029ddc0c708a14e0e51f833b14494c8e02f808ea507571438f814b004e07dc17e5223807e2d5a542c5d1009620c2178c2f305e21402516c2c12439256e273855492b30a4c51c48738b9617342694347853e0e1217bc34712b20bdc08388730a1e156454288730a1e1564a5286e112b521ce09c959d061a4b54aab42f7958225641868517068e041c17b8a2d18490bde18681390e1621cc17b4a2d867648da4acc347037225645168aa729aa06e25abc0a5017d28b628781072b3a228c969934f298a5674287810711464b4c9a7830129a50d1e1a38b19145a0d1c5ab81b8a43b49f4ae54b57958226844ce87b3271a2d5ca52876126452d5e09c8c2514722d5c969909316dd2d5e4099222967f450488e824121092c1e1e1846a86d30da48204ab597f618145b74a2d868e25660dc94d51775244605582828bc303640134347868e17844888a870a1e2564a79921d090628024acc8a310fe37649698dd512b24ec430289fa92b32bcc03d8a0092232564488850f0ab22a124acc9110a1e1564516857110e62562516c483091627b2488c9110ab2143c97b8c01276228fa488d59d29a2228a439c6e1294917861a381b912222a1c099830d0a1e15642f08dd9245617dc370927d0f661dd43bd85530c8e067405888390ae62284451885525a63754aab807307fe11b4250842d0852130c2048b3e8bc31564a45405d896e5444262889901fe0e6402e85e1021a1ff443949119222143c2ac8a2d0dc252945424a2d922228b2542d2f7158d28b6287855912b715cc4acc50f114621fc9c18a969223143c2ac959d25ee228c43f922b0dc2228c9698dd5294a2dd403d8a3e91070ef42fa47a981861f521a3c1b911060d1c3d48a8508320c74487c7032ba11ea60dc83472bd6220c20c87a90ab22c1c4048aec868f06e444195eb068e10643d4c31d2b5119962759282868f143c2ac8b0b0ae2227c45192a525a60d1c3848aa71766289409795a11012) (ReplayFast.packedGroup 6 0x225e3ed805d01664c8444b87db00ba02cc99081cb2b06210c46881a106a2047c26085250b0236fc20c87250f620664aa6817f0c5230a45e08139133e296cacc839323f1210e059805d03964c8408f85250b0211b4a1a921b033205fc4218709067224ec188830716b2283c97d8b5e92770ce449d897d0272267c51a8a110e6f102414b86010e6d25f651283390e124bec5db493b977a04e451d893791f60a545b848438166017499087db1086225e188830716c5210e3ed805d01664c840e59583023e06640bf943518522f0409c899f147d1f6e059805d05471e746df405d81660174370930b183202cc51c96311c1e24dc02e82a306020c445c58393090e1cb437084190e4a047c3b08775059e1e6c1ea84b50c4e4822151c05d0ab602cc37089371c1e28e4b1884190e4a210cb108bbb0e1604e45fd848707261f6c17082a3023e1d843ba82cd0f360f5425a8627156a4822421c05d016624dc7078a390832210c24383930dc20d2c08f831f26860b3c25a83d52379210e37084191396272408f831f0ec24e4c16784b518ce0f542468fce8fb704e419a8843108e210442a8ca710ae4eac0d483630a7e0384212405d926e383c51c96310166053c20c87db0e160c1c19a805d112e144c91b87330536239c4eb926d275605fc90b4897a6a2318a02ec335060e1c2c284855b259e01723edc0b30fb624ec3ed8937179a28e4243897d12fe383c2ad8393112e17fcb178bde926f58c43ed893713394996284855b098926764ce8b6e93af27644eb962f190d017609c870b0ac614242ad873311ce23a493688410c2201740d4499d8fb6383c51c963101660a5493286e126163064370962106c6216c43f850917764d944ce89a10c0258ac6105265852a58841b1885b10fe215c93692650e622eec3008139184206a406080c7266230429c3d633281e0b3c3bc85cf25691f6e5b78a392c62383c3ed92c18ec258ca3edc2950cb24b0433886811842304430080c70fb5499614a8363270e216c26c84d524c94e1e14a8363246e216c27084dd24cb21fc4a087310c024992960c475091a499633886811901383e6128e0f270e58c2707ca392c62383c5b7926517f5485e4b892c10242485a7cecf291cd2037c7ce5265852a18149324e0fac62383c49b8c25147258c414788fb02722eea707cc252c624e1c05981411c1e1b844689627147258c408f95c5063e4954046808b059607845b7829524ca0d8c4d0860110ae49fc0138c21248e028405380c7286e3042707cc2511a2589cb188a391c1e4e1e1888b6e9c1f383c906c29516dd383e38488fb09b248da5ecc721273d250606384091c1d24ee9a88bd8926f0c441838b5c80bb0b9417080c700b924d62e683aa912f144c44b48d3aafa0b323e6c351209104460a0831f02f102ce468811107c64e1c9f1940701661f344699405126a0c1c5534935926e1e743b08abf154e142449a877491a71d849a68941127e4e4a3e6c0b327c60f8c3e688d3060e501455348d3926e121c289879d0ec2501456185ff11a60d8c19a8aa6926b1c2c19a86e1246d1f361f193e30166144c3ce87610f9a1c2c18383350eea1b84147923692671c0437a85ac8f9b50143b08933126a4e4a059d3e307c602cc3e68311152d24de14d8ac28f9b2b1c19c8ac305360d8c42b8859254a21549f985330a7a553a059c3e301664d3455c40b3a80e4f8c1f180b3157e2b0c2ad83930f99222e14d85ff24c902cea0383e311162b1c55f893b126e2af438480b291171ec424384a30792106455f83932bd64832444c5130ab60e4c262872d07b91f3614d85ff2ad102d63d884a3280102ce2ad8509096e11d42048563076e0e4c4de88891116215430884e3084a53fc09a8137016a02cc3e653e387c62ada9e9c2930d3d4e1e468938702214e763e187eca7231b84397538787c627aa988c521093e15fa97dc48d25cb031c9885293851e0d8a707c1a9283e383a931c71f0696530a44bc4c5112e184443d88e925c949363008730a46f498c39946438c86105a837c4752499383e23a8450937b121c20493e2910b14649644881871a383a3fac48d018e26f2215d3d30855133e1db9424880b1464aa084ce87c7145c4408313110a0f8c29084050f3a1d842bf87750eee11b437085cb0c8e1fd448a891905224a4c1b1833310e11fd632387610f3a0c4c28b829b20de4a4c1b18333273a1e4c319883c880b0c4c0978405091a0a6c47d87f4880b0c4c0979237147d0f8e442831307c61e743b087750dc2101451892fb280e28da202c313025e1014837940517650f8e4428313025e501c1f18709067223ecabb829b11ce4be451843e39802307c1f18a3ea46f0a4447d4885910a4d3451d923718521e743b094050eea2ef4370906ea46f0c4c097828f11f52216a0392370f3a1d843ba87770dc21c049c3906f110a41bc326883d25654e1e48a8919272228ea91bc313025e48dc99388fb051e284291bc12f083228fc6148c01183e1ec4243807d072657ac406920d100a128c936815f28ca305a442d405177922064428880937b197ca978891111a206448081a30a824ffa442c31516c922060978517280e2fac2ad8a2f137a2fbc24683e317ca14844408bf30f3a1d842bf8775093e1b845f48409018e508438387332b0e23a2440c48d025e1c244408be90cbe))))) (q (q (q (ReplayFast.packedGroup 6 0x191c34f872d269e47041dcc107296503663b285530a9e01dc18e837d0eda032416582cf033a078405880bd017603dc11580c104f607dc5ac81e88193041c0ca948f1b81016e02b921f114a4cfc24a831d0dc21dd43bc83790c8e0a4c34f869b0e5a19648b69169019210f4886823b1e2d015e19e8a3700b61d6c2a785530eca0cfc913889f254a2284308855700ee0c74370850f00ae11b406c8107032a52fc2634057a44e228c969889f254a01dc18e86e10832015c08380d985960b3c0ce81e1017a02ec11580d906f21dec32a81e881b328fc9ff865f123228d432c802701b20a0202bc6e5096e04bc2878563269e055c6e083150e5200c444c83cd00ae55ec1cd405b946e1b843ba837100b611b42878557244e228430887790c9e0ee43bc864f0caa1dd41bc940f00ee0c7489782cb059e3bd40f0855103120644221838b00a207ea897c195024a07a4a8d4ef58ef2195418e819d059e1c9e05e81e88773077c93b92730456110c00b800f00465484a4e405b863a1b8419e877506f228dc37087790c9e143c2bb88a5267e228c969889f281e0b4402d8659019209f40ee81f9123248ba064c7790c9e077c115802301564bec0fc828280b712dc323926d025e10642b195c50d361a5c0bf818903220a342ff85f90e4e1cb40d1822b11324d3c0ae805b225e042c04387df0fc21f2c1dc87eb1002112c06480b90d0617bc77a55c58c8e1a5c396934f020e130c0ce843d107246f2a29d62128a55686305839b29cf219c45b545388fe514a6ecc0c72c55375614995a08fab052c17e4389862a427a0ecc29329cd01de08c95c480eb228c969887f113e210428793b10e1637641868dd5113217e40ec807500ee0e243ea5631863a54429f0c07d27c14fd620684992b32111432c93f4ac57514cb10c4df08a957d6ad98156ab3b01fc1f05599881a1264a41555f80fa03e263fc653081a127491f866b25464f3c9bc49db902a49b4446889f2abe11424e7cd0318fe19aca0e89cf2a92276a63fcc612a9231fa265c54f088a129c2a9854f09960672ac1c47f0ab215c444f926d02be560aac3c5350ae1560e20480c728b555a61d09549032a110aab0c1a328a614d40af889f2751553640a926d111a227cab04c798e0604a4980877b0aa621ca5e8cbd126be31e2880c60128313a4674890c904064402aa0c34b29ae0bf26cec5ff1b3954be0fb93f8a5e713cc09f92f2a8b307ac32c827ea6cb0c7c08f8172978b18049b24bc38e0e138426e870b034a2f0c19987970cb21a04a2c8bc4aa430e4408384c6936b1d844db89b5272523b63b68441088a0e4402584c70762041c4765391a7221dd2a7fc7610f364a8aa7ec5cd106150d63b089c1137e4e4aa10c1b91875506614695a0a7c7234c5f952318472402271fc6e117c1187e71f861f24621dca265c447009f013c26553abab3a01729b1c48f0aed4d163ce8774913b2274417534382820d42444c48311114d0602e8b9491fb1c2447e52fba81e4b96917877896bf143c42b885f254a4b0c5af52cf903a0792964c5590ec20ccc19a8b5326864b245de8707213d4b2628785590ae6229499f8333066a1e5c5de8b530cb2122490b529584ce58ca944c3392b054a1619c8c009c1f1d84199833526862fec5fc8bfd1766489cb19871f114a19647078b67267e485a567c05d159d4a0e10495d2a4d30d541ac901aa43704ac93e52178c020a5c34e51f986ae40ca821c7030ef13f3eb1982910cb2539a70dc235202d383e19987970d022f7264fc3b708de0f7a631c06903f92f7e448881903452f765ee848f08ee304a5eecbf717b711f45fe4bcd823e55d25e5c551033514b6296806b25292f2602f802693930a244e44b5faa2a4fca5adc335027222ba331c6eb0cc6182a155c2ab251207c25acc597004d2ad624880fa94eb4e5c2d649bd980a303c5fc89bd146d29c614d8360945712a42c049d785120a3c4e4c291143d267e18f8e1a933b0d2c941497fa432105a40bc817034925f623792689277203c15248f38a1e0ce4384812f250a324c44f88f302f924de1d08970908f13bc2aa42e18e1604e417088472586329c49b48e797c2239c478926d258624de91488f38a6a15ca468c50f29f5222e9a288f290871364a0c47378d0258ca260c4711469127e18880b3852a0d8a02ec0b326a2017426088d117d50176059805d0a4a072c2c08419023e127c4b892c92682049c1f68173262e062405f819e893f02cc02e81cb2642047c26085250b0211b464f81990b0605fc39b849f10860c441838b5a9087210c19a8139126e267c51b484391162f6a39bd4fd10860c1ca7e884302720cd449b899f14ea299c39b8a1a926f323c49b8a709087210c5ed488b97ba2f2c4458a2a90872f745ea8a2b06724b923edc3b712811306468884300ba02cc99081cb0fb624ec6df85250b021ec420c84c10e4a55343148bf311a606841a88bef17ca0e4c2ff91f89277234442187db00ba02cc9908bc9039650d490d8bf317de234c5f492fb145d234e19d8bb0912f234ca3648439086017405981cb023e149444b830102e605dc09f9363033d225e44b833910861f6c02e80b3264223440d081cb06a2047c26085250b0236fc20c87250f620664aa6817f0c5224ec09c897d14765664afa91f892fb0ce44cf893692770ce482183931765) (ReplayFast.packedGroup 6 0xac2423c7610dea1c044b98975176e4ad43fac40d108e11aa394c50f0e4a15b40d087bf25120d445de84950aee480444f843d254a1ddc3ad93f317811b460f482cc8993143c36884c902720c1c19a855d06c60a3c1448a1089931b4402b856d034207449a894ff17822894a7f92890ca6143c5dc9227113e132495286e127e61d6c3bc44c9913e1324062924689931c24342889f1142228c93692a5248e184443f93f30f0a030406380c30e5e1504299875f0cb2176433081a5118e04d43d48bd512f225ec26284c900761f12368c2f700ae4d7ca7f8bf285ef015c5d840f5876a4f24a2f40578e52015c07a935f03922a9a02bc0f526be1c242b681c906a6068402b868505ee143c09787f50f662ed4519829f067e4cbc1808b6900f6424c9c0880525a617dc95288a30ae615dc299846d0efe196436847f580ae535407a80570f66194c3bd87f50dc24d7c384897512e628945dc8c7f0aae489c5db889f115611fc063926d0ff23c24ad988d08feb1c0c3bd47a9881a532a07ac1c901ea0cf4563469d8ace4caa171c47f018e057c93685410a7a516a07ac56d03920d4c0d080570d0a0bdc19e8c0d0e52015c3d986530ef64a8c2658765017608ac0ca86e10d3a0cf4287938d0e060b8ca08846d0aee227c45188ab24da057c43f87f9245603d2394d4d500ad0b8e329877b0dc24a8c2a9854f0a8a152c1e484a708822abc1c8847f05c6273a372c40d25ad03d60978bcf092201f4a3280f528d62f5a371c47f018e03d234ec33d147d0b8e2ab93d680af0b8c02b81c915850b8e2b681c906a6068402b82f7067a1a745e895b1025e29fc5f193b1061a31ac1718c8f273601ec5d6469d80ae28ec2f7812f1836489c45192d32b7117e620684992ad11786248807d25b9102e06394548773219c1cd40d9887a10dc23140578392036402b89f70a1e15dc452933f1576440454b40d9825e0cf41dc921f11464b4c84980d9081512de381951088172d4c9af8b7481b3015c18e833d0772487c45192d30a1e125409790930816036448788a10c222db425b85571e1213140858109070e2dd4287921f114621e424a887f27c204bc969909311561fe444f926d0ac61c2444c94fb0e5e25745b495b30bf21fd406287a88817015c3709631067a487c44f812f11464b4c84988a5267e22ac3fc88a110aa1254287856316da155c37286e316ea1c244b0895d16d20a4c6ea954f016e17fc2fc840b01f50f3606985e08773015c19e8a3309124eac1dc83cd113d0ee62878577114621fc1dc833d00ae1b84b188a370aae143c2bb88a5267e284418a8601213e1c24a0c8a64879b4e0c5ac40d9825235ea02bc33d0392015c06c8aa726be2b1a06cc057067a072428783cd092a15dc44f88a3114a49b40af887f10f24cfc06c86e1120e0a1c54b860125da1cbc34e84e109ba1c2432c94230e51241e0e4833d092a143c2bb80d90e062afc2ab833f0dc2228430884c507223c2408388a5267e22ac3fc88a310f221fc18e837d0ee201d40ce80b1052603dc0638a970c024bb4397869d0e121964394cad72b322b7a06cc50f092a15dc452933f11561fe40e48729157e41ac19f829301b2241c3bc506b8a1e15dc452933f050e0de43bd8907952e191c9d943cd839227aa02bc33d0a1e04bc02b83cd243e527c451887f2456241c5a94dc1aaee2f02483c33d00ae0f346e086f50e060c74287921f114621e424a887f27c2229499f88ab0ff22284308889f24da04bca4f833f1af641ac143837916da155c78484c5021604241c8890700ea06740588d8901f6054c8d991c5049e42aa483c387050e1064323864f0d3e1a6c2fd865907362194436882103ca44bc0ce817f0312068c11580c1018a030c14287c103ba07e4483922ea25f362421e90cca0d7143c24a812f293e487c6e087031af60cfc18e88ab0ff22284308837d0ed61dc45b684950aae3c24262839100ea0a4c0ce80b101f6054c1098d7922da3bd621885549b831ca490f88ab0ff204bc287949f092a35ec5b68dc106f21dec90a94b50ee9370619f84951b820a4c06c4dc18ef23bd43278189032208ac14995189af7041c7848b6c879b0f346e093830e062d6494f8a36879b0f3451b85ef8e061ca21e6d227114621fc1dcd06b142101d62a88191088d015e19e86e100ae370424a921f114621e4969807502524b1caea8bb326be300203ac33d0dc2015c6e0921f114a4cfc45192d3113e49b424a850f1af6154c14983b900ea0ccc1b8836d2aee45cc1868bc087730c041b98377269e1dec1dc919480eb0cf403a8bb926be307a03ac50f067a1b846e08495243e227c93688a325a6229499f8d7b0aa60a4c1e6833d1b8212542a78553096e1d8c3b2875b0a8a152c90f88ab0ff2227c952812f0ac60df43b680c90596067415880b1017603f407b80fb0456030406380c300fa09ec14080750cb217bc9ff925724922f3a6bdc6e1025e1dd43bc837706f2191c149869f0e5a05746bc8d7b22da10bc21e85551e2e05fcac44dc1825e143ca81938319262d6444f8573244e4d8c29a8a3702fa4b1c52d4b59aaee28fa02bc6e100ae1ca609484d3063a49d4167405b8ef6154c21f819c80af0cfc02b805b0e5204bc90f88a325a6424c5b647298aa6487c452933f11561fe445192d3092a0c74370850f052603641e6c3790ef6)) (q (ReplayFast.packedGroup 6 0x228c43c88a10c2249b48de88890e5a137c90481a317d21aa40608db08c374d445f38559121e0c7c0a0850f0ae6260c4c088a110aa047c30d88d124aa022c046927e91a32fac2ac850f0e4a23745f2461ba6a22f9c2ac890f063e050403b850f0ae6260c4c088a5267e228442a811f042615b446888ed0a5249545b2803f0116009c0539219014a186ca1084892201186e25e84ef1306260430d83fb1226194499d4913897a13bc2788b6503d2244c6cd8d350436373a489c98313021abc35d864514e9186e30d86150b5a19343bb86a90c89243e5f9935f176123b602593da91a32fac287872517ca51ec46848dda49e234437089350ef123462ac856d0906493c1c986e10eea1de43df86470d7a1aec213918b048e473a41ac64d0d7a521a33ec5292a7605e22fec28926ad0b8697d86f511b9002e2fe82e10016015c2b681a103a20c7c38f814127ca1d841a596330cee1a0446888350cfa15440c882af11ba0e2c68b84430a5212ca46ec5ad0e024bea468c31f0e3e05049f2811f0ad2067405d80bd133a1ea625d88dc8e4f08ec88e45fda9fe002a17bc66f0f51002e00588d1098a0bdc17080570e4a15b439387bf063e047c60f85fd244e228c43f8c2911da2dd2393c00b147e194c17084c505ee0c7c08f800b11a2307c91388ab0ff2243c37082cf24ea1c9a487c50f05ee002c262811f11a2194c60f92271142184445587f9108e0e44393c075247e067460b80b108fe031c36bc28f01ed002e46884c505ee0b8402b89130e4a15b43df811f063e002c2fec6e10eea1dec16785530caa1c9c0ce400b86721c2420c850f001615cc91385770a6a14cc3c088ff120621fc6538733034e0c4450d80c1092a031c248895d18c9002e19c87090a1e227c45088a324da4a94923861110fe4fcc3c287330e5e15043ae875f0bb20c440d28137026a243c2ff85fd183628ec4d189a70dae225442380c30076002a489c2f711a21314170865306721c24287811f063e244c3708779059e1d6c2a7878112064b0c2bb846d24ea1102489c0770ca60ce4384850f122615cc91385770a6a14cc23687811a0623fc481887f194e1ccc0d38311018225841e48477092250445338923081a387c22283c327d1258650d80c1018e2574a348c5a92bb49245cd491386721c240a784190a1e227c45088a324da4a94923861110fe4fcc3c280c10e661cbc2a0875d0ebe19643d483110bb2069409a890f0bfa257444a8847070e00ec08687fb0b1e263c063891292bb28dc0638c0e921f053c5b68895108e00ec2da890e91db0c4492648e7892a15da468d35109892116520884188fe30ba2edc5db1482125461a483d888e112420684b2902747b489f823323011b4624884771489198e35d95f88bb712442478a4a8ac7180450944c98ca64d2a1e7c653094e110217bc0570a1e13141e782f7244e15dc24884c885ef229499f88a310fe227c0af926d079e131408f80570a1e15b42ed86850bfe123c2b18a2f033a05fc2a982f70da22fcc38384e1034a5194199949917d1158e28784c5023e0f3c45185db0bfe123c2b1887f05c20c7c02b80bb017a198c2ff86850a1e1c942b6877d0e122fac3df872f0aae1b8451782930ef61ca63238d9c8bb7228430884c5023e015c28785db17de4d443298beb033a01d42a983910ef21b8442345db91421844451889f079e0b84262831f023e015c05d80bd26a2176c331c983130226745f945db97d628bc2ab92a507920c7c03b850f0922260c4c08bef004e194c0fb85db0dc21de43bd875b0a9e1d9447686af27e608ac363833304f9176e43c887f25da2d922b1c87910fe147ca3f452f83c257221e7c2e1098a0c7c0a0811f00ee015c28783cf244e15dc26484950a5e552492a8c47137e2704045808d2502009a297d351186113269a88a46879f0f3c452933f11561fe426282e100ae132418f8141023e28bc5f2849524aa2d94039829901f24fd40638be8879f0b84262831f0282047c03b805717de2f949409255011a0f3a264c31f0282047c03b80bb017a0f3e4c1898117ca4954045802685ef1c943be87090f7e4e42172c40d08cd0b8617b84c905570aac183850f02720cd42ae959a8557143c4738307066a0b8436c81390aba0d8c3858563055615cc91385770a6a14bc914881310fe2114271873505ca0f3c2d985db0416198a155c307066a0d8c3858139113e228c936884110fe48a40d482e50e6a060402c82890bba0aaa264c2f70992015c28784c517de4d4439492270aee1254523472997de143c451887f178a2d92368c72f0dc217ee3bc864727a5131602b856d0342074217bc1a10ada015c0e882f7144a4d440a784c90832015c28787250ada0a3c5de84950aee227c45088ab114a49b43088861267e1b440bf85530312064439488d10ef2191c32a864f0d361a7c32c85fb0bfe20f41b18bb9034a1cb42ab8f09026a131401d890f87360434483c7ff10d520f6199883d0f2d23462a9850f09920a3c5de84950aee229499f870111a201d4323864f0ee21a6c32c883d0f1d2346370850f09922ef424a8577114218441c88bb9108f155c262472983421efc94483510eee0d847a9864f047608ac8a346d18a1e0a3c5de84950aee22ac3fc8213023e067405880bd0e521d8407b80c1018e211c3bc865525161b4444cc4bf097a) (ReplayFast.packedGroup 6 0x2e3a262c30306c5127e3c284dd1b710cee40292d324da228c19d4429a492099cacc4427881a2c1a1ccc07b073110969618ca7067754fc29a926082fb1444097833b0e1e4bdc649853502f9108e2de8031276901e603c810b02ad0f7614c92492b3212649fa80c104ce45b4058935c87330c240ae4397825e22ac3fc88a325a6227c93695f502b90b8e063847f113e49b409781d90a6a068a0ecc511025e22ac3fc88a325a6227c936807b2bea349a0d2c6190ea104de0af926d018e06a40d384df278104d609781a881eb13f417e400b826a1d8407a80570426002c2b681a103a2047c09b8529034a01dc0a0831f1a2e14bc92a93930116023493f802724320a840ec89c914220c446bc41d9851e35f46bc8355069636020d2c50f0ac615642b988ab0556218451281a5093e2d4a0d2c2ab16a60c4496441378a1e04dc2ac8573114621e4450861110aa0aac9a8811f0ec20764171831f0a5e069451b891914624e4c241839314760e642ff853f2bc9069628785590ae622ac43088a10c22215444f926d0ec2122c24f839716ce0e4c1cc853f034a069a1cbd35116d90b8e2ac87610a1e2ee45d98975144a25cc92793930dc22ef43bc829b0e51076628785590ae6229499f88a310f2227c0af93510ec215b419981d90e3e1e5c32c82e3072e28c44be868114690e5e19987610e3e1e5c32c8e0f0d0225f41cac8cd16d50b8e34089bc83b34ab45858bb312ea25ccb178429177904de09b93511466301491388ab10c2108a09bc7610e4a15b419a8a33176a2fd45b494470e3e050418f8491052a181425a86272a82464209ac0f50016143c0ec8077098a047c0a0831f0a5e04d492a80730116023417185590ae622ac43087f9026e0e5451f849f16e90e56ada89b3147e0a542458ca8826f143c2b988ab10c2227c95287090672491c9f987850182150432c81370bfa284209bc50f259a127c5b589630776223c0134135a6a20b8c09a8c1f026e143c2ac857311561fe443088a110aa300451f8483072602dc147922101ee14fc0d2d12307b904de28785590ae6228c43c9285147e2334ada41358a1e15642b988ab10c2228c43c887f1142184442a889f254a49b43848339248e4fcc3c285410a7a1d743af81a509be04dc09a8395072e120c2458a30872f0ce495293f30eb614f41cc83931462127c5b343958ab2143c51b8bf9132e265424580c3084a0e5c1ca87d1276a23842ec86eb0e5d10961ef80df08490b8e171842718190f7691388a310f2228430884910a1e211c1ef83dd01ca54aa213cb5f1466108e24f8b6887334994a2b842285c70ce460641d981ea002c28792890ac615642b9889f11560aac9528861144a127c1cc8057001603d40ec861b0a52158c28785590ae60aac512848b113e49b408f81a106a24a24392856d05c61efc3bb87752402370c32386f509620eec213819d02fe15440d281a7025a03049c5846b0bd61c8a213c0b1084d0b8e944850f26a2158c2ac85731156218424f82ab113e2ee4936811f05c606740bf8551034e4b340609437176d0b8e05882e28c374a2428793510ac615642b988ab10c20aac512849f113e4a945dc81a106a21c942b68b0b17660e4c92786e10c360e663ad83988c371dd43bc87bf126a1aec8fb456385562ed20ecd2890a1e0aac0ec85590ae6227c6e08aa6885317fc6ea44278a1e15642b988ab10c2228442a889f254a122ca3e849f07334fcc5b142e396c6122c28785590ae6228c43f88a110aa227c952926d0e124fcc3c292470a8214f4171875d0ebe51f432c80c1018a030c0d292210c8e16e49988135070e0e643bc8979276a1b842ec872e83b32f4c4798aac81eb015c109800b0a1e15b407a8761098a047c9a88be70ab215cc45088a510aa4cfc46e80770e3e050418f93e50c36508424484270a52495468b808b011a009c93f92530142029c90c84ef0542192421484b108d619640ec85630d2d109e2b694210912143c2ac85731142184439284b511da0e2c4e095fd136e26e421348ed8ec24e1c3b0962d2c65186e18f871f02824f949a887610c364e4c2948d1691bb143c02b800b01ea131408f8be70ab215cc451887f113e057c93693510ec215b446e819d02fe2f0c4879421091223b437087790c8e2d942878573114a4cfc87386012916289a476c50f11da1cba487c55102fe1a1430d88c51236560c4dd48dd80ae143c00580f5098a047c5f385590ae6227c9368983114621fc0af8761042615b40588889284223745e188ed0e6a1cbc18086e1059e0b2c3bc804929a2502425f82b091db18045b248dd8912143c2ac85731142215429f926e91131d843cd93930eee008400995068c3715643b0879b286a26d49098774885302c42ac84890c9210a420385551b4a37246c2822f24ee358a07ac0570426002c28787250ada131408f8be70ab215cc45587f91302260c487807702820c7c30d854b0a9e587405880f50a524954039803f0116009c0508bd926f21c0444482cf0b9e1dec3df943717d122269ac8a2e884f49948de872d241103d6058935117ce1564487831f0a1e15cc5f588a310f2228442a87250ada2f94a3d8483249e0e4c83186e1084e109416786470a7e01243bd87bf111212b446880f51c3d2346024943891131c942b687bf07261564287924f090615cc44f89831302))) (q (q (ReplayFast.packedGroup 6 0x19fa03ac4cf03922fcc2e8852b114a4cfc45587f9114621e44508611113e068c9868bb102821c5c192849d019201d495f40c9a492566413b827905f901d60e4897317d614145f784951302260c295856717ca01d43aa85f70192152c28083b52b3a2d92064c5f7092a17ea03ac52b081a159c2b686e10dde1dac3b883dd0cf203241c88179107a01d403980b1282a1fd224ec40d093a19cc96b84670cff2f9406084910cfd174626781c900162fc228ec6812581068e2e8847f108e147447681a2909f0c949f245d1909e211c0d185d1296225cc60745d1909e211c0e48be903461744452933f0ec21e64a30865911da304c14d93610d35213e29b81a30ba20ccc99245d1908e213c2e894b1181e24dc46e8bf68ba3229499f88ab0ff2227c42381c9109e068c295856d17d2305c4c98991261a2edc0a08717064a25cc4768c130536047c0bc807316d603ec058819d0ba2023404592528ba3304c5fb85d10c06246c34f48ed9322264c466c52b0999136e952926d09b523065f48339182d213e42381c9034625cc42794b1183e23b45f5484f913e04dc45587f911d6031c0d188470a56072442781410e2e0c9446088cd122656d414a80f900e6568a489cbf30cbe2fba466c7ab254d230644f8847039204dc46688c0921f06a40d384d92b0d23ae0af926d1bb1233644f8137018e22ac3fc867f2b6a0a54a60467f91561fe433f8b6491834a145f2484fa5124f8a423c1a300f215b40d094ad03a11f5640a954d111a135422a477f8aea15dc298895c8da74c4c959467f80fe0a2c07c41a38cfe133c0e4800b17e2305423f80c7034604dc44f94b1183a24dc5ff88c102fa14d40d341a38ec2031c23f8335177e1c7cb1986591246244c448815f0a6a206444f81a309b215da33fc4cf0392002c6158bf1182a17e619c85ef88fe14de09b889f1199133e2b681a103a20cf403c44cba5122c7a1eec505108d0e96294928c872f1eac475432388f614da171c7130f4a53e20ecd4490f2905f62868491018e243a069d61d0ee9030e207864480f3030c03c84cf01a62b1c614921f092a05f460f855705c6305c92480c103b10b8e24a80c70aae07660ec8b7482fb17e460b82e316e9034e0d0856d03a217bc0698abf158614142ab9227092a4bdc44f88ab114a2a9c936815f0ff24cfc191840b157a0f7454b40d38bde06842b681d102fa0e5c23684950a3a26a44d28bbd18361034924959906461c5c9138659113e1d7419980d304ee0bf40a580bd274d0e5e0be8511025e06842b681d10aee227c93692a509964924acc80c10cb2068c2a0877f0e0e227c936812f249203040d48333034614d424c83bb2b321444293839703b201cc1fe838b074a2d4c4af832301a609dc3ea44cb82fa14442bb889f09961c5c293956c8bdf0e84aa8451d892a11fc60944cf8186133c2f788a5267e22ac3fc8079034215b40e8851d15722b0c3d78293012a2a5c03f860301f63a1412993d28a3b030c26785ef109e229499f88a325a621e403c81a10ada0744288851c8c3701ec5b3451d8f5e0ca46c686fb0c8e1d442fb93d317fa306c03e92e3012a3a92267c49509222ff2265c15f24da2ef42058bb68187030c44f922700f206842b681d109961474a5c8c1f157e05f45dc44cb8c36133a061c079018618740d0856d03a21ee414f86d2818706842b681d100f21ee4061849d1a16132c49c8c7e899f489c46e8bf889971ee433f849100fa025474c40c589d2504a061c4cb099e031498684cb0bde030ca5e8bb6909f134403c451d8a3a129c30e83a12a920ffc1fd80651eed19fe600930d0cfd1b8e19194928cff1ee4a5d8bb28c371ee432986f90ef517be46e85770a222ae2267c15f24da2b1c60084cf182d132e23f849117ed031698687b9154e2af419188e506664cb2061c12f02be49b4a3282e316cd01e600585ef00f2227c9138c1c80f3002c0d0856d03a20d4c2f784cb00f2057c9368ac5183a309c4be867f0aae125492480c103b22dca03ccbff0ada322430d88a325a612445628c2b135626bc60e8c2712f225ec09785e102fa01e40848397018603143e287c11096213c18c83310c0602543138e7e899749b40d0856d03a2002ca9c86530f661d943bd84cb017608ac37184a71a062abc23f89ad18fe3052371c00b17fe237445587f90dc525f6562921f184d19fe6158c27182a125420545ef801606842b681d10bde19fa371c1a10ada0744a9c86530f661dec265819500162b144d689b112f204bc63f86e3182925ee5628979025e14440ab497997fe01f4562467f958a2efc0be8c2a8cf319fc33c8e0525c92336063847f119a15dc29a853109aa069ca0f93ba92bb13644ae497382424d1a4b0c5350ae925760638bdf08a5248e0638cfd1225246e323883c9227031c23f88cd0aea0ccc44f879724da057c32c9452921f0edc4ed45d1a92e01141d885d10ea923b623f83390aee15d426c84d729e9239623f813689b7069c0d4854109b52376248919e919b11fc2ba8137113d223e36086b508911f461de83fa8ebf11fc063850d11820edc44f89db02be23923aed26d254a1e0c3c285411a61157619c885710be157495292c32a2a136a394c24b1dc11c3e50d807d17111a5e96a81568c37489c2bb8c8d092a29ca30cc38f0716111a2f5ceb101d63e622b1ca2100fa) (ReplayFast.packedGroup 6 0x33c6127923083a71ae40e946798cf222da665c045031932866508ca6996700ac20e83dc995310740768a4e994f329c7ee824d2011329e11d82371fc932864db85cf1ad2323e02681e8991b1f2c4544c898252487263fd011047640e263cd05928de414a4dbc9b7202608ec81d49b784a626da635d05f20aa1cb48184a75883a293a26fc4df14ea2f3c1238c65846240225e7cecb045e3b1253ac4df20063b1c11d901a89bf29d46328bcf045e137a483c9070225319653a90031fba09048044c5b8cae1d9490c4a7594ea012405f890519ea33dc90c876d202d29d602480bf120a29d41178cfb19f248643b6902294eb33fc68092190eda4102482c8f9120a404c117903a920b0924119900891f3400c810823d2035131614a84c4911b0a8481148198e1623e21f0c3e112f118f6a38863c8ebb0ce43ae4815839629d2229c819120a205444680c70cbe114a480d3cd0a0114f628784770a7a556c0af888d113e24042b8853327e514f628787090a7a14c4a754197a6fe065a625c56b286258120abc763281d016e381812909a64c0402d8c788263014c098815683b354b40ec4c3581220012618c49b0885307e3da858482a34fdc083815502ae1cb40a84c178a560cac0bc4c0f919e15d25f5d44f28c52ad603e8ab497d304f45ea826326d12f8e37d87610f321dd247dc12f062623ea5efc1cb25391fde3fb885e97b3149c20144f583c2077417a43dd8b6a0f721f4c4f509d213f4277950f07d2188a5ebcbd720d208447484bd783c608747484bd5837e49725e9c1f12b2618224a0c339025e25023c2c7090f092f468a483d91ca52f3e801901b046a3f7a5e2c00b00b9232e46586c897870d3c06d87970a9e154c23584fd03792f069ba8572977349cc31c929b04552b5e0e48ad6976f0cd45df4bad851e249a5cdc05d189d2dfe4eb8b9b16fe0a4c5094b9b85160a34525427d80d209f25c4c9ff00ba290a5b6cec701be385220bc5690f16486420b855496d715a46654b678152061406e4b6383ba077c13f445982764bca20bc63b08b2105a4acc601062a25625accb5f06c12c7e31186210e2e4a5a585cb0b2a3e3a748874b0ba11642d4119907895af050419392eb25fe2f3427595dc95a346cc85d820121f92afe0839440955f00441584aada3ea1cb48f44aa78432083483348eba1ee0804858416f890223aa0b1c16f02c614022c3c7bd0b0d0e061a28380820304940804677a71e1a9c95c46638ec251849ee86630e26148ca2786770ee64c1432b4a7f89464f7a334c5230f5a070c74946638ec21c4c33186690ee5232e4658767196529d6292858091ab047c19592b08abb215c2ae88d5254a135ca054a738a461eb495f4939869224e2533c34526d104fe09f808b24a1294e099830d02b1291e1828e96944f47bc85d8a1b847245024fbd4a90f2d1bf637e85c30ea127ce1c394a286af47e41ab926920511e56389879493b712ec25e85490a9634b24dfc5bd137d1c3e4ed870f010201ec52949db93e62b421d8c5c70761273e20d83d30735270635c843f29c926fe2618ca5105320a437646e98986329441486e8892f1a242268496937b13b4175806c93773fd470d9040937340ec11a9012936f08fc804406d8b1607f40368500936b093c81041e5abce07924d7cc3308f630fa4d5c017001e024a4d3c017001e023a4d2d1852286094c11e8ed893474c8c02f936901b90fce3a683f30c4d0aa636c82a8933b16fc01c81e4932f003c0f449958b6e0792397c2d50e5d264610081e4931f47fc823857d240d260606d954a92fb0c14a80497b8a4215fa4bcc5152605258603e95ec92bb0d14a9349398292036c49bc185037905de0bb948902e51f4e35c8626821f03fc26186d9021e1f4c375410d81fe0432491c8f71237514425a49139d0a0f648eb49118046005405f490f8042004c05f48f78a4e148c25a48ed807a219c324839a91af104c235447388e64c7a467d57901ed1cbe3e5880f2b9a1634154456f8a1e17fc2b78ca10e5d0e0e1a28382837704f40e281ba8203065408048c580a600ac06f8086909f16c42ee83db0d22182a423c5b5115220f61cd87f590ce209a33dc16b011d19e62e092ce89bf3f94116900889b319ec33c43e189b2137c1f04787922208aa0a8c51509be05441f046418c8208aa3bfcd051a0e15523a9c56b19e11ca628785768ddf145c18987328d330614ab294390369069638a87110b5a38140d2466f8cde1d84659467f8a561d4a33dc67b0cfe09041218f488cff19ec791824d224119ee1278251048a3c6233cc6790cf63b6c12991208cf709243944679a12a3bac12390b48ceb1d849a245fbac3a1dda29cc49911ed113e46788d702be4b0c2ba85770a62135422744dd8922557a229c45508a61374a0641ab8a721e0447f890309c6329c29d81aa8a73150429c926b0355115e451870902660cdc47c41a988fe23ac44f89610efd069e0d481a709be138429f854108ae4c1c3c345d1913e243a26dc1cd1d25133e0e19224893b00ac2d8842107bb0f641cd43b58bb630cc2498c4a80f30ce426d407580ea01e40e488dd244e2f9449b8bea85ef1d843cc868128c103260a08717109d01d626785d10a560724452933f0346260c4c0807501922fbc24a87130ec21e64a3086590cea19ec1498e050d31032620682f7118a)) (q (ReplayFast.packedGroup 6 0x6ec44f88dc83770edc23f815f03761154aad865f0f4a14c44d989831b263a420ddd2a502be14ac06080c7128a37246c081bb136625d46dc8982832f0f2448c847f002a00740a7807d186905f648c8993002a1694011801d1d2e262c1158197130605f449e809100fa0b640e080030ca6387216cc9191326008c00e80dd128a031c0d18df682fb264c48c847f0716008c00e832d14ce25c40e480dd128a266466680c702fa155c6678f790ebe0b644ba41979d2e262c1c5828f1a62041c6738cd3127a266429585571b26065c4a24d319d3a143423f84d11332155c698893d0a56364c4a28dc926d21d4c6c089b306661d6ca8289749b273a7444f80c70ebe01e40968d93136534c644f815f24da0edc23f94251a6206144a24e9d88fe394e1c58e529a63143423f943d128a228c45592d30ff234c44be84dd025a4e844ba4ce79d2e262c03e828f08fe0e2c0838cd3133252c445587f901f602c46734e97894e3372748cdc91289394ea58955113311e9632c865f0f4a26ca6dcc3371b7127362618fd48fab04bc063847f0faa55824b3c47d09664142493c9670bfe249a4b3c9cd0c02259a70fc33f15ad376689b9115048241f21c0c1c10701146628c92fc82b750a40ad4c4b85360d8a4f3c56b027a4da41a7960493cb146c962496d871600541c6801d0a4212ac6ec494392a601744e949278c0a25b20a3c9e513ce1c242898993076e070ca188927177a0c1c0a389430a4a04f462549319a6e24c270dcddf146d38560a489369c1f45048c1823323dd377e09484d29bb3023c1fe4dd586664da269bc07d00f6259a3dcc7b9065200542d280230b2e363437d95070ea208ac0f486b71a6d1e9638987a52a45269668d89a4870707f414241c5838a0e0a6e7c07d1c15263e32f898e9b9304f46c94dc1895633726cdc5230f6e4b9a4ecc38b2aa227626cbc38b071e110204bc7130f42025a67bc3931d1d26e64dc8cf69b031c5c2b581492a3935ee46785709af34b7c962838b0b592d8e0978b629ad316cc1ec8ca492f303846ef48f182660c34aab92d52ac523be160900b03d121ee9aa92ca900b38a410490668a3313b41a284ce828f0cdc0998979028e2012254c7b1269a4b9c25485192821206640c885a8f0b0d8c9a489788c3f0c34099870b066e58d21f0c7610c3d0f2e03e85ff09264be447788f110f60f2c1f046f58aaa10c4a0441578dea055a28fc70906264c543c2412182424c2c28f81bf030a4c5c6cb475d8eba4a7a29dc337261a0c1499b41a78902069a24fd2a502be197c240849e834f0ce40d34453827a2f520d3c65f08a6031c0d344e38cbe3b72191c32309c614eca4a4d318a2a4b824a0c3b7128134b6063847b076e04bca1d897896c7145403e942c8eaf006c01080dd16c517467ff821b1fb505f6063817d11ca1742309c7150c261d5a1c1c29f07051e5637d94c68b8b17143ca43dd80620f720a6c01d004a0534a8e4d27954e38f2683c11f0a5d1e56389879529561e42682c08126e5065e09e81bf24ba06140cb81748733144409983988d330614ab28699008e0662681c2c3033d34062da83d10d1a0e6ca73860692d718cc4b543eb88760faa678c5550ec2495a2e3c5c7287d001e0a9802d0111000e0038003047a33c43238cf724ea40d2646c50105da584a4dfc5d90c16323445a49a38bba0844305959324e123860259287281123660eb809f00a61f02087c5b9021d163e108858e8fb300fc050937f04ce268cacc80be8b1f17741ec80310b72211c45486492b29001e3238cf119ee26dc0248003047a08cc80d961b1b1240e481f80071f72163c81482b3204a03fc814803b098616e482083750fb23294aac886a8fb30f4481b86c70541163e81f84c30e5a1bac1e483d90b1e385a375c03b137d1b9e45e86068b1f40fc3968093012a018403188d526163ff41078ba4800f08f46c4903f2c3640e415f82b92052409400383c907b2385c08f8094800f1b64396823d0466406c2dc80070b1e1a1415086e720820dbc46c9033101e573a2c7c60f0c0e083c2ec8ffd04c240f2003c6d90b720e1c31781d7116a203c2c795cf0bb240cc132903c800733c43238fdd1a020f24681900d0006401c4db86eb057e3eda001c64719e23f7468083c91a0640342dc8d05202a26dc024961b03d240442c8872d0dd63edc15c90050db21b9c46c88e10f96203c43680071fee1f641cd800300620aa470982d12be11f663238cf11fba34041e48d03201a16e46829015136e586c808872d00921bac7db82b9200a1b6437387d911761064324860f044a02fc709811f134d1baeb0d901100761baa682c5d303d201244db4ca580763292681ccf124ea3f72397c0ff0e5d34066788fdd0c8e3404808961b136d34066808e1319e23f7493a900d1a06191c1ec8d05058a405415f9007044a1cb45c7877b1b1a1eac1504d059a02384c6788fdd24ea40341ec80310c8e3edc4db86eba4ea40342dc8d89202a130c652886b0fb21bb4375872d0db2401c15990049a07400c12490089a0333c47ee80430c8e583c2e985d5202a40344db89ab012a02fc0a7811f08323edc67ec39f0076130c483416580c2059404749a384c6268a67dc2050bba0164acb4bd38bba01645e949b7936e3b2c762823d1da533de7ee8fef047a3f921d7c04b075e49f441849b99372) (q (ReplayFast.packedGroup 6 0x1e9641687f101991e8e3d187a50f7209241198f028f733c341178f488f4b1e8c1258231048e44ea3d1c7a30f4a3bf411e8f188f4b094c11f910e8f473c8c88c823b22f91e2616289a48ebf0c441838aec8dff124424a8c588a0f141c98e46e980f2227a33bc677091a122452a4677949e125462b466987a632a222fc56709de117c2aa46439f8e396c0a991308bc315f425a4497899e0f4c4348893092d167e3df87410ef1161e7938f1c8abb01f4747439d87b20e7229ec6b32a6114de19c855c8a3f13fc4de45198f3619da289c031108d14362e088ec89c716f493c44cf8b72273a1ccc023073111ce2de8ca4815f02bc321445599c6015a205cd5700ad0f7e685805683f713d40fd4399804252821a0c50d26c50b7e19c88d285b304a451641cf85362d6c1b1853510be4b0c1d441c783f20bf20e2c153011106360258839087e55140c641bba14e084483241b79d2612ca0d4c5bd0dd1069e0d381a9247a088410f8e408353069c71d90e3044643b20d3c1a7035208241058e728353069c72e821122dd069e103820f041a39920cbce77040642aa0adc47114d5055682e8f81089a41420a8c5950dfd051e3408bc2812f0d3c34080db03b22f0c3c489f680af05444d9809700ae051c4c987b50f6626844d4865f035224620a8c0970f3e015a04bc98300ae051c04b8993123205444d0847f0a6e06a419c83350cb226cc960897482a324644c18151127a0c4c696898b12da26a40d3879d13650546292856d00ba072c151898d136628ac0d389a880af054402b8147012e264c4d089831b7e017449e898d062649044c58d2d1231054604b8147001606da02bc147012e06ec02b8197028e06844c98023003a03746dd898b1232031c00a801d127a02446e74057828e068404b87251326008c00e89a902b6041c0e2898b2bfa144c23c85ff00ae037448c80c7287a05447be4057812e07140a389a100ae05520e2c147012e068c0ddc9a100ae06da0d1c52109b505564d4872502a9056e0ad89a9012e264c4d0847d028e015c0d141b7828e06844c98023003a037448c80c71f01068e8288199033e562c69e415b9352025c39284db039a14840aac98b2bfa54a20a8c1cf1279051e4a287530ec2025c0aa893d0346260c189894502a226843a9875b0386145c4c9838b071a26cc0a384ed025a05242c189751a8626a419b92a1020e197c47e88ff0a3e17dc969815b1315051e0d18983012e26cc3848945030a05444d08155127a0c4c3a9875b0386264c26781b5066603049f988ff10fe051c3d889a925f211cc4c593391319051e4a2818502a226840e1809702aa24f40d18983062626cc3a9875b099e0ccc9f988ff10fe145c38487330dc2066c47e8725002a008ca78877b1316541c2ff8146834725140a889a1038614620aac94502a22684151859f012e1c9409e856b0a4a54742d48723030a04f40e381b682a325140a88a67012e055449e898b068225d49d8891882ab025c0aa81a327de26620d1c50f157e4f520aac155157e266491388a325a6025c49e850f14a60d044ba41558dc20e2c4f24151928a025c4c98983034624f40a880971326055448c807b12c50556189850f07160e3c0aa85330ab2155c4c68999258e0f3c67986e11352138c4d94155830a0c4c287838b071e15cc5e0889f1142228c08392a510aa21fc9698833101a266442184c319e606744d9875301621d6c48c906f282e26341e789a882a3260c49e8313131611dc8cf88a325a621e443f83b70a1e246403e85e107be055442184c302a226620d1c945012e264c09e936917aa0ccc06081a3131614f467989b28347251429481bf012e1c94a1889e6832f14841c58015071a00742c384ab07fa073c0474097832e025c4a2414d9a6e020448f41399262243204bc1391362025c3dd8982827326c404b8a7312ea0d4c04b81971362264c09c8335029a0d449ee846d0346366c6e0898d13161f6c48c41a39366264c2d2859f13521a0c4c7414d8a46159438987a31b7e05320cbc9b10cd2025e04b89a082bf088410d8e24812f057c4d88097032e007401180dd123215b44c9838b071a068c25685270c3a100403989450716554423f898d133252c445587f9016e4d620d1c38b2aa211fc66e8945018e3ebc4c689990726262a0cbc9931232065c0638944832f15b4258801d004603744c9891908fe16942cf89a91f6a1e643418fb30cbe26ca04bc9b102be065c04b81971326246423f81a30f72260a0d1c919131a15644c9847f034624f49d4889f254a26cc0cb87ab071655444cc856d037625d46c08527131612b4aef41bba5421d6c3a941a39366065c3d5856b1232264c66789750346260c74e833711562184262896283470cb40e241979326246423f856d071600541c6801d096226a40cb8e531316229429383fd07f64cfc2fb808f12c6372414c9335136505f6293840082bf26c42b68993123211fc0be89a9032e262c729889f114649b4969815f127a068c4a280c70faa04bc3d29495130607440bf85350536303c058819a8347149c6c089750732258a0afc993123205f44d48197131611fc729889f0a4e16a42cf8025004600740af89b31b92345c06e8945056225d40fe80c711ca068c66282df1ee5057e0af926d0816127c6ea8944832f15b44d4899312320f242598197127a) (ReplayFast.packedGroup 6 0x15a1cbc7ab072e1d425e0c31d0f5e1bec99e8bc091ff460c1bb901a907f14449508305107e04cc47f890325a64b0c0ae80f10aed2f0618e87af0e2e4afc73586fb1b1a1d4417e85270dfa4bd25b0d23902692d6e0e49040968f239c9558c4a967f070c2c2483fa5420c1441f4b37966e2cfc85982531dd12cfe12782511e8d2cde7b090cf049a478a588d3891c512c2e10290ea95df3aec7ea823f1f812bb674290bb043a47a2574c23f22811ea602b85670f512afe55f8ae90482090c7a64ae9a23e460255fd0b9212e091c7764ab39bb22afc11a8ab2957f2afc8584ae780aa1774a9a4ae59cbe08d47244ae39d7237940a98f168e4f26548c187271e512b768bb8f1d0476444a4cac9952282091c7894abf9bb208bc8484ab3a26e08b48bc4a9995322a7e54f82350482400a54fcfdf045e3f7254ccfe5152b4024116901a950b2cfc5428cb723052a16a84822f213129ae1c6838f08c6015a533cb0b14ce29ac1178249210129ae84a823d20e5299e585951f049e5552529ca5314ce3c5c1248f3a94cf094c123917094a745a4798824b235928b60529277145719043bb46f39e823c6c1208ee28a0f156c28345898ec61bcc3ba429d853a16224f3c29d1001276e339805715dd273e37d94e8937b54644de8f4d046244fa4dec247045e3c424cac231045e3d3a4c9c54f0cd64de24c8c9911afe32fc11d8d50932326446ad824719752646118822f1985069629586131c0a069433f498f800640ba4b6c14102f213ac17c49638e2e4cf417e495b8c821552498c28701e203942f545d1926217447fd4931926240b41008fec926308141078fe2921b01f457948cf892a233c90f48fd9dfe2e9a476c2c725b6066400c8e4491cb239450f8489142d239624a848b172d2376385924291b71d843cc877691a70c3454a830f06062aca44ec655088d224e0a4834928e5221649993ea90eb34ec7168884908f14ac195937c906716e401b839a861b0c3454c8a9515450c364198b55061a2e02419c305152a2d823c8c7970d621e42411ca5b18c2031c59b48218b22582a3ebc02b294d18862e486208ed3015445483db005a1f5a285cae52a2614142858ae88ecf1d9c3b492b510e9206e40d8e3c903b0044049481ba1f2087483347cf82d60252387cced1ba6130c6e34691849636b233dc20b2b55188e18c884d1055183625c84ef09ca53f449a8045080518262ec85b304421cb446d45898bbe20021d8c0430cf5020ea73860a809f35640418d4f0b120ec402796231a2916363e782a48b1309246b543b18106353c6ac82471971020e0278d150a9a020c16281759b120672041c5891ae605d40278d15009a35cc64b84ef09e2139493a82bf03d235846aa85c91ace1d54200872d044a020a0bac04f1a2a15340ba8d672c3606720bacce9009e34541d88d5524ea35842618589192e00b427784f309ca17dc1ec84010b1a053c0ba83730c1232e4b118d6b0566043c6a9460989721524058860918aa110c58884468c1302dc51b458d89de13942c485f70802325c25c870e8763162467484f309ca0c040bc8589192e054c0278d1503b6152c2a484b909de13c493a8d6109862a7c10682251a72359c2e4825f0bd20984a6b83b11ade11ac5738ae30cbe2b722c4c04f1a2a076c2a484b909e213942c48d550b1a211c65c860919d2583cb0892750b9e174c6b387551ac2111c6b58d730e5a130c2108c728c13163402f8f7719e916360278d150a96163416285bf9a7e583a2c6cce919a216246aa804f1a2a15342a484b909de13c427984e52c1e584493a85d31ace35846b9875509861cb45d2820f1a720984235825d18fa06f451b80c7168d16260278d15058235cc15f8ce924ea0acc6b084e31aa5144e02294fc87d716dc10285dd0c150ec635c86ad13b50eb62e186b70c4507ce413881d1329013e6ba804f03e61b841d8854b0ef21af415042a787b2144a027c3b1009e0a9c6aa41f39ae607cc3b88d74854f0dcc67a41f3906635620f5c54d0339013e6ac83ad009e224c67a404f9ab2013c69c825d1aba0d542a684f304be06f466884ef0a9209842358cda838b014c072808681070f645c7404f83d6080425c82a710421f940e285c10b7616fc2db8d611ad635cc6b38839292e32e464b803500aa07cc04380830792054c0278ce8838b07ac0e2826307630eb46ac41c59ab207141d6c2411a9d071610082a7038a358401e8cd103ca35bc13281ea838b07142c441f381be03ac66882631a9d0716411889b10421f9410084b900960eb46b1858d1ace525c1d88c97079200bc02a81c503e50eb602584b907d610ec6b38a85075a17746b983c90e5a18322c6c4b9107235ac02585dd0d22182c30483c90e5a51d46b941f383e633a2153c2a7097216320f5c4b903d616362e085bb1ac235ac41c8589997209346ac41eb83d6209c40e82a7932200e401a8ce9197207ce0ca8cf483d7357416b8201097207ac407881b054e4eb40f98d670b12264401e802f1ac2525c64b42a7840212e400080551322265464b85c11ace525c6b041eb9aba0b5c278830109e607ac17e8201097a12fc1588d5310021634153489386f235d2423c03f097612fc0508bc8908720cc697823d1a2920ce12782351ad52036272895a8fb7080c3ea449781ce106c24b47d58bbe56fc3dcc89d0cc1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd7c6df9309012a3a1437186ef0df328c40408a108ddf01f430d46e3812a3a1433fc9eb0f422ae2331cacf15a913862708a8b00fe2a0a270c07b12190f2e469832f23650d7e69b85c507964dac1af96270e2e19fc9ad8141064a473430e86f909c2460c144828f1439138612b825d0d72450417d91ef057608e485d43cb9a6e2ca459d8a0707960d7c9ad861d15f62cc414a848723061b148f043cb92a2254c4534369a6822ea21afccd107962ca2171c2e306ba0d7c331829f2082072437191830f76534c1b484e10c3a47a41108b6e8cc71eec58c45c5961a2c62171c35d05c60d7a29fca5501022872270c0951d0a087c50e8aa1081301f45c5436593ea01fc569435f9a7e0d745868a0715f60a7c145918286bb0d744ee8d3706be0d945f1840886cb0d945f18a7307970d449f191cc86cb0d941e5840994e633421e5c5230ec21c4ca3188db0b8a51321b2c36514e610221b2c9471292198a1afc35d13ba34dc1af8365079613843778c27147a04bc14d8c2b18160ce42468a71102e216429a853f0c9202dca8546ef958a138602e8c0d0e122aec097831311bd0f2e5f8805d17cd0d965898b1b163a2a1c189851709c21c244fe829b07960d944458b1510ae1b8498892a50eea2c5c3ad941689c30c4c506829b06ca216c43f92d309c22c02204cb2f06a22c1480e91cc86bf0d744ee8d3706be102437790410f5228f45e28a328f5341043d48c27178a30223d4d041025e1d843bb86750b961b846da8db70536460ca028855176e473440b826502fe4ae436a87a9135a4c4a42acbc50a2e336c5da46ef86ba277469b835f20821bbc42a8a4d178a290a42ac7610eee19d42e5885511ae0a4c8c148d7938e27143b3826504c64ae47d584fb2626031c46b8c4290ab2f145f346ef973630ea204cd3706be41045628bc515750f86564805d15990d864fc805d13dd0d7e1b089fd163641041f087610eee19d42e586e11b6a36dca2692b90f261c1c199835f10b621fc3778b3d12aa255c5a2931287c319d43708b2d16562c8c4ff83e126222c942049405160a48ac474885500b62c9c2ad954e87c32cac59683e12ae22c821b0c7610eee19d42e58db51b6e2a341b089e90cae2d1605b86d503223d3a1b0d56729e257ac1b046f9986630e437c948d197e3112586cc0700ba308a4eecd3f13b92a4611b8f4e93bb0cf41ae89dd15220cfc5e04a919632534c1b48ac117760c245b74a7984c243f24eed04113ba2a445a48b3b1696281c24691e115f6180403d91e9235e3a121aecdbf06ba2d6c53c852b1632589c8e692bf06a129e68208b1913bb2c34611435d9b7e27745ad87611b6a36dc3bb87750dc2172c32b944d0daa1e4c9bd833306ba41040c88f4f161a31dc05b8a78961b2f14603435d96522d245a58b0d0522016c1ae85091689315e52f84b118da12048f04a0b94be12d462b849323c10d868eb8a8d151e0e4c545435f86be0d8414d8a0b062627a26a9c9fd067228fa563cac7162a1e844fe4ac7948256d49428339156f02045634a4194822ada6a8cb1b18520ce45f74d4f94c60e4c52c4d3f839a410269cc26115a134de0e890409a63164c0044d178006415a578caf106162c1268ac7790c82299a685c003207534061218fe499f73cc48508237224932de81d8cb71fc92f5679890a104a246b20e3c721038d0da667d8bd506d60da267dd02923660dc48d24a4199f6284c0408a4099f701f403d8b7697ab2f548e64cf586ea0dcc8204811984a32ec4084819a2d2090c850481182660c4c40c835e855b0a5c4084117822e0ab40c54ce99cbe037c7cb410f8076043a673c72d22f5338e1838b4699bb3fec1018fe290230c44408435d860e0d745f04cdb8e160c1c445c88b0e652a9603e807f15491e8603e807f152d13e63d084f897932f2481941a9807606a24e7ca6b1b6126fe3d589ce91a70d4c46944978062125a1cec5b50739258634695e88a3f13cc28f484f8422213a419c26d21a114661c685188d33108441944cf8062133a1ccc017073119e60e086988cc71e743314561879225820d5c561035500e601c8678919708444df44f994d6232a22cc4f908b11cbe106872e96db16dc67d47958f561e525b1c47b16c525e67ba8b6d01ca25e2669c88108051f5622687d4997303847054bd797ae00125aec71f028d14662cb85a91971115628c86bf08a921c61c6838f17851d9e3b38870839f0cd40e746f796ba1bda668c35109964732666c0951d09057603d830f02b9331638b83210ea9330e232805696bb0c141878b5c85f30c8417c4cbf8726475a65dc337177532e64ed838f29c2015a65bc2511d9532a630e85271961329646b84ae992f04f417cc34905f20bf415681f70c79304624d93c297bb09648a04ab1932a460a3cbc7610f2d21f61a782808fef05ac82047738bb2340237bcab106062a822e2d3050dee1dca23cc68100ae4ad2064c56926b60324667834b0b8a19fa06bcbdd18422f745fd8bdd08f23042068c0d101ae009a079c30f00f60d943fb80f28d971b342be86ca89c3180484984e124851f763ee887c8c8b104c3224c7d8e360be2639c48700093186aeb84b098ab153c3ba4c35986a40ca625cbc923060db48e64bc986e22f2261ad04106de406a5a3c50f168d19fe19287170cfd2f561bb903297930de48ba4bc388d6) (ReplayFast.packedGroup 6 0x46cc87e81652992018c0b880932c260f9c176c2ed0a011f5e8f7803f16ae286a389c6c507ee12d2382c16501260f9c1fa8c8c8dff00fcafb46f7a3de460c12290ba8d671bdc2e3c48b0dfd00e61c080390a3f36243bd450d945a383a0adc15b14c10d9603b8026807347bc1c080f3217600e41b241d984d243f201cd0bb1d0a47bc11c91410072080c1c84039a3de42ec11c914104b647cc2dd8e850ada07641e4851f23c22d5c023804b1fb2475c28691e900720f2a286cb570096475c1e4825b23e61b14258844b0c5a096412a8fab21fa1f6cadf850d104d147e1e482392282096c8f9802f04b23eac02980e7010e1f7c3e595bf0723095487e41d9a3de16ec2b681d923c22d5c25a804700963f648eb8039072107660ec91d70813012c5ab41d98b8e47bc20d8b8482a342ec7428db51b6e2bb410182190d8a43f48d984b1096a097c2f483f30a3e0eec280873f05da054456d826104ba07621e5c6872b810e4634286c50d6647a48f983d92b810e06204838123ae0e441e593ef0a2518565b690fc87970e048eb840907964fbca2e43cb8702475c1c8840921363d3c2e683c921763a1411b896b228247cc31c8259251e074c7d5868523d22bb42db85d9118a54cc3054391a3de0e048eb8f4f24ea0f2a1c0cf4f07221c4c02183812306092cabe91ee87031c4c1c8838111be47ba1c0c713072210247a783810c2a47841fb83f523d208fcb0791410ba61c1412a91f5180a43f42618fd9057e46cc3a8820f155a2e6230ac23f2c2245048f482591f56026c30a4713a1363d3c2048391079647bc85d80f30ada027411b91410c7209640e98fab23d218548f086bf07ce14fc258461581c6216229fc25b255e10b21c8c39108123d3c742853f2306426c12591ef1562427434287e50c72173c0ed83ff0c2a1a8453588848a7f3a147a78037081203cc2b68db51b6e1f5c47485cf12d614fc35f86570e2618d431b86d50eea12c40c782c10576575c7ec825f2366468c87e81530e5e1fec086453f813a3a141c883c923c20ffc29f86b90b7a539437d91f491d31f5c7428f4f08120f248f785b90d3221b443788bd0fce08fc8a0825521fa23a48f482110bba23143058fab0d0e09c48f948e98b9207a402685fa8faf3a147a78409079242ec2e083cb23de027429f91e10d7e08dc8a08259251e09547d585c321fa037c8f48aed0fad14fe076841d24f5108612f8faa881314fc210840911bf010cabe47a5813619ec02c87a491af0aec8d1488b87a20e6a204c409213521562f192908fcb1adc35291e90fca47ca29fc40923063d3c74280f30ada108429f91e1096a1adc352868523d247cc42a87e5844603ac118914100560f642da95c315ce22f487e87e5118a09a47d5453fa3063d3c075853f10ab475c1ea909a8def1bdc24495c68a7f0f4c53a44219e9e10248c1824b23dd102620488551996475c2048f4f0842215435f91e10a7e1ae48f4809d0d4e03cc42c83d101c611fc7d58c5304b2235c445914090ab10842048f4f01e615b48f7885523c21acc25683cb11af010c04a809300ca017c23585510336059c0ce48a782d605a40cf485987a2229a42ac53f08da47bc42c91e90d92235c52783d110a9235e07188c384ce3eaa42cc2512c2242ea210c4091e9e03cc2b684b523c214fc37f86f688133d3c204842110b247ba453c41d0b6a49ea42cce850d7e478407686b923d20f6c527841d23ae0f545768a1488431a14742885923c21b1435991f323d23a1442a862d0b62108424e886d1186192a42cc0ed083e2164527440981e615b420484b523c11c4e0cf82c525b2066a204cf4f0e26027445391e91d0a03cc07683db0812122452b440987b603b40158c5901721a343f691f310d232cc8eb85cd2899027604e809b0811229e2e1928f228208dc41092912175222e11b90ba8e273a147a780f30e2647ba42cc3d310ab475c12883d521751c4e2b684b523c203b420f86f794c2123c52746638b9a50fa2e3c3db07a647a42e391d68a7f107c20e91ef1996475a204cbdd1f550f2e12890ba8703107c21091e107da475a036c73f00d90d96122918286bf096c50d42e38cc62a2a0d9c03f033903ce171835f01e506a62da88ca81e70b8c0d981a914720d249b48381029206140de885515820304079920d230503ce1438c0716de02dc07941a98e260b8c0d98a390352460c147838117d906a614f81a904c647349b487a910a906a614f8fab08a621543d483cb0dee47348d9825d21fa06a41b280951d0a14fc03d840883531c9434283c90c3a47a45b690bb24ea0b0415f82b323ae47d47ec91a30db206a242acc3914922df4565807b016e3a147a78817934e4c6a408c03f26451c4e171936f03651b8eb06860686cb025455083651d09121648991e883670b8c0d9835f838641020d9c6e305c630840d991e1090a24e41af4485890a282a1afc6ef06be06cc8f087130f524734922826523060a6c51c4485890a19da39dc48514bd1c4e61c848d149106ce377835f1b6a12d406d845312722fb438988f720822b043d491cd03664e2c6128bbb060a291c8d9875b0e761dd23d4ccbb18491c4e1af86ef17da036c22989391582308c4088bba8ddf061404b46e3896247843718c7514ee11d464046e3896247844318c5686bf0704820435d840643f2171c35d05c6)) (q (ReplayFast.packedGroup 6 0xd413081c4806b071401c841923e6075401a88df1d0a02148f481b721fa08440418f4f013a00ac15395d323ae209c21c87eb23c203b405c41d98056037c35540838bb23a1420c843d087e47848eb89130d1a16d404183dc836f02148f481c503aa00d446f8e8500721064b1192751e9e475c489809d0b6a49ec06f8420810b07140ea803511be3a142e791f300721064b0d8f4f03d249d404e802b009a475c7ec8387036e45040eb8631010a43f42ef805503b2209cae9820d23660b0415991f5234616f423941d983ae0e1c43387c5073e03fc46b91f4810b00d40ea81c50b9e07a40268fd9001a237c742961b1e9e00ac04e86b90072106412f881f25ea57847d583210792014c1d691b30172054c04287ec836f00d438981d4806b07548f981c5007242ec0db91e903b243f401a8fab04b2450411b8f4f087a10fc01e91e123ae21b434683d1117a0faa01ad0bb036e47a40ec90fd040a16dc0ea91f3007256fc4138867007a3d3c01a81e4807b16dc20c843d087e47848eb803d111507668f981b723d242ec2db81d5038a00e420c81f1228208dc7a7843d087e47848eb803d07a20e6c432887703e506de85d81d523e6071401c84190d72170c28690fd036e450411b8f4f087a10fc8f091d707e63a141f493c303b2580456887d9050a3eac1b6844d0b0a0d9a1f9c5c1007a080c02a83d3107a56ba0dbc039038a075485d850d21fa1ae48f9841904b23eac02c851f1e9e027401a83ad01721fb43f487c30fde56fc0668ad10406112c2268e8523c20fdcb0183f306e606da1d6c6b91b6a36dc06f80e31d0a478482083f7075a580c04a91af02da05842f2837326a5147e93b81d48a1b170c35c91f3083236d46db825f0bd24bd47d583c904aa450411b809f1e9e10f421f91e123ae113401e85c1073621943f7850d1d0a0fa4af994c902822c7a286c05301ce03321b3cb9f065b2e7424a8a1883b30a843ec8367050907568f981c5007247bc29e81d5228208fc11c8f4f0a3e42ea0ead1ef0c5a10640ec96112c1e095493a91e90b5e174c87e91d70bb209648fa81d5070e3eac02c832d0703083c8d982bf056614347ec432d8d0e18b41c095ae83b347bc31690bb0b7609447a7825904aa3eac87e81d923d21a1c10287e30db2475a0ecd0bb04a23d3c12a90fd0bbe09647d585bb0c5a106442a8ad1065a4784344844d0cc2076446348558b7618b436c91d70fc610ec34491e08db300f40f2453da3e647bc316803908323a1442a88592282075c11f8f4f2c3647a42d885d924ea475c489853d006227cc1128d89236647d415986d92345216674291ef0c5a071401c841904aa43f443491e90b621a1c108853d0fc63d3c01588591f56037c04d86aa90d3071412a90fd00aa075401c84192c3617247a781e924ea00ac02691d71fb20e1c12c8fab01be026c05c87ed0f8621a43e495bf073e03fc10691f523460adc8d948559d0a42ec42a88c521f91f8e21d82590fc64782462d1f3040647bc11c9141005e16ec42c81e51f55216612c81c490ab47bc85d823903e2450229ece850a7a475a286d1a308e70e7c36c94de865b1b141fb91af2c060cb404a41f184aa0712000c5dd0c1622d445b87cb10ce07c4000839a838b14340e288df08e6426a355d5bf273a02e2286d1ef2306143435547db8ba6276a2dcc05f012503ce1fb80f2838b460c0e285b92c461f6a3fbd27523ad1f6e4ca87138b9e1bde4cb842c8b73460c8f785b90d57092c7a745b9a3de071474291831c1e1aac8f085b904d643f4b0d91e91152564c42745b9a3e649d42dc46ab9d0a00e420c843b23ae16e48f9826b21fa0a9cb0d91e88b73475c2dc8e8500721064b0d91e9044614f648983dd29ce0f2a1c0c82703b322b432541c59d0a00e437b909b230642ec10a802f083210f421f91e123ae03c42e083d307362a1443787e7038a021c7d5805503b107ce4b0842082a34a4431081e924ea0f2439286fb009a475c8fa86eb1fb103ce3558854807303cc1c0803902a2588c85d41519b6e36d442c8151007e02fc29e91e9014e02840c48b57228207cc8f087130d4e1acc41093f119e11c4e2db91e11f5647cc346844d246a232445c87130436269c3fb91b28e27176430583c9135514f635c85c318b507ce42c8151007e02fc0508fab014e2d5c8a0856d1b6a36dc35f87130fb614f425891e9279e575c8eb8261007a43f42ee81f324e12166b118151007e1f965ab8a8482a3588c0a847e38faa3eaa29ec6bf18b602fa0a8d0bb0a7a47a42db8aed02a2478474287e51b6a36dc488890f0fc60ffc02585cd031a50241de93788fc70f6c2b686b30cc619dc35391d723e6176430588b710ce0f7429fc48b142914f646287e4810b1f8c04241519d0a42ec3f282870c8e15b423686bf02a212d425883c9077614fc8a088c523d216dc42c86590a7a25ac7d593cf23ae1004281826121fa268c153869b210e533242cce85118a47a442c85cb279e47d43ba91d70a9e575c05080bf008e3f64474c99d292235a242ccdb51b6e216432b48c59b6a36dc0e988598daa064482047e5ac4611ca352c6a528991f5e01885b5038a54ccae14473a4ee2a1201cc381007200fc3eb8d89017e49d48fa89ab134e475c1e4814f023e3f6426184730076241a3ebc7d721751f6e01f8db51b6e1c4c8f4821b040a) (ReplayFast.packedGroup 6 0x291e7b18f3f0e5a3db2521caad2365287eabc8ab491ff33d447f41b5836a28ba3afc75f15e121de3cd88768a7b012429e47a581c21e9241fc337107d286e47a923286130c3c1844947897e251a02ac22300a90f2e2d883ca8cc710fc33145198b561462505c31f192d06963d581a4940f02ec62d4561829e15823b4c2110ed127e61058bd293eb036c02b947093e7546c21684d88a6f40a45e482d71ff90236294808c8a670ce4299453588fe30da299c8570a6e49b495285350a6634ca4f8cfcb231e130c8cc434d869a4da24f7c559016e35ea4f4c491091630b23f9c34d1c291f7688482031d45023618f8141024602340bc46d7861e02043ee402f805a00ba09bc0c7026e1fcc05b86d68fbb14543ee8c9e93bb32e46f9472b852223ea2afcd2d256e2d8a16fc4cb05bd0c8e1db847b0abe145c09780c71a5a2d8c9fd872b064507669f295bd03b122feafd82808613053c45f8309178d271e2c99542938b2e2452642df97e60b7c80e8b04836b0ce44fe40d182924f9406881b4938703a40778dda935b03b475549a3917e0c321f0c3e1151126767038dfb040a37e24cbc0031c3925fe4bf807b00fe2b524bfca59010227e21b0c36113d1158e2b18aa292a72a945c8490d8912290a3f1c7e312190bb60fc895285d70bac17649578dfa4b44953495582b629da238c43d096911be61c846f090611c4617439d80620e724a9c351050125463299408929311d42458c3e928f061c2aa4913a26a3f04261913e921b476473e83d9239d241e02283fa920302549ca852700ca0fea47bc18506a123d61c6838f198523ae12c887103be095caae48e3857e034a46bd3c5033523166908d7d04863302461c0a12835213e427819e917b3aec7a184c31e9922de103820b23550e061c08e5f11173c64076917888df30cc2378c3e90ef4e3c95c486fab32037211bd0b31e8e08dc89c4869943e569c2488429171921666538eca884f02ec74a94668173109c05c90e490ab122c5bc484f833a06140e841c5838a45ec8b482251cbd20f60b594c882a305448458e5f043a45ea2efc03d0bbe397a2f2c3f7008657621afc35f0bc920de7d382331f25177e2ef917883ef07dc80d462fa26e42f47a2406180c223d2213c0b90c5e422a079c04301e60fdc25980930b72109a40dc263276d201609e81bc8fef12cc21384b4810b16a41c7847901091fd601f95d88fdf08047fe47ed91d646a23f5d125235a08e48504677892619da3f4c7e91a4e43aa3f4c7e904062a9c85047e99c520804736406f881a01ba3f3ca17170a01f454e47e38fc647441ed8e7a8fc70f441e98e7e8e9b1d348f147db9c523a0411c8e4e8c6318c48ed47d78fae42cc714822521411f5e3eb8219043639fa3ebd1ab043a39b23ead133215a08e48e547c5857e0dcc0cf47c3832a342a389c71310351ee67d38eaf04a23e223c9c2511e811d36859823922711c4e3898205042238a239fcf8904723e4a389d0b31cfe080c87c4705a3b642c41288f448dbb080c3ea46ab9b4a00d481b4631a26e08e4858462f8406397a2f2cce91e31177e0738f968b8305b40b08500870310841c045b783b61f6a29ed61b03d20ca4a5b451f83a2342a286c56b120111ce7f28f7b20722db47fe446ba79a06f2232c97f0069108607880eb1e8900f601e8e7d01d238020fbc1f71ef51016ab3819508090fe636e82b087e7010c65741d982960bea04dc09b03b1019e06e8067106d0fae320879287d32eb44e142d985b251721d6ca1913e2020452843819bd603bc0d7435f86be37ac0708e0086cb13a4235435f81ca03ac757406780ce037216dc0f1206d08a66d98da3098633aa0fbc0e51c2d07960fb8364838b071473f821f2355071611182211cd901b62f4874d00d906de031803f0e0905460a88e29044642ca0a8c217042a39fa05cc805042a07fc71e409d9fca091481d4085871a2f0a02ac3d90fad00f607880e51f4500e62ef87b92ba500d60c88554805f054c086402b838a00d404286a7005e237c2e78e85007a47a4015821114f100ae0e28035010a1a9c01785cf007a47a446f8e8500721064b118f4f013a00ac13090fd00aa054421c91e101da0f6c05c9639010d054601c8419038a00d4042802f11be3a1435385cf007a47a413081e521f900f62f18150805f00d40e280850d4e36d46db90bb005e34e401e8e8504c243f410291e90b860fa44718dd107f21cfc28081b722822a440f8c03f02c900f685d820314f100be85d8085006a071401c802f1d0a07c40db91411522098487e90bb086e099c7d5808323d2177401e87f524e1020e31986a70b86178cb0083e9067a1194341402fa17600d40e280850072020c87e822923c206dc8a08a9100aa00bc20c843f23ae17041e9839b10de1f9c04380e7118508a685d81f1810a00e421e8f4f036e55ca0ead2750891021601c81c5006a47bc04291e903e207547a741f384a23d3a0f8c5b10832096c8a081d70c5e0d7c85d81f11b1249d48fa91d7070e098487e85dd070107c612d91410c5e07c4742826121fa177413090fd04b645043ec8fab013e49c441382db045107c61af90bb0832098487e81f123c2213c45b886707ba1fda0f8c4190876079615391d6810b47bc01a81c5010a3d3c0e2803503ab096c57441b7838a096c01a4085a3de586c1af90ba8107))) (q (q (ReplayFast.packedGroup 6 0x260c4cc86970eba227c32c84dd00f1005600a859703d200740128023002a366419e8a270977299c1efc37913710cf609c8085003a009401180151b320cf41c5805729da165c1ef8429164207a425d837910b112ee48e80150b2e07a406c960906a600ac52a8fbd124e3384494807516990f7e00e8025004600546cc833d00ae159c1c784bb071a0f7c21e950d2c4629c43b687710aaa00d40c9837b002a16a4012889708170c7415843df804600542cb81e913e50cf600a85a50046165c05f873b0cae1ecc14f8726827324643a9808501b200540128023003a366409c80bf06524c640e0833d0f7e1db43d186c70d6229aa19ec023002a02fc00e80251b3216942cb833d0cae2c9c393433da63206fc0e08329003a009401180151b32213c3c4877a865306140e1819a82731d4c02b81390816126c3b68b3e8273268402b818512ba04e20e7ca27058a1dea09cc38b00ae53b41f480d9010a1efc09c80b1022f0e2c02b94ed010a03644d889b3133226a43848557092a303c08b80c12492262a09cc38b00ae53b400e8025004600546cc875301b20e3c48e84430c321264323876d132a26844d889991352262c2ab8d9c810b0cf409c8cf30ec20ca43cd85ab13420f7c0429295128a03644c189b1135224644ba8307039d0f7e67983df128914663b887a287bf0ca43cd833d07d200740128023002a366428c83df1231146606c800b13610f7e26f900311f2406c11d89a91d8e10f450f43298ec2015c19e838b002a0094011801d065253b46cc83e907be408c02b8567071e12ec01a872687bf015c2d5868110360212194c32901b226c2194ccf3128a04e4679814d0a1e2a9c3b080570ace12ec1c7855502fe16ac340808514d64edc060846d066632642b8414d81b2250c4f141398ec2015c2d285970af21e743bb865700ae16a42d5838d0b2e11e460840d981b20f7c06c887102720ca44e5814d13a6121c488807d1626005400e80910716008c2cb89d907263a340f480bf163d0ca606c8a7f00ad053609c80d900ae29fc492413981b2015c09c814d0cde24b20a6c13901b20f7c5898015003a21c4048891100ae0e2caa8866f0f5627542ae89d08273036402b838b29da13445898015003a0364438809112220e2c194891f124228dc1c987ab1d1e053409c4329931a1e0c06c83290a32253a194c9110ada2c4c00a801d01b221c4048832907162ca403e83931c3214640e84b2981b2262c438c057071632a23c1c9110652260c374c5110672109464989030f061964535887108da0304374857692232c4c49e44dd818221c206cc0570b4a0e342cb89110cae137421e80d911ea099c48c93dd13420ca41f489a9143f015c2b3838f0976125480f91950eda00d226ec4d1162616942cb89110652195c48e838f0716110c236805709320fa44d08919127a35c44d486470aee22ac45287f9267e1a6c32c8871018213744c5491192221cee00a859703d21cea488c4d106520fa45898057016224442058d97093224f44d0898b1232266450f9226964f1afc3538a6a963f008c4f986bf0e7525760e0895c8a7b26e41bc8a268653015c1c7838d0f5e2c7c488853d1b1a10f4194950d06f914f658f8911003a009401180151b321ebc29e8a271643015c1c6843d01b2099c47a4b1f8f5e2c8401285a90b56165c19486fb163e0ac49654b1f802a165c5e0836d03d22c7a590c19b0df64b6258fc02313e52c4e02b8567199e16a40128b128e77269439d84d8923b015c1c5838f18610fa61f4829305222472574cae91c1e447411e919a96270ac4195811f0df60b2a44ac2b105951a5e5538574898f19cc53543a5833e0e9458944238c3a2f62098c1070d2e04c444a8423098d2c66167961119892c4e05e8426961b13f417d4b05840243e2580c7ab0ca6360a578c249046644e489f872d22492ba6707822f04924582573c3e507de1402513ca2715ce435c11e908495cf08d4127916095b73e7c7d2872d1f511b4688282031d3511be368846e95ab2c8c0058c3c883f3b8485a841f21612b4e6f98eef043a3d8a568d4c502212b3e11e8f8495972b2c75482531f192b2e127824d1d652b16562824f049a3b4a562cec104a63fba55ac22f1d6e130c7834a77848e08ec7df84c3222502761ba8377013a26d653b8241136929de7ef82491fdd2986129919a94ab329c76a49539d8e3b2c1208ec0813b027447f4859994e55ac42c473b84b6096443846b392a6288a2e3c5c70d66295439d8a76895f307ca7884ae92c71ebc3a8896325d2538c53047c9a5de040a33bc0c1154e303a2e3c5c70cee319c2438c748217312c61a4109821604243e449dd9f3a277407280eb1d692ac68788e47043241c238ac5270e292ab61008e34954f15642ab8c0495432b140058a86951b143c300936d11cd2566384895886d30da457d4a899602002c5d74a0b83722e5a34bc511025e1a5ca9f4847849645e2422c573113e2c749868bbe903b006440e471199aa1bec423871102064cf4b088c16810b165c042404180860104167456f8eda2ee208bc56f27723672045c08d022e04f41a48a0b13ea18f427d808b2a5d1b463688844921b12544864a8388fe310253cc1e126a929d66f98f3f044a3d8a38ac715273d29c65428a2d2135298629392f4949f1bac8cc42af855e31f24f7c48b13dd) (ReplayFast.packedGroup 6 0xd4c16e8ecb1e323aec6f5837102a6087c7a0810d85a60c5c42587fd02190b7652983530b1a0dc416e8ae31bca3ae478d82d3054a203c4248317044a08342ae8ef30bd317a431042dd86a609246f88ebd1ea2087c0a982d3054a0b7418b458d9d8e0924769433180aa0c54162837912850c5602a85d32c320b144a181cd0df655d418a944115422b0218ac0550ba6583c1628943005607a400796190bf610b437d82bb11de0c541b683310b1a08ec301458d885a190a198c3530b1a08ec7268e0d1c960cc4728458d9bce37a46ee8ded06630b4c2c68330862b0c54146c28d048e08bc6f143158f4a091c11d83148f4b2b8c1178f0102a63ada39dc2d312761fea301c3531daa3c4c75f8f3f1e5e0db411e81531ea63da416982a5101e212418b8a75041a207c77d45a99d0a396c11d8df289a710b45154315a21a054c7df428d9bca08ec724405580aa173cb1181e9009a034c3da87b30f5e1e7c146927500aa173c0f4804d09a6003cb07962311de250ca209575085a255451b8c1d0b522be4547807b05160c5472e45a9946e002c6438ae1191625645d1428d80aa173c0f4804d2c46250c1bc80d280ab23bc3bd8d8d00aa5864b0d85910b260a341bc836f0012263c001905318f22dcc112820f132e4004af88ad729910a3602a96190b26586c3bd87b50f6636344779275001224140ca94411bbe16a41468a1116e6002c00e829315f90a36301800b003a0a341458a088c07309c1468603277e3072301c33d0c061cec11e8fcb149e463a39dcfbf22261bac88d45a98b52308c00e828b147116a65088ba717520a4c00e4575a35a1cb48f143a7847a444219ec33d129e465a19ec22f0492456202ac9570f46015400781a78c821de202ac9570f46076c0f485930456005c39d82b912ae1e8c0f485930456007c00b927324ea22742e4877b127a0dc44778a530f6a1ecc3cf8d8d26ee076c7bb80550cb209ac17a81a7067a11b425a83a72a76514431e850306d2499c553857515121d6c44f88450e12554a19ec1e90b2616443bd879f0f664ddc6c687b512ae23bc529893d06e21e8c9399275113a0154341844b0b9209ac0d3822b0156076c50d83ff0b8e001419e8fb11eba464c90787a522050cf62e3833d0b5101563d181e90b2608ac055801f002e17242c8927324ea076c3c395d718c207f40ad83ff1126001402a85a9044a0cf65a6833d179a002c2b1433d91fa0cf202acfb12422464c90780552415255e3bd8379127b4ddc0cd4587927a161c12382491eae3d9c2618ebc91df0afc16088ef0092255c0694955937a25549df88bd04623f04261913492af0afc1bb894291df0afc16081e911de173c1bb946c8b0f27c4129858692ab29dc55a8586803b00744aa823d1026339c8b44955a23644343969116929f08f488b4945817607924a1c19f0332588cb0c85d326ed24f69df88bd04963f548e984c323d924ce8ed90b1048a45e21d2c9b520763f94122901a85fb1c5c0a582fc802b00541d243cd802a0f32496c01525c9022e00a808a85f3005417c41d9802a0762068c01501a124a600a895690ef005443b4427802a109a0f2c01503c9143600a850c88d70054235463d802a18f2493c01513250e5e00a8396834b00540d24885802a2212492c01525a1224e00a88928ecf00543b34921802a4dc248fc0152901247600a8932923300549e646d3802a1b4a488c0152435116600a8458919b005446642e1802a0b82444c015111123e600a962c91eb0054b174101802a04020a5c015029522de00a941c912b00545f54871802a519a431c01526f1133600a84cc903700547024789802a3a52095c01502551e0e00a93128ea7005495441fb802a07ea39dc01524fd1c5600a92528b5b00542d64027802a009a382c22f160500768cb801d22e11ba612786e91cea080472146e98432080c877466f8cde433c11a91588cdf093c11e907e8c33083c76b45db8bb6086c58545dba0ce083c85045aba3562c14859438b87161c122d4d1d904a63d6a1c5c38b049e094c77345a5845e388a26dd17109b6465a2cbc597040e22dc10582492385165e2cb9105044243ba2cbc2490ae308cc86e455da32e45ec1298f2089bb08f488944db841e43a2263c24f04a63b7a1dac5db076a2922257c52b0ea90fa600a93cd2449065e5588197041a2ab21c7c38f046a2a421c7d0bb04763bba1c6c1f321763bbc12990d683e70e340f991ee871b093c1268f688717432c1268f5c86cb2b1465b433d98ee192464843279a5234ac2aa415b864e056c19e847508fe31d219ec955064f218c193847d0902297a193c86314ba1254636415b9902056c2458c6e829b136c0e68365095d04e688b8f0b048e44e208bc0150e2a381206cc1c32a6d0216126907e80af040c43d8aaf03d1009696d81e90b2a1c0444a4023864e2f3494e92ff023e154c01f88ed03d2588c99d4015802a0e2c3818dde803b1cb48cc401580ae007400a84a3098d005604289b3002a260c011801d0ada036402b89b1123226a402e829b131a23ec24d88151279008e09c8944803b04e44a28085136600544c18015010a036402b838b0672008c00e94ed0f7e26a414889a101b21ba449e89b11232002c08b80b11a89007609c801d0299008e06c8057071e0e3423688f514d6543433982670f7e0fa48c4401d802a)) (q (ReplayFast.packedGroup 6 0xeac67b8a36816712a42b680b3026a285c485805d144204de29184cc826b04bc19c87b126120c3c144836310b64b4c6828a3081670ce403d815d018e04d49368857026e0c3c0594137867201ec0ae87b126120ca46df84a90ada0d6c29193df035611b409b8b8486b7031c19c87e724762e3c4a08b9880f71ec46df9309012a0ca4254856d094653dc53f94010afe140c1db8339025e135c03d87e71d0a3a6428a835b01d22d8228ac77d11f6263c2438b9880f70ce43d8807b13463a2c13189ca89af025451b84d71442353caf5897f1d1d135e9938bc5142d0ede3d884a3280236fc9848095065212a41db8a03140228dc4fd95eb2bdd0ede3d884a30afe13a427286cf1b7e4c2404a8329095213844e6867308c6153c72d85650b5208d4a0480491c6905763d89309065212a41db85230a2a05744b484cc82bb04bc19c830f05120d8c457885710b6150495292d30f02341426b815d14a114564a684cc876f15b41db828f0a2a0c3c58b8339025e23ec3c28c5e8a2b2bdc5d0805d17250ede5368a05264e28620d5c515025e157c1db80c70e0e06aa4e8c6bf071927362708ccc9397128c33994ee93470a5403d8e6891a71ec4194c0d90652011c0e184a91d2613b4a1c925c861b2b9471243099346234c184830c9387013c4e1822f047a362a4e1cd7d046636b21c0c04900860e02184c309159925cea8d86bd13490e864b98e6082570e8409595488faf01c40134251a14246cc36186bd0fae46ac8d685db04a2532479849b5801249cc2c98b50906b08447c143998732067441a9476936739d411e8e4c8fd71fac4d99077049e44b24d9c235047a42a24d8c9a91a3226b669782491a4126a64d48241049e362a4d4cdad048a35f211cc843009e36b411c8d20926333646a08b6d1b5122de32088e0903b496c40e89ce836706cc0d78931116e37fa4d0ca0d07c62a024c9c07f18e524ee0d98005116e24ec6ff469f9c1237d42618e028bd7264c8c941b38d3e17aa048d3c7036602424ccc1250232009a4cac077065d1b3e36784a30ce61ec4a7743438686176c4ca86e90422089483249958dd20d0c713820f1c41262e4ca8999131638924ccc245049238a24cace671c6209047404993849e42423f3c4e10fce01742b1498f97222bcc5c788fb153526365bb848716f1262e1278e5e93071ec4a6d4975848243124b9c2411c55257612090c292a725744a982471a0125764a9901b049a3f7a4acd1d723c23d3c3348e8492af48048fd8e8b0cd23d4a4a7cf331cde46dc33491b48d9f128c12c8673015610b43d886ce92873d741248f1e927b02840348026926324ec49881ae927724c44e144af8e2e12ba486d0371d9e09347f548fd883a1dca477cc05146e122c23a8c7a917f002c52648b781d2038c6f2469f81ce1a7a2f5c5eb01e226b2095d3e70255207e40f82809097227442583b4913b2274524848d1841227624584891495212e425888d2b32243461d488d908a2a0c525484b984230e4acc88449093212424a849116652126500848f141121164228c3f09022922422c49508fa29123fec34f0ff9207e174827e901f1af435c935a81931e6406447fd830a15ac939855509e613c441989368d3f24c42f580df1e3d0e9e34f83a7230e08bc8a243a784920e9a34fd1cb226608cc8ba45778d3e421c2bb440f8b36103c45b47fba4ea07a4a9e8a928f771ae435e87508f4b16d41e885d92b411c462e781db03221b54813886325151bce357827e80d701ac013467980b613443df44c5898a1bcc70f84c48c8713143d78560898b2fbc33c8a3b0c8606845ef932102fe35445de922924da215c2628b708cf319e43df852b12e630843218c291836047c37d832b299e2ef458c81108cf336fc2b08679184106e661d81b9189d19e65f789e113ae309c58d800b1119158608f936706561c4222bcbb905090c8e22b9226839f07840ed811f06560b1a0d1cc21039a1eec6dd87b50346073c53e8aeb0ac231a20e7cc21039a1ed460f92fd09da073c0d18dbb14762b0c5fe8b1b00ba0c8c604849b1825073ea2093190cf228b421e81ce8eab0404a20473b8dfa1bec397c8630ee91bce0e480228d33074481544278f2e1efa08ec0bd084d045608e811513e9190e4f08b1a8c5324943aa4603809e180c117822d1a41180e6be82351a3117a668a80a514cd15be15f8942899f43cc73c91c72392163c8e5449da77e244c11989cd23a5102e1ff84a727da1bd2198c2491ec10c5e7df823b1d710c56abf86f324ee423216ec3a512a6406c7ef927705b909f60c3840a80df01bc341827d117d01be03783cd04f50b7611a900285a7011c0c9928b2811042e02a810b049a091c68c80b109b2546cb0a856f05a5042e08582d38162015484d410d839a235a085c0b100aa2314a8d84d92c2a15ba02ac35311de015416285d30df60aec0f4960f2c3200a418a87b30ee20cc452982dd0c06042c125903b23423f54740837102a6087c08691ca8217294c301927506a6042c8b28fc922ee397c1698153093a2194435872f109a439418b85e9038912768be849d0d32133c2ae83c90c5245e2301c24704a640848b38e671f960dc48c3873b005d0b761988055062a1dc42e9961905760b747968f2b04923c5216ec8ef00aa0c543b885d32c320cc452987b303d200a4b0786fb058a) (q (ReplayFast.packedGroup 6 0x10fc1d98dd10bce0a143ec83fd0403139427388ae83eb0dd41bc8055006e26e43b8876d10b21ebc011846d112a0a7c1b785d12bfe19241d98dd11382179c14287d907fa1394457403786f2008c02a86d90f3e1ebc3da8895053e0dbc1ba828704b6096422b87d505ca04fc2e887710c920ecca7285d708320cb401b82010fde0b8a01bc3c90ba23f8c7f38fdb127e3dc47f982d700b20fc476081f51fd200dc41385bd0771080614f80230f6a096c12c879f08ae1f54172889506f20dd4126832d1d920804761432d86ea0de444a802300aa1b6414f87b504b609643cf84570faa0b9493b813e85cb11b41b482e506591f56240847d0cbe29ea22bc25904b60de401180550db222541b790571a1e34343b684568db31a24001825b207a093c7f8412786f2049a33bc1270ba105de2478a14827f40bc800813f02ee0804b088fee891f123c2498a1c86d323946108b95091a2872038c0612729008e1bc80710046049e2e7892e80471fdc0118071112a0a7c1b7837906ea049c2ca85cb0b9a0da442c8623087a2c3c3da9395096a5144332810286d3164c36c41e583360624216412780e20de43ea87f706ea22541bc85d100e20a7c1b7828710b2188c653843d2a4a51343d787b503ca2844999828506d211c409386768fef01c414f83790b861fdc49788590c4610f43d794e4925f04740f447f780e21fb61bc87d58c721b6693b88d68c931ebc3e94623a01e40dc11a8fea80470dbc1bc8ad700450fde7f68ed1049a40e21efc061011d068e2b681a283df08ac2c985a300ad04fe09f902e82ef40bc800820d1c3904fe800820f20a504760268049033d01c602a889506de0de41ba835307be096c12c80710e4a16ac08e813f02ee3f9c7f88f711fb60b5c31195be82ef0d4c12790450faa400209fc89506de0de41ba828706a63ff429b81ef1fc904761ba83790b56225409f8375112a0de42e8894106ca0fdc04a807107be077c1bc8375127a157c295811d023e05da038c37900e20d9209fc7e90dd224fa038c3df0c921ed412c825b112a0a7c1bc80bd027e01c436c80930fee250236cc3c9128210ec8d787ed1fde3dfc82b904b2002414c2da86d88fdb1fb47f88f711fb63fb4adf959307951fb612790391ffa40f47bd868716d901c61ef825906f219243da825b112a0a7c3f6892f00e2250421d93bd0fed25067f5904f049e40da497c89507be077c12c80a50c9202f43eb83791ada1c5445947d789e613bc25f87d680e313a427680708fdb0a7c48545ab9fc640bc1279028827f225414f837906ea250409f85db0b5646bc3f6413f86ea0de414f8895128204fc7f1824f237e43bc8d782052c0d04fe1ba8379053e22544a0813f0ba246bc7f5413f849e086c1009607235e440a08ec13f023919261ef892f0c9125063f486e91fc624fe7ed820d1c2124f62af8b56925f225414f837906ea17441b2890bab960022324c7b5053e0d4c3248a0b175519261bc83df0f6a096412d829f121619245b4490ba09e49cc63047d585ae07be0f783188c0b18143ea473f9f2a1cfc12788fe8c6318c4485823d049e41f2485d153046a432a44ac055112a09541ef49099c4608f471848ff959e3e52461d1e31d0208948d647f58fea576402189a4915f0b4c167489586ea2254b118d47112a588c1ba817b115e1dc43b682c911320b4a457c8950326011c12f826103ba0a7c1bc8081128a029c3da876d2bae31840ad877e912b09541bc885910ae067a42fc04f0e9b08d4677411d823a1d3242bc5cf191d1f9e10e8e4c8f7331fc8088ed1046a588c7f6470f845208f43874785a25646ac11d82351e72588c8534237898e2f52042c237010a08ec3c247a5a0ee3c041269124871f0e3c8984785846a3ba23aac637261e31523a6c71503350d1e3de81cd0eaa0d1a337c66f0e991d560e687bd053e15bc538473b845e3c8224bcf3b1e7a3ab479a8de9092e3cda263c4c71e760934854468d9e0208d476f434384aa0d0a042c0851e1519e656587b88023007c00880be8c5308f48304613846a451a302c605047a08d485f4605a0f6093c8a2455f807e011c0b940df849a3e1c06f8e248a83460c5308f2885bb26e465382dd0d7a26ea291ce13046a384228aca2d09b113d6192807e89c30cdc1b1885710be4a94961951525410696820905b049e3fd203fc52b0f56069430985930b4601fa26bc0af2a8e299a048c05f0121103e3b08799112a1dd21dbc68d0f490eae2c9840e872f501c33c42fd89ea0bf21b0c31f15a10d6e53c8628865329e41cb42e391fe40a20f2c7552ac906ae0ee893c82bb0124461413783c21b6c2d641358cc64fbc41c40b38df61eac3bd89bf14f21cea040c1dd03c901fe49088630eed01ee3d883291b7e12a42b6807b00fe0d84484813680ff020403d87b11b7e12a42b6807f153a24bc02e8137154501fe03d87b126120ca46df84a90ada02cc03f893f026e0b8a059c29501020ce403d87b11b7e4c2404a8e8b1cd2098c70580c713962af2040c07b0f6236fc1948a8680f71ec46df9309012a0ca425480b30102138403d8af515e64e3402d83ab19ee2be203dc7b106524c240598b150f620ca46df9309016602042708095134601ec0ae847b1d321b1435f8e9f0c0a0ca43bd86fb163902066df9309012a0ca42548a03140227ec040938d00b6) (ReplayFast.packedGroup 6 0x474a1f5c0a504ae0faa203c9eb061e0c14507434f869e19fa1d9c3b3118a091c1268d18869f1be43d0861a819f285457980c7170d025e04b834f0ec215a43bc864712de19643cb89f709e21c6438e80cf0aaa24b4aa34101830a4c64080819886ff0dfc001837a8773017c01343758a9a0bfe03087148453156c493866b0eea1ddc20385510dc2191c0ce8507016210aa0cbc70310e905d60ba9623032d07ae25e84ef09e21a9c2fa8920832f07ac42b8175832e0aec0ba4197832e07ac0cb82291b120b2a114c4b9024e1f1c1ba80492c4636240f482bf0b260024027870f06ea153415f819906e60a8415980492c46152c25c81270f8e076c2a484bf09e213cc11481ab2872098c4fa82ff08821e4436382df1b8508a609383750a9a0afc0cc87cf009207a42c982b30012013cb0d962309721f1c1148dc719da36446e68cdf195603fc1be422986ea01240f485930566002402782bf1b12586c25c81270f8e08f41148db31b1e33ac6d48cd901fe368c087837d029e025464d437d870e00ec1ce88d910c90dd62a695a486df047c1654127a4ea049a0e9c11f0611049e09382b9058a0afc27784e50402100446f81d28403172443d41d3824e065e16281758a961de20afc15f1982331c1248cbc82bf057c3488d7c82bf091c1298d8a824f049c2a68174824f07ac2a584ef09ca586c2df8400821b013c0868cc1045e32f2086c23b046235f2085c74d19fd026e100823b0f4901d603a8771213601d41098bcd0ede1dc4037841929b210b412c825504b62ee44d38d4b195a065c6728cc90136375a03ac0752c2e042ca8d83b317721db484d407580065364037800325b2066c1b681c914f21954977891f085a095412d89a7021a179c957807512c6040a03ac5f700de000c96c819b0392073414394a52aca0d4c32387d3258e142c0cb8a1100ea2bec57e95a70aed01d603a8b6e821b03d4081406f80de123c31c815f000609640e9836f213a56a4947875511ae04342e6825b03920dcc2168255024e31843a8837d134e0ffc0028bd70ac50dbe14f815f80aa14dc24786390772195c2a2806f11ae170c2e583751ff20dbc0e4815f04550ece1d988c482bf269c0af45458f5e1bf21dcc7b30771057e0af8b728a8723f4857453780aa01bc84d806f00aa0ddc4a944bbac3a06742a68bb8827304e411d823122f5123e037848f00aa546a247c06f00060154a6c445795ba08c4123913488532b741178f06883b3c2c39d8f4687e3347c68e8554877301bc84d43b3997a090465a437d9486291c12690ab21b61cb48694375957e3fe4396909b06ee0dbe1b78819049a091c844436f9e2e3cc41208ede86d710741db432d84823b92194c14d1b4e369436a406f80de0ca41ba837324ee588c4dd411d861a090408e4329a4ee588c194806f06ee2a12194d623153104762d28e2480df047453c832910420cb403785cf0092218c3ba837106d606642a6854728110dae037811d065229e441085cf29a216b41b595d124ee064c1b785671b96056c0a68da686df01bc08e832914f220842e78863032653442d68637289a01241b595d124ee155431b943918c2049c0a68da480df0dac93b811d00de2a121b5c32d065204741b78a7910421dd443185cf06de0cfc3e4432d823a0ca4410832d00061dd41bf854b0a8a065438882ce865b0ca408e837d06f60dac03785cf00925134196436b823a0654ac282ce865349dc19486a3000604741b5837100de0124196438588fe2ce21b5c3290006137a194d277161e04743ba87630652588c16787c905920654023811f070a0dfc04786b90d7e0bbc01595e30c4631ac17185230ba20f6c5c7411d8ee2047493b876f06d60ecca04804915090eceb118b4e86d7588c301414d829a1b546c3822f1ac90536027822f1b0904763b78771023a064414f8a2d2c461d541b585551b6a013c11a8d3481eb1c8407a85f4823b172c08e829f0cad04761d981990aa215340bd877106fe49dc2e5896b0ede1934a048263023a053463081270c450ece162804702f61dc493b876f28120de642f8db486d7159c2a385430aca056c6e58da7064e08d46b2432da8720a0213ec4bb0ee201ba0afc22502bd01be001806f0976546c3018b4f04fa0b3a17ec6d50cae0b963b6928a80df000ca8d84bb0c062d3c037827d8eda0b4a037c3770006546c25d84df087a02f418e836b0f660664166818704fa0784722859d0b461e7c03742e38f7240e210cc6bd137107ee0ab81fa84031a3479841f5a17e3d4412691ca82ef46b411f8f30827f26cc73640839c8638f411e8e36806f067c9e882c50ef1008e82282531d99000e14f802308da1ed4001825b04b2020c093803724ea587c224412788da056c92d85c6806f1ed414f8037024e2ef444a837506de000c041837906ca029401181770ba202f417e890a824f0dd41bc80830b56225414f80230f6a00dc0bb813f06de0a1c29b824f1fce0b5c7ed40838fda000e14f80230f6a00dc0bb846d112a0dbc1bc8375000604fc33b812710b207d43ec8285010610dc95e41f58fd2148c66e8219127d05de610886906d100de3da802308da225414f836f06f20dd43d780550f3e00dc4dc87710eda07d41b4848f0c9e08040bb8495171508064dc8859087e10a417183ff0fb20a1434185ed04020fea171c9b910b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4c12a87db043a19ba014c13f005106eeb0c960f1bd504fe3db93dd0d7e360a014c29f0052257c02286fb0f5615845808c551b06193426688850d7e149c33585be808b1bec5f187ab0ac21dd45ba8a9716de2d4c508875b107d00a60de82c90052011408f81250f5604fc35c81bb003607740ef808f29b2065417181f50a4506ee09f87ab008a047c16481bb29b2011416487ab032a3fd20ddc6b90c72249429b80950a4e24a4161874e827f1eac6c14109812a04fc11b84a7102d01160de82c900521344022834306d61af4361810904b2097c484866f0856084431441098d861af40848df911fe3e2c12a883482130d0c35e86c3075a020c1c787250d0a11340848e311c5e094c31685b10bb2378433088c9118e22e445686070c960f241e88419287e38aa084c3ad010604240dd832b01ce08021d6c63104aa2f5a1c7c88721aa095411e9082837706ec12a87ea8403020c14f83ad03a20802084c25704ba1fac318866f110e0cac084436b81060a7c8668e3521b242ac195838f1f1e039c2268ff503a20eb412b825d06d50eb6aa58937075a13f4211438f84b2097c1b5ca270d72141a041c2610d5a020a084d25904223eec8308f8301ce014c04f8961122e28dc4f5810911910d0e35f86c50d8e14dc51343038d8a1afc236834303a5011602280c58656007a022c1bd059200a4268817b012a149c30e83f11a3a0edc2368045018a0dac1fd40458a5e0b3c04a8527134e0a7c35e83030e720e3c1f280450a190ede1f882c9037a429436383b687e30b241db86c706150ede04a861d037a0b2401484d102f60a7c1f8836b076d0fc604a84a7102e27421dbc901109d0de631c94d886d7025430e8527053e0114047884f003620e4364825b0cce210c492806086170254293817b0e8a1cf4166830307ca01140b288990a010c0e04a861d0a4e0a7c48083fb033e25cc27e81d103df095c12c8936805305ec39290a103de348485d832b0d621af4361873d0e9642dc859830300c24e540478ee1005201142a14303a16642dc2368e29091e095412f858b0e7e11a45ec80e7089a0eb2164d61903d201340ed88cd053e213a100c9b91fda09540fac2111fb507be85886c72175075614f8b7d142611fc24884bf16f61b945bb41d38fd61afc8d490a5046a44a20dec301003d056616f8f04827f1b243a886f113b504b60968f431bd63d2c7a28f491e8e106c11283b6825b04b411f91e323d6230c8e9836b23b504b689b8e4f0cd244d2011c0232065026e0fa809b04a6093c771409b8f2642b2012c0c5124a17d440d4021931a284a00fc29f003e008400981db03be14bc3ca81d30fd6541c04d401f8f2a009422a86bd03aa06f4181812d0d7a0a7c09f88570136095c93984d31b8a007c05682c90aaa0fc48d9824d1991026e04d8cfa827f06742a388f7030a12ec265958c825b0044b1192db0c9a00240ca80471a221f243b7837912a100960ea8303040249d409680110092586c4ef9619004a4e3408f86c7102e0ffc1a7813e825b0c0c0ea81bd04020a7c185877b0d621b1c361817704ae09640f78017001e007c01281070f621e6c93a84b7006e047c7bb850b03a20ffc24b8937129e04b43d48aa70ae6228c969815913d602dc55d430b860607540de820124ea0a7c16285d32c1e17ec47a819d0d8e1b0c47b818507fe132c4a74201846e1fac0088b57008e4b6a0eac1bd06060a7c25494ff0ca6075410086c707f21fac12b825906162fa426591a52372093c851430b86161faa0dec303053e16740de84a90ca6075410086c707f21fac12b825906170294185838f83a216aa185c937017a2462100c1d50ca617420eac65303aa1b1c18541bd8b3a0c0c2d288d3053e06f435e86b90d7e1944326820108de583c4d3822b071d11be2a583ff24ea0e3c12b8259126e13b49c24201837a194435f86b90d7a15ac14f8817030a152c1ff860d031a20e447084e9077a16243b78d78837b06f440b820108de17463bd8d89145a1faa237c29f0d621b1c36183ff0a922904237813f04ae2602100d27500962d5c3f541bd853e061411b884f24ea0ae402682c5023207a44fa877b0402164c35886c702ee273c12b822b037a269ca9d85bf88de15222d2c59d060623d414f82df06a216949a686988b4b02545208e6e8b3b0c0c14f8be911ea167416f8351234a16948dc86bd23751696127823d04a6428c89389df1e65167647a8be906060a7c32982df06a246948dc824f047a094c85191271e6602946c481ee87f301243fd41d583aa08da164c76f07f20b22185c6bf02ee08dc183c7770ef6174c0f4800f0c810c0e14f879506120c0c1858b81060e0a7c5be829f16aa23d45f48b8326be1d7a185c29f0f2a0c0c18493510b3a0c2c62488f517d231445968307299e31322cec79506060a7c5d843078f6236fa181c29f061223d45f4830706060c445df4307a6a22d4c1838aff175e2e9403d94cf1751158e30c8ee88a97290473b4549812a2904002454593d22c2229bc2550a0f434c83882111c6913ce4d78491108112fe42a8b7c897b038c7b8408391621a9c12d866f097a08741028082897b10ac25e8211121238a225ed061047a123e588821d040a38f2215d06d219e08447184177885605dc11f8253224905de780823d02ed10ae8968f3b047646b2153d1e3054e) (ReplayFast.packedGroup 6 0xa7c0e381d103ca21620e3c1f101361af408f81f3002a050418f82cf055e071c2e583790b5907ce04d86bd04ae53620f8c09b0d7a077ca6c410f88ce15440878bca83c70964a6c409b853e26940ef825b04ae09641c686c70716026caa5846708d204242a8841507861e240ce409b934a0e3412c829f08da074c084809b023e0e6204dc9a504b6095c12c81d308da19e404d81df03c60d940f881f3070a2cea0f9c0c7180507c652f8a030672002c53284f914c5078e4d2829f04ae096412a81d3021211b404d838d0d862cdc33c86850f3600540f8841f03c6354a0f8c355063e131a0f3c11f0339078e05b848716da3bda0e9c185037b4e8c00a41a99ec63bbc1028efa82ef43341268f5e808b01148ce4163807633f43b991f082b346c48d38cfd1f99043eaed819c821307441b240c58d7a172c66b8584804747b47a6823f227d007e4b994d8802b00942cc85950b220a7c00f8921271a1eac3cd832f00462fa400a81bd04ae269200ac025003e0a7c9c687ab065e16442ca879b0b32248401186c30d8e1ac400a4023804a16442ca859912420a7c00f938d0f561c049bb832f02f61e6c39186c30d8e1ac42c981e7057e0acca4d8be902ea49d41a882df018a09641158009139e005c45383ff004503161a8815907f22c3ca1c8382804b01b401286c702ed00960d4879b004901160878fd0804b01145f4829f004a06a400f817b0d86042412c825704b6077c038806d008a06f493a81752c1e07a416082b307fe003400780c505be08ac2cd85a30e46008e1e38163004506f616f809a835301b40bbc071071a01b43bd82c1003d04260368071134a49d4084829f004a583c0f4804d02ee01145f4815882ef19c436481772c3a1e3a0bbc4eb09f60ff4312415986a20562084c6b1021201140bb829f17d21e6c1a84177808a2fa40bb410fa3b6473c08791de82ef01b403889a5037a00a40f4800f001a05ec0ba804501ba0a142c581fd0be2058c4db410980da01c44d281bd00520acc16081db053e031413180db1e0a0b7c084854f0cd61d4a084c7910c8a1e0a062d3d908d2153c20984fb07821b7c2d6407180e21e6c03886c30d8e1ac4b0c806d008a0a7c00ac68526a22fa408f8109018a4a7416f83510146061c30281df04b20954004862b02ee00fc9118015136905de30281df1c664fe4013804b099e04fe7f3824f240643fc7d68e890dba47f2084c77905be0d443b280090c0903160bd876b05be0d443029273006a36f46cf824f1a4901c60369619144e096c1f58257008a0a7c5f482df00e1021621d84088107434c86390711c6a163c86b4071a1824734127920480db01b4041865300e1020e022806d2c320a7c35e8be924ee0d4416f90c10c264732038c90f08a901b600f86bd008a01b4b07816b245901b6329829f003e1afc35386b90d7a0114342807103b649d40f482c108aa0ffc00792d9085a020c03689588107097c12e8957100a0b7a038c29f008a4d4432986bf0d4e1ae435e94d904ae0964475842d001e02b4418880507fe0b7c4ab406d87fe16a40368f6b1ebe3d6477d8f6307b606a2036c23b22ae19a48a74045804a0a7c197801e80531facb0c8176804b06f40bd8029027e01140418071018a00941008109010a1ae430e809500d90216127823503c6021435382610cde08148704085849a08d414f808504be162c0e982c90d7e11a45ec8a410a9239646fe844d03e1074e04a82c300c6149c35f8907011d021610e8095010a205c25382e30d9102160f18085040a3bc2084c1e3053e077c12d825904aa042435c86bf0c7224940e98a41012a15244ce8887089a07c49ec86fb18a907c62798a4483a7149c1a1410984aa096c126824f03c60a7c08486c9059202542538817166e081477c41098c3a290404a8ea2804b078c128823503a6077c12d82550212009436486e90c3a0252012c1df0d7218e401287ba83a7078c0e987eb0f4a11b435c82e30fce1e12038c0c50d8e020c014817b037a01c40fa4083808a04fc14f896503aa0a7c37d87ab1b06193446686bf124a4e642a44045827e011401481e302f606f404186bf0d8a1b1c06281f10fd608e468d866f0402081411a824f059206dc87041f18106031436386c50d7e00a40f1817b037a077c084820105920254253881703e5042636386c50d7e04241814083818a00a40f1817b037a07d4127807103e2020c18586c900da09543ee406d849e08d40f187eb1086395c036820321c10c2e11a86b906160d7210ec21d21be080c72a421d843a081471b435da2b6087472d430b849a078c93b8ad283e3093c11a80950a4e18740f886a705c60c2c0ef82550c7224941a1c74f1106206a185c1e329b10b8e40b843f120107c6364825b22c101c6126824f03c61af436182c9012a0b0c29381f1040a43bc6a48ef90e7a01c20f8c09523862cdc6e6873d120207c457342c9849e0b2412a86d1043a081472142c9849e08d40f1866f043a395a0fac02903c605ec0de825104021af436181f50e7a1b0c35e802902f61a1404a82c305920f2448087d903e224c457342c9934e1af409f802903c60a7c4b983650616077c12b825903a204940c7846a85870954a648d1a8403078c3428db5040202541e4861d23d20b0c102839129b10b0e3ec94c90c2a3eaa100c1e315da3a14036835c83eb)) (q (ReplayFast.packedGroup 6 0x12bc0f180c30916320c02e8b408187007c5348a6f16b229b2019cfa708363e82017c889004500a68ef8fd119fa473a011c013004a1b0c36381db053e005403b8023023e0494046851e804758748218aef0c5e49d4224802f006600a401180c3146e02dc60240c38986244c11f91d2805349d422485d3058200a4b0783ff025900be57792751e923d0c7a385b108360f4401d8c05073622f443585d305820aec3ff81bb005200bc7954025804a019600992750d861b1c1ff960f0ba627940218073053e1eac0ed8287002a1ec43bc9377288a01dc04680a300ca074440b89b680cb047c94e961d01620194057c5c5015e28cc23f8c02815f122c26040658b8a1a5c45587f901f628f45198bc513f90096009817b02ea0054012960f008602543fa80930e02047c18f805f00ca51b4165828505e61702051c3cd139d02360c28892804b0a7c00980150f62009416282c105763624427836104ba25b2012c29f00261b1c3d5801500ee1ec493a81db0ef254f40128263011a234401b884f03a206c409280d50c79023608f808d2c390096363801324ea1de4a9e854f26ee1b0c6ef80150f624f649d185c5154e028c08f8111253a140c2b988a310f202bc07a80c3004903d65ff8b15178a2fd2061c4770906300a057c1af11de1a7c2268c15180628d41ca8bf681470a7c1a781d1132d00960129151047a483a012cbd107b208f49054021ac3a1de200fc1b5147d004e00f8021002a004c05e80bb0101004e00f8013002a023418f8021004a1b0c35e86b1015e0a1405e80bb023e01dc29782cf058e009c3b582f301860f14170408d863e097c13187d90cca047c08840218026007c08f817b015e009435e86c30cde08e436386310042005418f87eb059e1daca04803f011a043c11283db01450096009801f01ea1ae43538109002a04fc0a5890f023e0444012864d1109052e32980f4827f194407a4109802a004c08f8109059e03d42e5852f003e00fc35f86a70d72194c3269507110a12dc41889ab004a1f42084c013063e005207aca27015f004c00f80a5002a050418f94af09e213dc04d80150026095c12a831f0cca4baa038c07115fd026e0c888b280e32ebc5c08a21175217e45d0401380420a7c038801303a2069400f9277053e008400981d1050e0b72009c015030a05240f78071144e15ac0a48349053e07bc49b8013003e50bc0ca87d904ce097c03886b90d7e02bc190809a81c71b549458464815f1ae416780f505ea172c0f586d5026d026e4ca89f500960ffc1a78e5b1d0a08d471a4013803e028403880132a0e289a038c021003e0a7c35e8071015e012c04d823901c606540e8856b002a4e8c470810913ea07843b582cc821301dc00a40e38432026e00f80af00960a7c01086bd013601c403981df04ae096412a80a50fae11ac0e88d6d116d02be04d80730d8e1b0c1ff834e81472e2c29f8b8480e3007c0518553013601cc36186bd0d8e1ac414f8685032206140c989b903be095c12c82550012164c3158071280602bc563813f206502be1ff804b10e2052c9d2409b8f36005435e801f013606140a493a303de1f64087409b8d861af4010829f0d0a07444dc825904aa026c04a83c908e60f2400f803f0d7a26e412c86b103be1b1c40e825504ae2504361829f0d0a02bc7f88fe71ee211344608b16815f093c7bf900116da414a04dce111c2e093c70e40218f620082041c8d3095215b407140218042007c2548109161e4e54469829f2612026c35f84a32b5a020c39f810f148201ec0578822821f1f6c484824f046a395a057cab70d65020e04d86c50d7e12a400f9309080a51ec0108109161e4e5414f8255010602bc520807b0d660b2438940af9d0a093c751409b803e12a42b285850afe139404d80a50d9e02bc062c6410069026e513801f095215fc27285850322005448785650d721a9c36a80250ca22212012c4eb09d24e5a010c01f02120a7c338926317c61e9c012832f06120fac3f586bf0189007e04d801f04ae0084a6187a709d627442bf40218136042401087b713a24f7a084c8150d8e36fa010c09b11a612a42b6829f0042038e4f589c500f6268460640218136007c367825911a612a414f802100f6303405b80e308ea32145a183e315bd038e08781092612208c04a8aa51be5008604d801f0d9e096446984a9053e008408793090a92025452086bf0cf2038c05b81c71e9d043e36386bd0715042633c86bf1d61008604d801f0d9e096446984a90ada0a7c01093090d7a0f8433c80e308ea2c941f18c4281c730dc0638b22804311b404a802101c6264c23d8c3681c730b423a8c2e8137007c0de809b053e1a1412d825904aa04240e986b90d7e043c07181d1208224341fb815509e60f240bb8ea71d862db47604177849a12f20aac29f02aa2912071c29f04b206f40e986bf0d72042412a809b02ee07540d481f301c607c4407801483e73eac1268f8e83e329244ff8a4d001635120f1c1e31292292445f89fe83c72b5461c417782ee47820e9c1090719071e6f8824f1bc1042612a825904b606f404d829f0d8e1af4361838b021e042433c8b3703aa071c453848f110e0b24226842b148a094c0738de0838f2cdc11b85db041e086c83682530ac506f60c281c712e609640de41c7830a078c0de409b81361af40f181d30136) (q (ReplayFast.packedGroup 6 0x7d43d1420d843204ec740821d04be43ec10691ad04321f1402e421d843a0124111820923c643ec03495e100ee06aa09dc219049e08548be80a103b6071c09d8143ac36478a09dc043264604ec02f80930a5236b46d78221041646b487d827302d6584c0a182eb07765642127c219042a45f43d1826921f6082c11fd61123c508ee0b591ac847309a45334237887608d60259438843b08548be421b82a63f540ca903a843308548be806d207507360e6903a842b017400191ee841f130c1be4205844608548f1961b216907d610481f48407081c16b829c8403010caf8859103d107e616b85dd13cd07d613490fa837b0b140de81f18ee2426a0dec5cb03e206f40f9c14d0cad06f63b782c5086e06540de41f18ee2194c02382c50fc907be58a8bff180223cc55c41eb8f5602cc37d88e283c700d454c41758026168433686d305da09fa0a6c14d0a9a151c31a864f281201240f186391532193c037864d054105360f181990c6a0534327806f0c7219346e5817505a5078e0a6864f00de18e432681911b961b540bac15d0542180a0aec4ef0c6605740938ca4829b193c31b86330c72193431a859b029a15940f581e303de0644388812702ea317419441ef809215942c084e52811078e0f186350c6618dc0a681eb0aca193c03786390c9a3174a19819101c6017430141e38c9e01bc31c805d1565053631b8633029a520c327806f0c7218d410993ef1072078c0c880e3101a13bc09386032c020fea0f2c15b05422aca0f1c6370c660534a41864f0c72193431a85a7161e056c3bf862300921c520a6c64f0c6e193431a82130b8e1aac31a864d0c9e078c10985c7029a01242a69408829b18e436a81750299078e0f7864f0c9a18d431b85930c72084c2e381e303ca0bf41938235009d07be327864d0c6a18dc31c82130b8e369401a862283d7119c231845f09d206442c041e58322188a0f1d0cd23c208d48ab41e183a22a620efc8371f2d07561bb813e83a7004c08441cb81360e920e3c03f01420ee20aac4eb290902be057854080cb055409f806504ae00242c992772c1e0e92032c03f014a077c438805d00c9055609f805d24ee0ad41d282c524ee064c0aa80a52886256a0decd1329e633bc67c824119fd05560aa8cf883471ef40d141bb848e37c20dac24904a637920d8c59709b506be88a823d22f105de124823d1f7d05660bb81588353299c3d196192c36174c00e41a5845e395a033c0a100cd05ee7e1822f1f9505e68be91e30d1e47aa00ec01d02ee2bc4382857482b3204c0ac919882ef204c124822f22bd058e24e91ec82b308f488d4139827210720aacd09049233fa09fc155027e000c0ac9277074905660aa961f027d055609f8003120a055454a96231fc905560018905027e588c54f413f800604fc0a5c14b02aa091c11d900282ab319480d414b979e3b1a09fc00303ca04f609e903b2042091c769413d827a094c2c6413da036092c765409d80aa000c04e810f025b1dc426c410f813a1dc4087827d00060af44d8809a82270d9cad384811841043e001809d0ee20e9204ec27d013a1db408792770139043e109809d00060ecc5dc41038eda155204ec09d020504262f484d88207000c53384d9014a26c415e9273001219042d18103067e00d41bd40fb929230e207ac88d108a308206ac3f304f5034e19284ae818704f49a140af815e3da41248f4e815f092c12391ee80d7062c235806b0a1901b6143806d14ce0af426c809b814a026a036c9a91359019602f806304f64ebc141405d80260a82022c32b182e5844167403397be072c6a2818505464c8416f88f7008a00cc29281cb0b0602c45bf856f0629011629281cb0b060a82019cd07006500ee1498291145d00ce08f81cb0a4a15940cf819928f24ff40b9855f05fd00be0ed81df14cd00a649985eb049209048654025879a2c1c01340238f3a560200ac4570851004e00a80130b9e01b442b96230d4e1ae435e81db0c9a034c44282c105761c840fc8b0d0be9005600a801300461b1c01240238052008c009811f0282095412b9275063e1994a57817909f6583cb0883fb0b2626ac1154029802a008c009825504ae00bc17a82c1057e00a425489df004100be0148023002612a44ef82bb05720082014c02304aa095c009829f002a00a40e8803305ea0ae40174033857e00be4978d31033d00a60a481ee8047008c35880250025008e0098023004b1ddc3bd82c51b125872011c7b100261b1c01287ab004649d400a80770052053c5f4811f005e45748aa8fc5229a094c20d8f0f19fa36248b1402f83b608ec11e8f65242201241fc80a3015d00a60128065004602541a78e59047a3a82012c01324ea008c8f5913d047e3d2c6c48ddf23e2475436391dd07f247ac89e823f1e96106c60284c31fae065468b40238f62009401187c30026008c0248d89004a1b0c36381db053e0a1c342802f002a01dc04680a3008a0fe4014814f0a3d00a646896190b5e49d401d8033005100ee93a8ddf2c3216bc46888ef122600cc01d4045863e0acc0e888968077056401d8adb089a30dc1888b92807700ec7d0844d15b212bc638403b80763f4c7b785d912c20f44371403b99fa058c8f34033806647648ef80451fa2473c159803b098646a4089872d10061d6437640338066113468581d1063e) (ReplayFast.packedGroup 6 0x4fc065837f00ea02f4109833f11da1f240c9876f01c24a2a065c0b5019607541b98a84819707544dd4075816a546c4d280030ca601d404583731a064b6205ac0cb01aa02d43b6805d086e180c10981e281c3042c02740d580ba2a12066c4112c51032e02e951a816b01745334099aaa234ec3df408b8ca6066c1b9807481071b6c1588701056e07ea036c2e905de0b1a02dc01314cd00ee1a3803300761e9c041403b8076008c517807b147d00ee984803313d6234c254864d0ca200ec517807b14b62994506892b025e016c25180b514fe249c51b8a810eea156c1c983130dc2201c08382291239016e469807b141a04bc9848a5b09522994537805b146e0e4c36b8a228077234c2bc867110ee004c3ab401d90a645ec0ff90b280030164000806d00b200ec1a98033000200748f780838f6e020a01dc0010d0a016400e8a2f034647ba000c00123d6022c132917d00b2007451d91ef0f6a00ea045c0590046472c02c801d011640ec0e1801e8117073402c406d8f4e47ba02cc06d23de04fc1b891cb038207548d6801d02d227ac001917d06a6016453387a3032a01247ea81531d0258441f991e3036243ec13d81f90d2a50e4050942723b61264ac84059803a01b48f7813f06e2472c0ea91ad000645f400091eb0c7e09c41358fa721f6016410382d72b7620b43f88a1d0116032c04c822a811700048f5806d04e23e9c8f7813f06e2472c001917d06a607548d6826b21f6081c16b95bb10562134005831880db40ec00e8a2f003a28e402e917d051201b400e808b13d606fc4fd408b800247ac6d68daf029e07440c2863b00ba45f401791ef16fe0a2400e800123d61abc339866d23b624740e9877910c61754a9e958e80db00048f591ef0342074403691cb0f1a01748be803b098a022c1688350811700048f5806d239609e47d3826f2276027c02e917d003a47bc517827521f6016414481ed105a1fc4066844b104e20ec0d087a3032a3f540e886af0d52476c8f187691d02283c0b0816b000247ac336826f0f4606547ea8a6704ea007404584fb1b2a0bec4b882bb02c628da045c16d000247ac6d68daf0b820bc438d91a10b6e03fc15491ec80db01748be91ef003a00048f58b7f00da28bc19c8671144501b600091eb0d621aa48be91e30446082c10b806d1d0243ec1f990b480db088c110823b1d01007600e821522fa00048f591ef0d5e01b45bf401d80da08548be91db01de03a40788f491f4e3a0400e80331021007610a917d052600048f5821522fa476c0748fa701e23a0481d827900be00741d8808184e2299a00ed1ad042a45f48ed903b01de3d240ca91ef01d23e9c01780f11d02071c02f806d000247ac6d68daf23960d6404086a923c6088433995ad09e6062c13882770792299c87d82d70bba2004417889b0c1e0aec00e4081832218ec02f80f5076a22742308c3b088200d4095949707de0e8c3c587bf0ed60d6a036c21522fa00bc00091eb02d20a4c036827114ce1e8c050903b038206440ca808123de476c0ea837101e246b48e58e8107e6071cac890fb0ce60b5c0a28bbc810300048f5845d014205a40e091ef2b221abc0ea8e811586086c8d6406d842a45f40b48dad1b5e3e9c07280e11d0240ec7a491ef06e201b404d80d48003022c10a917d0002476c10c865901de03a4078828f07023d247d38e8120760284468805f2c2205c4366884b102a070c437942680030004740821522fa022c0728fa701d63d2410c808121f649d4b0d814311a102060008e81042a45f404580eb1e9203947d380a1043201240f485910102318a045c13b1421000610a917d0432022cb0891e300023e9c0b483f321f647bc0ea8165235905a60e4813f23dd000610a86590432022cb08817923c60d4c021917d027605c47a487a302d247bc8d6813f039209b41f99427239643ec1e483ed0406474c05b85b5000105c602181db014223449bf95992b220d140e083e8811706dc87d817100be085404587a30432010c09d86590b721bfc1e483ed23c605e48e985b50002106446841b7842a022c3d1817122fa04ec6d68daf036e46b413991cb06b22d920b8c21501161e8c10c804322fa04ec6d68daf28b243ec1f995d90bca06dc0a783c907da478c8d691d30b6a570c45d884d040206a4168831a82d3017c1064165843219ec413882f1076226c30491ed058a3f5415d91a105aa0a92045c2150cb20864b08817923c6010c8be813b03d2164c2d785d323da40ec0b28fa7011643ec33d89f9105e15d444d87cf0792570a045c21522fa2dfc10c96110cb21b2c02181e90ba647b409d81db1b5a018c1f995d904020ec47bb816d07ce128458c808b16d615d4038416584d209b43c3414388320a9a09dc21522fa07d409d82051d0104ee10c81f522fa04ec1f990fb0416050a09dc21903ea08248d682c123da053c0b48fd50276277c93a841919fa474a09dc209235a05c410c81f5009205948be813b0cb236b46d7821d23c6082c87d8063103e584a10ec2192c3607d2104c21903ea45f4110814283eb45f410c81f51d0208248d68221047d082610c813b1f4e45f47a480e1041108361d8903a84130b0415f92750b0e386a0fac13b1f4e45f47a480e10432087c1118209235a478c87d85c903d20a2400695e1063a28ba09dc21902763a0410e820d22fa)))) (q (q (ReplayFast.packedGroup 6 0xa2c8bb918b22d602c61aa80fa80e3000cb0f9623002658642e9811f0092586c0ed8033016201dc18f80d3059601c4a238003074e2ba4adb86af0116071c1404071800606a41a582ef15d21abc13f83cd038e022c03840b1ac46587c009809703b623d204bc00305be0d441d3407f8cea008c3ce85cb0ecd01e624286bb0fc501060208bfd130e23d403f4041930e02c402089e11629010603f8be301622c540b9804103862fec0c28079052201fc5ff8ab91462143c24a921f114621fc71f809680830104925810080f301e45d940b1946201fc05880c117f60a8c55c40c182e6030419a85ef17ee338c03f82f717fd0306058817300fe01e43428aab12ee0a8c5fd840f025902c603f8be317fe05cc14d80792c6e2eca051c14d204d01fe0208c0080f301046008003280a01e403f814f03a2028c5ff82f70f3205e2051d40500f22c54a028bfb0a1e1d8451888e70e6e58cc44f8bf70cb205ba03fd40500f201fc05880790ec203240608b3501462962060c0c90ec201e40b98bfb0d0a143c0608a0110920a6c47388a5267e1a14b198b4d25750306064876100f22fec342800b0e6e189c0678bf70966180423e904c81632a2c3b089ed0147031c39b8bf680ff28c45fd849500fe224445588e70752135429884510a3a2fda03fcbfb092a05cc14d87f901ee02c455c8bfb1a8a032403f800b17fd01fe58a8079946205cc14d868516ba12cc05187f32582099c06b9178808301fc0208bfb19462ffc00180790d0a01045fd807f02e600cc0798ab90316187c07c407980822fec0b9807b17f9010600181690d0a1df41cb80c102d20104288817300fe26144c48bf9162a155c913833906761094649875d1ce2227c45089030f02196c32e817f0302060c03c86110e1a04c40cc40c1800605a4342877d072e030c020851102e601fc0c293190332011c083811902e2227c45192d312fa261c5d981010e2e0c841998a3101a203020b8d227243e28da061c1730ada030c5ff416982e615b40618bff17fa004c0874041957201040b9856d018601fc3be84c513c205a419c8bff00061eac0e784f50f9905a64f081730ada030c4a588cd166901060b481730ada030c03f8ab913c2252c59a944b11aa4a746a2832b0aa61bec020845882d32ae40b986850ada030c03f816917f2155c2828bff25ee357c5d9416980061df41cb40f9a8622eca03fc19300fe0a1c07c810f8f56360c538962303d503e60b9817100fd03ce0b881728183127c5fb407f82e601fc0e18bfb037e061455c8511018205a45d940c194622ae45fd893927462fdc060834f08fe03e4abc93ca81472fec5ed893917ed01fe0c984d1000605cc0cd803317f62c540878bf90006064c3be81cf060201fc321817300662fec295814f0a0a155c3ae92f70cb2197c0bb8bb317ee01dc08f811101a6010416780a301e612d20cdc003032605cc0e88b15157214ec5398bb28327000c0b98bff018601ec0e1803302e2062e0b98b1511f62ae20bdc233000105de001817717f600cc55c417782e615b406186fb17fd05ce0018be48187000c3be872501861a143df8bfb02f62c540058179067241240bb811f1a8a4a741a8899f0aa234f427484712a19030e0bd8b150efa05dc262817b17f64d7c005877d1a8a4a740c4818b0abe541c001929d26ee06240c3811f1a8a157c9fe817300260d5c061835103b20aec1d2418b86020c7c0878a29052a2d4a0bdc9e102ed05e63428bfb12ce2fda0bbc7250efa2fec0f7818517f6143c4c38ab9146205dc19b8bb300ee4e8c04680c1024a4ca414789ef17e905de1898b5f2525035e5fb834d0fe60304960865901ae2fec5188ab9089e0a6c46782530d3505c6147829114ad045622981151b4105a618284e082cb0ccc6a6413f8d6a1adc09f4163a2f2397c1e99176808700fc02184d882c30074872821720cd054e559907507b604743f1414589b200245334143a30603ac7a7413fa3ae3a141e991e081f7000c07d848b0a6904b60018bbd092a2d4c14c8bbf06221804394850f168e2a342bb88a3114a0ccc383864710fe4cfc92692170dc21964213877a813b1d2404e410f867214cc1b1410b82a6406c0ca8fc8810f3f249df80ff05764592003ca670f46397c02980c1010e07dc0ca8fc9277e001c160916881eb0b0413582bf0566460488791651f9203fc10740bd821603d400040af815e146439340af817a084c16280af017a49d43b89273088d02f6096909a815f12ec057409da9c61d1c30b872e8117071405e833d044a04ea041d62312090166258805880df091c125800080ab136453389b1057a072a001c055000601bca8d810f1509000e04e800324ee426c037c00300de020c93b842d015a022a041c003010601ba097c12f00023f041198fc8827704ec0d28e66827708f41248e48825f05dc0bd412b836a399a02cc15b00b2042e08588471e89042e129894280b3016407ad193048e3d72001c00301ea015426c40f581ea015408740f5800603860708ae88007015429e8003145a01541c640e18ef634f4516959f0a290356acf8778817b02f411e822f22e1032e7a3824b0ab902f68868249225902d67cd823d1f21020e02a8075816a09f451380cb00ea03540ca82c7059e064405e80bb016a084c32784370ede4a2c4a3860306da020a06ac9b9016a) (ReplayFast.packedGroup 6 0x10f435d8dcb0c06020e01f80698eda5022001c065032a000c1dd963d07f6007621f8771075d000e02e9623002e0074034806d003200fc113800b000610fc1fd8603156613ec089803307bd000e02e9623002e0074034806d0032089c0328191000600cc9ca89a7077e01ec306803a8007588c113800280db002c2b285670226369a034c05d2c4601a4691822d1afd01a6032819100d20fec65884ef0eda038a034c01900ca06540c8843f021e144a00cc06500f2017400c806880d7051c098406980f2002c013803d8bbe011401ac0a1087e012c05f4027832a064421e86bb0afa0484a28401780ca06540c8805d004e35fc6be803500f200f400b953b087e048201ec079003313ac2bd85270a52146c0b78839008a10f435d80c70261005e032807903221b540ee803d001a005c00c83bf19a6100428086bb0afa17343c18925026100f62f9806500f201740c886d503ba0654b09803d00d2070c9d1834912720284035843d0d7612c2035c04502aa10fc02588390b9a01ac09b887280d3002c0b78e870afa56b42ef403d832a044201ad62300ca065441e8d46804f020c113805d2c462acc0328227004e018c9ca81bf02da00fcaec81952c46002c0748035087e02ec29c822d01ba3e2201ac063272a00cc01f95d900ba588c01a83fb0776162c0ad95ad0d4601b41404035a6a2144a013c1dd00ca06540c8800b00f200d423680f1007a011464d8c9d014201a421f804b004d00d6032807900ba588c01a8ab2804f063441c85cd0daa009c27e83bd01f621ca01ac195032210f401a81219072043e3b88872806b10f435d857d0962372c0c8805d1236248c3b684e50a5204c401a816f082e116c43e40798082198c03c8045087a1782032c05d0016406c0328e1705b6020e35d818280cb017403280831531042609887410211041e1ec9176803b00740b090f8818301e40604103a2f245ec1e8917680f304fc03c40f3831208ac2c9892e81931a2c343917a81673a0c8ea83d923c901fe71e90f507b243e203bc0f30f4501ce8bb84dd231d01161ff87e3008100ee53384d70205007e1ec80408017007c0058be31479002e48a801f0e4a01fc51c88f51476002c9138341016628da005c00b144a007c48a803b02ae1d84b19847911f219543bc403b914a4cfc0058a25003e245447a8a3b02d21c9403f8a390ec228cc2448fce8017007c48a88f5147605a400589eb0e4a01fc51c83130a2e1d8438582ab026620944fe804127de28dc91385572736228c478807310fe041c5f088dd03021b842fb87792bc61bbcac5400b807628f40198a39003e0114512834d13fa002c08f819902fe067c0b4871f0a1e2224975831f26ca28ec50885290abe57640b282ac808b05a40198a39007628f415589e113f900ee48a840f003f007c03b8a37024227ac0c28045147a00ec51c8a1103364fbc3818ddf008220242ac80c9146502ce9f7804080ef011451e8169003e27844f583130a12061451f87090076245451c8a11244e155c1c48323114628ec512887f00ee1ccc39a86e12746004c04681252652060440b88d105ce38e200fc045147a28fc01d8169003e27f451c8a110a6617f2022ca3f0076011405984d1146e28944fe94cf147102ce01d8a39008a05a44f0840709a228dc8839227115621841b18287021e060a022c6fb064202cc0a48a11147606c40a080d3023e01120d8c169052e00ec4f5816f061e017480c41498df600ec4f08149030a0c8453c871705f24e8c092932903022344167403b947e06c401989eb007628ec0b481b714e61cac51e41b782d200ec51d803313d606c4512853b052e28420d8c1b1038627f20d8c1b125e227f20d8c169147e328c51e803313d600ec51d8a250522187a010c2c1057e0082048c0492c4607a42c987010012056203fc07f02d2024401d89c881230ccc01d8169147600cc4f58a3d0626145c01186470cea1b843ce923706c61c1c42d885d257221fc99f86590e621a6c2ff846d12f6010203dc52107f5016e367809100f6016a001c00303c905d60018174834b000c2a24099800602620d1c00303c100ce0018032803f000c00f41a180060c220cdc003072d064e001840a8317000c0dc418380062dfa0c0c003109d05e60018d5082ef000c94c41738006167a0b8c00316f90176001805c82df000c0e84169800628ba0a9c00316f504c600187be825b000c197411d8006311a048c0131306172403d80130d9e58643d1407b8006128c09686b50d4253bc01d86cf2622010435c8579095215fc274852508c6154462a8091037a06744688ab3090e303403d8ac900fa0c3408e8e29045a393a096c7b10026536a080c28d07b2005207dc137020903e6329801301ef49d402a40f38322241206bc0cf042610ca064c003019249d406b843900ba136206bc0c924ea035c009961709b20ecc21940d78192194c42840c9a4ea032421f801314ce034605286408193000c21f80c9019e01744d840cf8972049c3e340c9886a084c2aa40c7828e12c2061c15301830ffc0204071823e3684009961f2c46076c03888f5012d01c6001811f2c32174c18f82cb2c36034cb0f9623002604bc01980712c36588c366961f035258642e98159009249d4338867307f22c3c5b9808b01260f2437580c1074e0bbc0d8859709ba45da060c003003e)) (q (ReplayFast.packedGroup 6 0x35f4007803b230500a621e85c30d6e07ca013c007003210f402485cf017e084c01386b70cae05745034027800e0064109843d009202fc2e7800b000635f4503801d8d7601a2003c0190016084c016801d03ee026c003401d8066006402a8213005a00a4b0d80f700ca01048bb800122f616c472f8049004e23440d58277083212940c3917f00720f7401581930bb221b439286e6800f00cc88781d71cbe03dc8bb8031070e006402a8213005a586c032804122f60124013800b005e07dc0ef8053013e001c20c84a507ba00ac43287c101fa064405d8193110205f2003c033221e077c04f8e5f00a6002c0fb81d701ee45dc00c8055042600b4014961b22f62c3c0ca812f006a001c045961901ea164440f81fc800f00640198e5f00a6443c07b917700620154b0d806522f6001c044837d003a03fc1599164806b397c8bb8031070e45ec3ef87e10f82219c043839c8067006402a961b004e002c0018237087602140ef80e5007900b602a800b003235f4067802c805300a402a803300ce49d48bd90e5000200d42c7917680cf0154b0d80188067000401a8055004e002c00c80e503be08dc016d61b000500a600c806b00a9009e00c800b0bbe009c0148195000200cc4c58a6701e209c47e4908b22fe09a401685bb0172439464a95d280670064b0d9275008900a670b80f12035009e01383c90032002c2ef800122f239f4014828b046644dc13891dd04d243dc941882f11360f2cb0d91d8804f00640008041004e08cc0198da71b4a00a40359136806700040138233001600640788c9b193a393c04d8e16804f002c01385df003245e40b18e5f092208d403e80f9158600cc61040278526124c8bc401d821645a200dc2131771006600580270286002c00c801b003a019c21c8027083201fc1af806d015e01e44c8814b137a1db455481ad02de063c0a7935112aa01ec8bb8cfd1f9101ee1478293023901b6236857d2ade03ac765401d8016006c1af87a3015602bc0d3401b80da002c1af807b0f46009c0a18269003a000401380190d82006c10880ca80db002c1af807b0f4602ac32084d9003201b42cd84d301aa1de401b81ad0afa05bc25a852926a25174a2887410c4101b6005835f00f601b43d1407b80160d7c03d80792a3501ee005802700f601fe6be80eb198101ee00580190b9e1a94013835f00fe264403d865701021dc436a8095052603ac0418ecb0f5a518c0d684c502dd02560058f19016e3284644818f28ba2554602408380160a3c14980eb1d9615f40c5408180fe1c9a03dc02700f6006203fc00b0032009c84e807b8d76050a013c35f1cbe37ac01382310002393c03cc63900db02ac115406788721adc35d80668007000c0c1406b814a22cc04d80f2807b00044c5823313be393a001c28b008a00f464d8c9d1d0a000c35d8001131608cc0248e4f014a09a40fb81910c821bd201ec28b008a039401580030d760004122823300d600f44688238807b129c134803d008101ae7d08fa503be3e241ec89df094e0102034c00b23063a1453880e511a23eaa033c4a7090a010201dc43d1b9601a200bc9230ba6005a01cc0c922fe1a4c8f2400380061b1c01c86bb00a900e60018039095215f4255804107aa019a01cc01b000600ec01c843b094e0104033ce1720720f6481a403b8036000c36380390876129c020803b00cb397c083917a8077000c357801b007210ec2538041016601fc21884190d761a1401d80651936327472780a501890196000862d2506209c456803d00ca36ac6d4809a80cb16c4325403da2720f6489a403b80061aec0bd40398036012400186bb00021abc363868513be00e41e48035007615c4872403b807645ec8bf85b1119500ee119800b01ca50e47c9403980820f54256807f0166112c3168039006b397c1198e4e8037000c35d86c7000200d4020802700161b1c35d800101960f6401d80eb00363d0a01dc01b22ed00d600080cb0b621a141e4800b003a177430588b50f9622a4013ce5f049637aa00ece3d21ca03ac77b401ba4ea1362009d6170aa9000e00980450016177c00c804b0142000c09a81db0baa1b3400d83d528ba146c2018cd309fa0efc0c3811b020a244436d89da803703e402240038026002c2ef80190006020436640198032108444540199cbe39f40778dea802f04c43b087788007019400186b5002e170c0c8805d003235f417e401980061ad40c1401780ba002c2b585650ad235fc6e5816f098a0a64036400380ba588c00580030aca159c6918d7f1b56085c0c1828f0d7605c40a9847f1b4d000e00180650322017400b80190036007401381831afa0b92013c05d2c46488c89b910f227241e410b8368803b10f4911804f0105006e00c801700ca01e400d843d004e12c427585290a4e01ac0b7401b80ba00f4005401980ca065402e800b01b215ec2be801b00f2177c0aa8e870032019a00dc033272a02541df807b2c7a007200bc0170d76017400580c1006a177a00bc065032a588c00b816b1a8d006627784b910720fea00bc03f134e541a001c06503220174b118227003200fc00184e509ce15ec0b68811272a269c04a816f0036149c1fa846b2a0e05dc03a925b0075000e00c805d002e089c001937f1336006400180950066198c020805d08e2060c081400380320174b1182270006) (q (ReplayFast.packedGroup 6 0x343b6876b0f4602ac0d3400d802e0064011800d10ae0672011c05d015e1de2006cb67001a55f200fc0170032007c0088019002e008c0ce885701a9008e3b68850803b076c3b0801900ba005c008879d015e1de42e7864f0f061e642b4800b00464c640df81850302035c02681290ffa04340668aa9133206cc00e852c80471d8400c805d002e00443ce80af0ef215a401d801900ba00443ce802503ce006400b805d00221e740128d45001202bc985814f00061d843bc864f0832002c00f807d002a26f40c7895519fa01ec18b401f8aa249d4221401780320044004800b00ba005c2e7909d0cae51344c8810d0c6e1b5401187990f3a007c01381b3290602a426f81ad02de037429480691015009e00b801900ba002484e8991021a173c32b86d50022008c3ce8799003e01a40c280250a52539448d402582de052a011c01700320174004909d0022008c013801700320174004909d132204342e786570daa06240c38069004618dc008877129a251340ed84b1026212d40128923009a02740c0802d00ad009e2be814a80470064005805d002e002484e8991021a173c32b86d509be00443b88069031e32244aa807b180a02dc78f848d1835005e00c80090006002c02e87a3007a005c05582710c82008c01380bd01da03c47918f250d1203540c2826d02f23c6a013c01900ba0044013857d0279009e011801900ba1e8c00b80ab0c821de400880090df604c2011c01900ba1e8c00b80ab0c821de413880090046016406d883324e613fc27d8463096a04f4162816f0582495200bc01900220024005805d036625e42be80270b92175400b4027803201740048011001606cc4bc857d00b200ac2a88c610d02009a015c019001601740d98009002225e42be80590ace057c3d180270ec249cc2aa40278032002c02e81b3001200444bc857d096a076c098806b00d2248a00cc05d004e277c26f805d0016000c01389df11a20024051813b0056270c02480bf014e076c587871500d200442be8c61082e04c449185c9003100ae015803501ce02d2013d6230426587c02480110006002c02e89c30276009c3b580770dea238400e8041005600d41e98072805709240788d76804f587c02e80030276002400581590ef21d84013822f049203c46bb8905033610ec0ca807b2296130c09740278ef21d8402e961f02b201240088009004e0104a6e92752a7a01cc25281310e4a497c37582bf025d009e3bc876100120f24013819b0f8d009eb0f805d000604ec03983d92c360cf2008c011145a0044005805d13ba02ac269401180ba0044393401f80de014a008d62300210076a6e83fe80230174574400980ba007400f80110eee1d940048ae8802300ac02e801d005e007c0248027161e1c5405f80a713be270c10985550ed6586c00887b10f5601c402382bf025a51b4046816e808f06a40458b72804f00ac00f961f0056007c02e801d000604ec01380458ef200e63708090806703e4034402b80ba007402a402780ba586c19e854f24ea0f3c0158040803f007402e87a309b20c1c00e805d000600f400f80f900721324447804107b2011a00fc01d00ba000c01e84d900d200e43d19273006e1ec43d5802f00160084529801f0d82011c1ec8041004e06040b7804d031e046444981a0804f047c33e401f800600f43d184d9017a06cc02280f101da09b40208f1b25ae02c200ec05d0ca6009c109801d14e21ad435d80332a36007c0039517097500ce02e95e30cc6001200ec64d0ca2194c3d88033121e007444288d30c9a194493b81748067194c9a68651032e24d402087b1004e000c005805d2a3600cc02787750c8202ac49d86b71fc20f6403c80df1bc9013e02e81f1004f016c329805d00da1ec435d804f00d2007e001800b07fe009c1478247034a007a027c06d0d761db4109805b0ca6000c02e804913be2544034804f045e009a036d62310ae084c02e84bb0e4d016e328805d0d6a588c37b8726804f0ffc020805b00da009c731406d87a20f6c730405b87fe01b4020400587fe0104001800500b601fc1e98e65048238ba03fc975231900161ff80410006001403f83db12ba009a03fc3a1000500161e883d9000901f62e684390cad01e60018241048e3782019c07900660cb478e40799e8642bc121917680df000c02083d5213a0402036d1911cca0f4c8c6406b82e604c430b886280d3517416c84b680cf01744824065969e180c90c876d1509016e86482412321014e2e7909d0cae271c09c403b8c72235c0b7811f097500e601c803b00de45da023c55d00de0cc47a34045800600ec1e9803d825606d40dd403b807201bc129918e80733c747ab82491e85007e7aa8def1eb60ffc00f4035835e35da019c247049a423a016c52b02460442015c3d900e608bc124914a80530c7c1b74027a3160f648c840198bc6218c3bc87770e82105c2be8130800f501c09493510301000e02e8019000e04d40018045000e170c00580270056001c00c8033005a35fc6be8029203500ce0038019193632740148e16805b03c416d8da71b4a00a60c882fc804f002c00386b5230647840788e84803b0284254805b11a62c3c06e40038016001c00c843d004e00a40019177003a0064003802922f6422c72f8151087a053432b85cb230200b405f804711d23f22016c0070032) (ReplayFast.packedGroup 5 0x1402e80010f46000c00380090ef2269c3204009800a017400084d90006010cb1240078002001402e84d9006e000c02181672c3a58943bc4001800e000c02e8005008600bc10980090f56236c3d680010bd226c453381090ed61d0c39c922300c20dd477a83ab11c224040498459022d0006004800511b6017401780032c221bec3bc80d10002034c08a80968003001400486fb0ef2034400188170832000cb08800700121eac392800500ba00040058195025e1bec0ac85b324ea060c03984c310520e7a005c00500cd002602e800500aa587c00380090f361ec4002805d001a1dac00780110016001402e800300862784047400b812e00a4005401180ba0014006800914ce0ae4008800500ba299c00387b11a8601c40b7401180ba000c0028a67001e0ae40218da1011d003e003800d0012001402e8a670066000c587806300be1bcca9e400d800a01740228a66801705bc4824009800a017453380090ec20112004c00500ba299c00482c1056649d40c182bf02b201cc09784e3001900260038131000a0174533800b030600246138905032a15f401a84930072001402e812f14ce0564375927500e500368b3910b047a4592004c00500ba06a2000c33d000245ec1199138800f0174070800580ba001400386390456003c004957d213500260038639045602b4007927300ba00143b6957d0766004a003c00500ba546c2e7960f0005001693b80052c4601d2002c003007e02fc02e962300c9000e02e80090006001c0068011002a005c0f985c30b9a00142be84df000e49dc00a4017802a001c001927700e90056001805d00a90046001805d14e10036003800300ba00345168a84801b000c02e800d0eca1db40a2400d800e000c004805d00aa49dc00680750b8607ca006c0070006002402e9277169e01d430194090096030c49184710962246c09885290dde068a003c05d00061364a8d961707662ee43b68a708007006400b800d081a000c22284470932001c3e34003801a159c00c800310ae12ea001c017001a10342b380110eda251c00c81db0016017400181b3088601441e64003801a00443b6801700ba0064086869d030a000c14687710c9e191c00e8009001611b424d849900fa04c40128041013200543218d4507b20f5c149818f0aee255460c400d803a005c20c801900220024001800b00ba007c00689790afa02bc09884b30e4a0f2409380210c9e1db403e842f0036264414689bd002a155401885bd031e0e6c4aa88288043149c02e87a30ef2069c3b2942b0042003ca6e85d506b5003600c801100ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34292 : (runProg 6 (evenMask 217) (s34292,get4 s34292 0) p34292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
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
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h29 h64 h72 h78 h84 h87 h90 h93 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u94 := (R u126 (R u90 (R u78 Z1564 78) 90) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s34292 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3418,(R Z7316 u16 16),(R u1 Z3 1)⟩,⟨Z991,(R Z4775 u72 72),(R Z7807 u64 64),Z991⟩,⟨Z1887,(R (R Z5724 u29 29) u93 93),Z1887,Z1887⟩,⟨Z2646,(R Z6739 u94 94),Z2646,Z2646⟩⟩,⟨⟨Z161,Z3674,Z7419,Z161⟩,⟨(R u87 Z1198 87),(R Z4902 u72 72),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2059,Z5843,Z2059,Z2059⟩,⟨(R u87 Z2833 87),(R Z6852 u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u65 Z434 65),Z3884,Z7552,(R u65 Z434 65)⟩,⟨Z1413,(R Z5207 u84 84),Z1413,Z1413⟩,⟨(R u107 Z2241 107),(R (R Z6260 u16 16) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R u90 Z2990 90) 126),Z6961,(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4514 u29 29) u93 93),(R Z7658 u94 94),(R u45 Z631 45)⟩,⟨(R Z1675 u94 94),(R Z5379 u84 84),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R Z2483 u110 110),Z6462,(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨(R Z3234 u64 64),(R (R Z7067 u16 16) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3495,(R Z7339 u16 16),(R u65 Z29 65)⟩,⟨Z1007,(R (R Z4796 u72 72) u84 84),Z1007,Z1007⟩,⟨Z1962,(R (R Z5743 u29 29) u93 93),Z1962,Z1962⟩,⟨(R Z2676 u84 84),Z6779,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u65 Z221 65),Z3759,(R Z7444 u94 94),(R u65 Z221 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),(R Z4947 u84 84),(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨Z2081,Z6005,Z2081,Z2081⟩,⟨Z2867,Z6878,Z2867,Z2867⟩⟩,⟨⟨(R u78 Z498 78),(R Z4020 u72 72),Z7583,(R u78 Z498 78)⟩,⟨(R u90 Z1443 90),Z5268,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2273 107),(R Z6314 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3045 107),Z6977,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z724,(R (R Z4536 u29 29) u93 93),(R Z7701 u94 94),Z724⟩,⟨Z1768,(R Z5400 u84 84),Z1768,Z1768⟩,⟨(R u113 Z2514 113),(R Z6572 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3295,(R Z7138 u94 94),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R (R (R Z7369 u16 16) u64 64) u94 94),(R u65 Z63 65)⟩,⟨(R u22 Z1106 22),(R Z4859 u72 72),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R Z1990 u110 110),Z5770,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u113 Z2725 113),Z6801,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z300,Z3811,(R Z7467 u64 64),Z300⟩,⟨(R u90 Z1348 90),(R (R Z5007 u29 29) u93 93),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2155,(R Z6066 u94 94),Z2155,Z2155⟩,⟨Z2883,(R Z6917 u16 16),Z2883,Z2883⟩⟩,⟨⟨(R u107 Z548 107),Z4088,(R (R Z7604 u64 64) u94 94),(R u107 Z548 107)⟩,⟨Z1604,Z5293,Z1604,Z1604⟩,⟨(R u45 Z2311 45),(R Z6366 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3089,(R Z7001 u94 94),Z3089,Z3089⟩⟩,⟨⟨(R u78 Z806 78),Z4568,(R Z7758 u64 64),(R u78 Z806 78)⟩,⟨(R u107 Z1827 107),(R (R Z5662 u29 29) u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2532 49),Z6620,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3317,(R Z7218 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,Z7398,(R u65 Z116 65)⟩,⟨(R u87 Z1181 87),(R Z4879 u72 72),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2038,Z5801,Z2038,Z2038⟩,⟨(R Z2810 u23 23),Z6822,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z356,Z3848,Z7497,Z356⟩,⟨Z1383,Z5042,Z1383,Z1383⟩,⟨(R u43 Z2224 43),Z6156,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2946,(R Z6937 u94 94),Z2946,Z2946⟩⟩,⟨⟨Z596,(R (R (R Z4271 u29 29) u84 84) u93 93),(R Z7629 u64 64),Z596⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5360 u84 84),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6422,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7027,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4696,(R (R Z7786 u64 64) u94 94),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1862,Z5701,Z1862,Z1862⟩,⟨(R u49 Z2591 49),Z6716,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3352,(R Z7296 u16 16),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3434,(R (R Z7323 u16 16) u94 94),(R u1 Z16 1)⟩,⟨Z995,(R Z4780 u72 72),Z7818,Z995⟩,⟨(R u45 Z1892 45),(R (R Z5728 u29 29) u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2650,Z6746,Z2650,Z2650⟩⟩,⟨⟨Z165,Z3682,Z7424,Z165⟩,⟨(R u22 Z1212 22),Z4927,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2063,Z5854,Z2063,Z2063⟩,⟨Z2843,Z6859,Z2843,Z2843⟩⟩,⟨⟨Z463,(R Z3974 u72 72),(R Z7563 u64 64),Z463⟩,⟨Z1421,Z5251,Z1421,Z1421⟩,⟨(R u43 Z2245 43),(R Z6278 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3005 43),Z6965,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4519 u29 29) u93 93),(R Z7666 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5384 u84 84),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2490 49),Z6476,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3238,(R Z7073 u94 94),Z3238,Z3238⟩⟩⟩,⟨⟨⟨Z35,Z3501,(R (R Z7353 u16 16) u94 94),Z35⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z4840 u72 72),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z1967,(R (R Z5749 u29 29) u93 93),Z1967,Z1967⟩,⟨(R Z2680 u84 84),(R Z6784 u94 94),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u65 Z231 65),Z3763,Z7449,(R u65 Z231 65)⟩,⟨(R Z1278 u26 26),Z4992,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2089,Z6012,Z2089,Z2089⟩,⟨Z2871,Z6886,Z2871,Z2871⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4040 u72 72),Z7591,(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1452 90),Z5272,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2277 107),Z6326,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3056,(R Z6981 u64 64),Z3056,Z3056⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4540 u29 29) u93 93),(R Z7735 u94 94),(R Z749 u16 16)⟩,⟨Z1772,(R Z5409 u84 84),Z1772,Z1772⟩,⟨(R u113 Z2518 113),(R Z6582 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3299,(R Z7143 u94 94),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3581,(R (R Z7376 u16 16) u64 64),(R u65 Z67 65)⟩,⟨(R u22 Z1110 22),(R Z4863 u72 72),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R Z1995 u110 110),Z5776,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨(R u22 Z2750 22),Z6806,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z315,Z3821,Z7474,Z315⟩,⟨(R (R u90 Z1355 90) u94 94),Z5013,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2178,(R Z6098 u64 64),Z2178,Z2178⟩,⟨Z2887,(R Z6922 u16 16),Z2887,Z2887⟩⟩,⟨⟨(R u107 Z557 107),Z4216,Z7612,(R u107 Z557 107)⟩,⟨(R u87 Z1615 87),Z5303,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2322 109),Z6386,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3096,(R Z7005 u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u78 Z815 78),Z4602,(R Z7771 u94 94),(R u78 Z815 78)⟩,⟨Z1837,Z5671,Z1837,Z1837⟩,⟨(R u113 Z2552 113),Z6658,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3321,(R Z7229 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,Z7405,(R u65 Z126 65)⟩,⟨(R u87 Z1186 87),(R Z4884 u72 72),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2047,Z5811,Z2047,Z2047⟩,⟨Z2818,(R Z6828 u64 64),Z2818,Z2818⟩⟩,⟨⟨Z363,Z3859,Z7508,Z363⟩,⟨Z1391,Z5048,Z1391,Z1391⟩,⟨(R u107 Z2228 107),Z6182,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2970 u26 26),Z6941,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z605,(R Z4286 u84 84),(R Z7643 u94 94),Z605⟩,⟨Z1657,(R (R (R Z5365 u29 29) u84 84) u93 93),Z1657,Z1657⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6432,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3145 109),(R Z7033 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z4734 u72 72),(R (R Z7790 u64 64) u94 94),(R (R Z932 u84 84) u86 86)⟩,⟨Z1873,(R (R Z5710 u29 29) u93 93),Z1873,Z1873⟩,⟨(R u113 Z2605 113),Z6721,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3372,(R Z7300 u16 16),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,(R Z7327 u16 16),(R u65 Z21 65)⟩,⟨Z999,(R (R (R (R Z4788 u29 29) u72 72) u84 84) u93 93),Z7837,Z999⟩,⟨(R u109 Z1925 109),(R (R Z5733 u29 29) u93 93),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2654,(R Z6764 u16 16),Z2654,Z2654⟩⟩,⟨⟨(R Z189 u72 72),Z3688,Z7428,(R Z189 u72 72)⟩,⟨(R u22 Z1216 22),Z4932,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2067,Z5863,Z2067,Z2067⟩,⟨Z2852,Z6869,Z2852,Z2852⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4004 u72 72),Z7570,(R (R Z484 u14 14) u26 26)⟩,⟨Z1431,Z5257,Z1431,Z1431⟩,⟨(R u43 Z2249 43),(R (R Z6292 u16 16) u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3028 107),Z6969,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4526 u29 29) u93 93),Z7673,(R u78 Z699 78)⟩,⟨Z1731,(R Z5389 u84 84),Z1731,Z1731⟩,⟨(R u113 Z2506 113),Z6518,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3260,Z7095,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3519,(R (R Z7361 u16 16) u64 64),(R u1 Z39 1)⟩,⟨(R u22 Z1098 22),(R (R (R Z4850 u29 29) u72 72) u93 93),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1973,Z5755,Z1973,Z1973⟩,⟨(R u49 Z2694 49),Z6789,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z247,Z3773,(R Z7455 u94 94),Z247⟩,⟨(R Z1306 u93 93),Z4997,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R Z2099 u72 72),Z6032,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2875,Z6895,Z2875,Z2875⟩⟩,⟨⟨(R u43 Z521 43),(R Z4060 u84 84),(R Z7596 u64 64),(R u43 Z521 43)⟩,⟨(R (R (R (R Z1542 u14 14) u26 26) u29 29) u62 62),Z5280,(R (R (R (R Z1542 u14 14) u26 26) u29 29) u62 62),(R (R (R (R Z1542 u14 14) u26 26) u29 29) u62 62)⟩,⟨(R u45 Z2299 45),Z6336,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3074 u64 64),(R Z6992 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z755,(R (R Z4544 u29 29) u93 93),(R Z7739 u94 94),Z755⟩,⟨Z1781,(R (R Z5653 u29 29) u93 93),Z1781,Z1781⟩,⟨(R u49 Z2523 49),(R Z6592 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u126 Z3304 126),Z7159,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3601,(R (R Z7387 u16 16) u64 64),(R u65 Z71 65)⟩,⟨(R u22 Z1114 22),(R Z4869 u72 72),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2018,Z5787,Z2018,Z2018⟩,⟨(R u126 Z2771 126),Z6810,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z341,Z3828,Z7480,Z341⟩,⟨Z1360,Z5023,Z1360,Z1360⟩,⟨(R Z2204 u110 110),Z6118,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2891,(R Z6927 u16 16),Z2891,Z2891⟩⟩,⟨⟨Z573,Z4234,Z7618,Z573⟩,⟨(R Z1621 u93 93),Z5311,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 Z2326 109),Z6404,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3100,Z7012,Z3100,Z3100⟩⟩,⟨⟨(R Z828 u72 72),Z4620,(R Z7777 u94 94),(R Z828 u72 72)⟩,⟨Z1849,Z5683,Z1849,Z1849⟩,⟨(R u113 Z2556 113),(R Z6688 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3325,(R Z7259 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z139,Z3642,(R Z7410 u64 64),Z139⟩,⟨(R u87 Z1190 87),(R Z4890 u72 72),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2051,Z5820,Z2051,Z2051⟩,⟨(R u87 Z2822 87),Z6842,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z372,Z3863,(R Z7530 u64 64),Z372⟩,⟨Z1398,(R Z5198 u84 84),Z1398,Z1398⟩,⟨(R u107 Z2233 107),(R Z6236 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u90 Z2976 90),Z6946,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z611,(R Z4304 u84 84),Z7648,Z611⟩,⟨Z1661,(R (R (R Z5369 u29 29) u84 84) u93 93),Z1661,Z1661⟩,⟨(R Z2457 u16 16),Z6440,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u126 Z3195 126),(R Z7053 u16 16),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z959 u23 23),(R Z4744 u72 72),(R Z7794 u94 94),(R Z959 u23 23)⟩,⟨Z1879,(R (R Z5714 u29 29) u93 93),Z1879,Z1879⟩,⟨(R u113 Z2616 113),Z6727,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3388,(R Z7304 u16 16),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,(R Z7333 u16 16),(R u65 Z25 65)⟩,⟨Z1003,(R (R Z4792 u72 72) u84 84),Z1003,Z1003⟩,⟨Z1943,(R (R Z5738 u29 29) u93 93),Z1943,Z1943⟩,⟨Z2665,(R Z6772 u16 16),Z2665,Z2665⟩⟩,⟨⟨Z194,Z3716,(R Z7433 u64 64),Z194⟩,⟨Z1220,(R Z4942 u84 84),Z1220,Z1220⟩,⟨Z2076,Z5980,Z2076,Z2076⟩,⟨Z2863,(R Z6873 u64 64),Z2863,Z2863⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R (R Z4008 u29 29) u72 72) u93 93),Z7574,(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1435 u26 26),(R (R Z5263 u29 29) u93 93),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2269 107),Z6302,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3037 107),(R Z6973 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R (R Z4532 u29 29) u93 93),Z7683,(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1749,(R Z5394 u84 84),Z1749,Z1749⟩,⟨(R u113 Z2510 113),Z6556,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u126 Z3291 126),Z7112,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3553,(R (R Z7365 u16 16) u94 94),(R u1 Z43 1)⟩,⟨(R u22 Z1102 22),(R (R (R Z4854 u29 29) u72 72) u93 93),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1981,Z5763,Z1981,Z1981⟩,⟨(R u113 Z2714 113),Z6794,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3795,(R Z7459 u94 94),(R Z269 u14 14)⟩,⟨(R u90 Z1341 90),(R (R Z5003 u29 29) u93 93),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6050,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2879,Z6905,Z2879,Z2879⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4078 u29 29) u93 93),(R Z7600 u94 94),(R u43 Z531 43)⟩,⟨Z1582,Z5285,Z1582,Z1582⟩,⟨(R u45 Z2307 45),Z6350,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3079,Z6996,Z3079,Z3079⟩⟩,⟨⟨Z774,Z4560,Z7744,Z774⟩,⟨Z1807,(R (R Z5657 u29 29) u93 93),Z1807,Z1807⟩,⟨(R u49 Z2528 49),Z6608,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3308,(R (R Z7179 u16 16) u94 94),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,(R Z7393 u16 16),(R u1 Z100 1)⟩,⟨(R u87 Z1177 87),(R Z4873 u72 72),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2025,Z5792,Z2025,Z2025⟩,⟨Z2787,Z6815,Z2787,Z2787⟩⟩,⟨⟨(R u87 Z345 87),Z3842,(R Z7487 u64 64),(R u87 Z345 87)⟩,⟨Z1366,Z5029,Z1366,Z1366⟩,⟨(R u43 Z2214 43),(R Z6134 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u49 Z2902 49),Z6933,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4266 u84 84),Z7623,(R Z588 u16 16)⟩,⟨Z1630,(R Z5356 u84 84),Z1630,Z1630⟩,⟨(R u45 Z2331 45),(R Z6414 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3104,(R Z7021 u64 64),Z3104,Z3104⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4676,(R Z7782 u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1853,Z5693,Z1853,Z1853⟩,⟨(R u49 Z2576 49),(R Z6708 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3333,(R (R Z7264 u64 64) u94 94),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z156,Z3654,(R Z7414 u94 94),Z156⟩,⟨(R u87 Z1194 87),(R Z4895 u72 72),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2055,Z5834,Z2055,Z2055⟩,⟨(R u87 Z2829 87),(R Z6848 u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z378 u16 16),Z3875,(R Z7534 u94 94),(R Z378 u16 16)⟩,⟨Z1409,(R Z5202 u84 84),Z1409,Z1409⟩,⟨(R u107 Z2237 107),(R Z6246 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z2984 126),Z6955,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z615,Z4485,(R Z7654 u94 94),Z615⟩,⟨Z1671,(R Z5374 u84 84),Z1671,Z1671⟩,⟨Z2479,Z6454,Z2479,Z2479⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7058 u16 16),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u87 Z980 87),(R Z4748 u72 72),Z7798,(R u87 Z980 87)⟩,⟨Z1883,(R (R Z5719 u29 29) u93 93),Z1883,Z1883⟩,⟨Z2633,Z6733,Z2633,Z2633⟩,⟨Z3399,(R Z7309 u16 16),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3420,(R Z7320 u16 16),(R u1 Z5 1)⟩,⟨Z992,(R Z4776 u72 72),Z7812,Z992⟩,⟨Z1888,(R (R Z5725 u29 29) u93 93),Z1888,Z1888⟩,⟨Z2647,Z6741,Z2647,Z2647⟩⟩,⟨⟨Z162,Z3675,Z7420,Z162⟩,⟨(R u87 Z1199 87),(R Z4921 u84 84),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2060,Z5844,Z2060,Z2060⟩,⟨Z2834,(R Z6853 u94 94),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z440 65),Z3885,Z7553,(R u65 Z440 65)⟩,⟨Z1418,(R (R Z5247 u29 29) u93 93),Z1418,Z1418⟩,⟨Z2242,(R Z6264 u16 16),Z2242,Z2242⟩,⟨(R u126 (R u90 Z2991 90) 126),(R Z6962 u94 94),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4516 u29 29) u93 93),(R (R Z7659 u64 64) u94 94),(R u45 Z633 45)⟩,⟨Z1676,(R Z5381 u84 84),Z1676,Z1676⟩,⟨(R Z2484 u110 110),Z6464,(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨(R Z3235 u64 64),Z7068,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3496,(R (R Z7342 u16 16) u64 64),(R u65 Z30 65)⟩,⟨Z1008,(R (R Z4798 u72 72) u84 84),Z1008,Z1008⟩,⟨Z1964,(R (R Z5744 u29 29) u93 93),Z1964,Z1964⟩,⟨(R Z2677 u84 84),Z6780,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z225 65),Z3760,Z7445,(R u65 Z225 65)⟩,⟨Z1254,(R Z4949 u84 84),Z1254,Z1254⟩,⟨Z2083,Z6006,Z2083,Z2083⟩,⟨Z2868,(R Z6880 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u90 Z499 90),(R Z4026 u72 72),Z7584,(R u90 Z499 90)⟩,⟨Z1446,Z5269,Z1446,Z1446⟩,⟨(R u107 Z2274 107),(R Z6316 u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3047,Z6978,Z3047,Z3047⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4537 u29 29) u93 93),(R (R Z7704 u64 64) u94 94),(R Z746 u16 16)⟩,⟨Z1769,(R Z5403 u84 84),Z1769,Z1769⟩,⟨(R u113 Z2515 113),(R Z6574 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3296,(R Z7139 u94 94),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3574,(R Z7370 u16 16),(R u65 Z64 65)⟩,⟨(R u22 Z1107 22),(R Z4860 u72 72),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R Z1991 u110 110),Z5771,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u113 Z2726 113),Z6802,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z302,Z3816,Z7468,Z302⟩,⟨(R u90 Z1349 90),(R (R Z5008 u29 29) u93 93),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2175,(R Z6068 u94 94),Z2175,Z2175⟩,⟨Z2884,(R Z6918 u16 16),Z2884,Z2884⟩⟩,⟨⟨(R u107 Z551 107),Z4108,Z7607,(R u107 Z551 107)⟩,⟨Z1605,Z5297,Z1605,Z1605⟩,⟨(R u109 Z2319 109),(R Z6368 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3090,(R Z7002 u94 94),Z3090,Z3090⟩⟩,⟨⟨(R u78 Z807 78),Z4576,Z7759,(R u78 Z807 78)⟩,⟨(R u107 Z1828 107),Z5664,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2549 113),(R Z6626 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3318,Z7223,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,Z7399,(R u65 Z117 65)⟩,⟨(R u87 Z1182 87),(R Z4880 u72 72),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2043,Z5802,Z2043,Z2043⟩,⟨(R Z2813 u23 23),Z6823,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z357,Z3849,Z7502,Z357⟩,⟨Z1384,Z5043,Z1384,Z1384⟩,⟨(R u43 Z2225 43),Z6160,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2949,Z6938,Z2949,Z2949⟩⟩,⟨⟨Z597,(R (R (R Z4272 u29 29) u84 84) u93 93),Z7630,Z597⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5362 u84 84),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6426,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7030 u64 64),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z883,Z4700,(R Z7787 u94 94),Z883⟩,⟨Z1863,Z5704,Z1863,Z1863⟩,⟨(R u113 Z2602 113),Z6718,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3353,(R Z7297 u16 16),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3436,(R Z7324 u16 16),(R u1 Z18 1)⟩,⟨Z996,(R Z4781 u72 72),Z7819,Z996⟩,⟨(R u45 Z1898 45),(R (R Z5729 u29 29) u93 93),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2651,(R Z6747 u64 64),Z2651,Z2651⟩⟩,⟨⟨Z176,Z3683,(R Z7425 u94 94),Z176⟩,⟨(R u22 Z1213 22),Z4928,(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2064,Z5856,Z2064,Z2064⟩,⟨Z2844,(R Z6862 u64 64),Z2844,Z2844⟩⟩,⟨⟨Z474,(R (R Z3986 u72 72) u84 84),Z7567,Z474⟩,⟨Z1422,Z5252,Z1422,Z1422⟩,⟨(R u43 Z2246 43),(R Z6280 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3009 43),Z6966,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4520 u29 29) u93 93),Z7667,(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5385 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2495 49),Z6478,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3239,Z7077,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3503,(R Z7354 u16 16),(R u1 Z36 1)⟩,⟨(R (R Z1093 u86 86) u93 93),(R Z4843 u72 72),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z1968,(R (R Z5751 u29 29) u93 93),Z1968,Z1968⟩,⟨Z2681,Z6786,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z232 65),Z3764,(R Z7452 u64 64),(R u65 Z232 65)⟩,⟨(R (R Z1279 u26 26) u29 29),Z4993,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨Z2092,Z6014,Z2092,Z2092⟩,⟨Z2872,Z6889,Z2872,Z2872⟩⟩,⟨⟨(R u90 Z505 90),(R Z4046 u72 72),Z7592,(R u90 Z505 90)⟩,⟨(R u90 Z1455 90),Z5273,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2278 107),Z6328,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3061,(R Z6983 u94 94),Z3061,Z3061⟩⟩,⟨⟨Z750,(R (R Z4541 u29 29) u93 93),(R Z7736 u94 94),Z750⟩,⟨Z1778,(R Z5412 u84 84),Z1778,Z1778⟩,⟨(R u113 Z2520 113),(R Z6584 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u126 Z3301 126),(R (R Z7144 u64 64) u94 94),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3582,(R Z7379 u16 16),(R u65 Z68 65)⟩,⟨(R u22 Z1111 22),(R Z4864 u72 72),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1996,Z5779,Z1996,Z1996⟩,⟨(R Z2755 u62 62),Z6807,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R Z321 u23 23),Z3823,Z7475,(R Z321 u23 23)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5016,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2201,(R Z6100 u64 64),Z2201,Z2201⟩,⟨Z2888,(R (R Z6923 u16 16) u94 94),Z2888,Z2888⟩⟩,⟨⟨(R u107 Z558 107),Z4218,Z7614,(R u107 Z558 107)⟩,⟨(R u87 Z1616 87),Z5304,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2323 109),(R Z6398 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3097,(R Z7006 u94 94),Z3097,Z3097⟩⟩,⟨⟨(R u78 Z816 78),Z4604,(R Z7772 u94 94),(R u78 Z816 78)⟩,⟨Z1840,Z5674,Z1840,Z1840⟩,⟨(R u113 Z2553 113),(R Z6672 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3322,Z7234,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,Z7406,(R u65 Z127 65)⟩,⟨(R u87 Z1187 87),(R Z4885 u72 72),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2048,Z5813,Z2048,Z2048⟩,⟨Z2819,Z6833,Z2819,Z2819⟩⟩,⟨⟨Z365,Z3860,(R Z7522 u94 94),Z365⟩,⟨Z1394,Z5051,Z1394,Z1394⟩,⟨(R u107 Z2229 107),(R Z6198 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2971 u26 26) u62 62),Z6942,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z608,(R Z4298 u84 84),Z7645,Z608⟩,⟨Z1658,(R (R (R Z5366 u29 29) u84 84) u93 93),Z1658,Z1658⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6434,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u126 Z3185 126),(R Z7035 u64 64),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z936,(R (R (R Z4740 u29 29) u72 72) u93 93),(R Z7791 u94 94),Z936⟩,⟨Z1875,(R (R Z5711 u29 29) u93 93),Z1875,Z1875⟩,⟨(R u113 Z2612 113),(R Z6722 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3373,(R Z7301 u16 16),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,(R Z7328 u16 16),(R u65 Z22 65)⟩,⟨Z1000,(R (R Z4789 u72 72) u84 84),(R Z7839 u64 64),Z1000⟩,⟨(R u109 Z1930 109),(R (R Z5734 u29 29) u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2659,(R Z6766 u16 16),Z2659,Z2659⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3691,Z7429,(R (R Z190 u72 72) u84 84)⟩,⟨(R u22 Z1217 22),Z4936,(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2068,Z5972,Z2068,Z2068⟩,⟨Z2853,Z6870,Z2853,Z2853⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R (R Z4005 u29 29) u72 72) u93 93),Z7571,(R (R Z485 u14 14) u26 26)⟩,⟨Z1432,(R (R Z5258 u29 29) u93 93),Z1432,Z1432⟩,⟨(R u43 Z2250 43),Z6296,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3031 107),(R Z6970 u64 64),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4528 u29 29) u93 93),Z7674,(R u78 Z702 78)⟩,⟨Z1742,(R Z5390 u84 84),Z1742,Z1742⟩,⟨(R u113 Z2507 113),(R Z6536 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3261,(R Z7098 u94 94),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3521,(R (R Z7362 u16 16) u94 94),(R u1 Z40 1)⟩,⟨(R u22 Z1099 22),(R (R (R Z4851 u29 29) u72 72) u93 93),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1975,Z5756,Z1975,Z1975⟩,⟨(R u113 Z2708 113),Z6790,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z251,Z3774,(R Z7456 u94 94),Z251⟩,⟨(R u90 Z1335 90),Z4999,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2100 u72 72),(R Z6040 u16 16),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2876,Z6897,Z2876,Z2876⟩⟩,⟨⟨(R u43 Z522 43),Z4074,(R Z7597 u94 94),(R u43 Z522 43)⟩,⟨Z1572,Z5281,Z1572,Z1572⟩,⟨(R u45 Z2300 45),Z6340,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3075 u64 64),Z6993,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z756,(R (R Z4552 u29 29) u93 93),(R (R Z7740 u64 64) u94 94),Z756⟩,⟨Z1782,(R (R Z5654 u29 29) u93 93),Z1782,Z1782⟩,⟨(R u49 Z2524 49),(R Z6594 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u126 Z3305 126),Z7160,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3609,(R Z7388 u16 16),(R u1 Z89 1)⟩,⟨(R u22 Z1115 22),(R Z4870 u72 72),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2020,Z5789,Z2020,Z2020⟩,⟨(R u126 Z2774 126),Z6812,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u87 Z342 87),Z3829,(R Z7482 u64 64),(R u87 Z342 87)⟩,⟨Z1361,Z5024,Z1361,Z1361⟩,⟨(R Z2206 u110 110),Z6120,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2892,(R Z6928 u16 16),Z2892,Z2892⟩⟩,⟨⟨Z579,Z4236,Z7619,Z579⟩,⟨Z1625,(R (R (R Z5352 u29 29) u84 84) u93 93),Z1625,Z1625⟩,⟨(R u109 Z2327 109),Z6406,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3101,(R Z7015 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4632,(R Z7778 u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1850,Z5686,Z1850,Z1850⟩,⟨(R u113 Z2557 113),Z6694,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3326,(R Z7260 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z141,Z3644,Z7411,Z141⟩,⟨(R u87 Z1191 87),(R Z4891 u72 72),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2052,Z5825,Z2052,Z2052⟩,⟨(R u87 Z2823 87),Z6843,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z374 u16 16),Z3864,(R Z7531 u94 94),(R Z374 u16 16)⟩,⟨Z1399,(R Z5199 u84 84),Z1399,Z1399⟩,⟨(R u107 Z2234 107),(R Z6240 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z2978 126),Z6947,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z612,(R (R Z4470 u29 29) u93 93),(R Z7651 u64 64),Z612⟩,⟨Z1668,(R (R (R Z5370 u29 29) u84 84) u93 93),Z1668,Z1668⟩,⟨(R (R Z2458 u16 16) u64 64),Z6442,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R Z7054 u16 16),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨Z960,(R Z4745 u72 72),(R (R Z7795 u64 64) u94 94),Z960⟩,⟨Z1880,(R (R Z5716 u29 29) u93 93),Z1880,Z1880⟩,⟨(R u113 Z2617 113),(R Z6730 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3392,(R Z7305 u16 16),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,(R (R Z7334 u16 16) u94 94),(R u65 Z26 65)⟩,⟨Z1004,(R (R Z4793 u72 72) u84 84),Z1004,Z1004⟩,⟨Z1955,(R (R Z5739 u29 29) u93 93),Z1955,Z1955⟩,⟨Z2666,(R Z6773 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z195 1),Z3719,(R Z7435 u94 94),(R u1 Z195 1)⟩,⟨Z1221,(R Z4943 u84 84),Z1221,Z1221⟩,⟨Z2077,(R Z5994 u94 94),Z2077,Z2077⟩,⟨(R Z2864 u64 64),Z6874,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4010 u72 72),Z7576,(R u78 Z492 78)⟩,⟨(R Z1437 u26 26),(R (R Z5264 u29 29) u93 93),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u107 Z2270 107),Z6304,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3041 107),Z6974,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R (R Z4533 u29 29) u93 93),(R Z7684 u64 64),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨Z1754,(R Z5397 u84 84),Z1754,Z1754⟩,⟨(R u113 Z2511 113),(R Z6566 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u126 Z3292 126),Z7114,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3555,(R (R Z7366 u16 16) u94 94),(R u1 Z44 1)⟩,⟨(R u22 Z1103 22),(R (R (R Z4855 u29 29) u72 72) u93 93),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1982,Z5764,Z1982,Z1982⟩,⟨(R u113 Z2718 113),Z6796,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3797,(R (R Z7460 u64 64) u94 94),(R u78 Z282 78)⟩,⟨(R u90 Z1342 90),(R (R Z5004 u29 29) u93 93),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6052,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2880,(R Z6908 u94 94),Z2880,Z2880⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4079 u29 29) u93 93),(R Z7601 u94 94),(R u107 Z542 107)⟩,⟨Z1591,Z5287,Z1591,Z1591⟩,⟨(R u45 Z2308 45),Z6352,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3082,Z6997,Z3082,Z3082⟩⟩,⟨⟨Z775,Z4562,(R Z7747 u64 64),Z775⟩,⟨(R u107 Z1815 107),(R (R Z5658 u29 29) u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2529 49),Z6612,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3309,Z7188,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3616,(R (R Z7394 u16 16) u64 64),(R u1 Z101 1)⟩,⟨(R u87 Z1178 87),(R Z4875 u72 72),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2026,Z5796,Z2026,Z2026⟩,⟨Z2789,(R Z6817 u64 64),Z2789,Z2789⟩⟩,⟨⟨(R u87 Z346 87),Z3843,(R Z7488 u64 64),(R u87 Z346 87)⟩,⟨Z1368,Z5032,Z1368,Z1368⟩,⟨(R u43 Z2221 43),(R Z6136 u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2928 113),Z6934,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z589,(R Z4268 u84 84),(R Z7626 u64 64),Z589⟩,⟨Z1636,(R Z5357 u84 84),Z1636,Z1636⟩,⟨(R u45 Z2334 45),(R Z6416 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3105,Z7022,Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4690,(R Z7783 u94 94),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1856,Z5694,Z1856,Z1856⟩,⟨(R u49 Z2578 49),Z6713,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3337,(R Z7293 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z158,Z3656,Z7415,Z158⟩,⟨(R u87 Z1195 87),(R Z4897 u72 72),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2056,Z5838,Z2056,Z2056⟩,⟨Z2830,(R Z6849 u94 94),Z2830,Z2830⟩⟩,⟨⟨(R Z379 u16 16),Z3880,(R Z7535 u94 94),(R Z379 u16 16)⟩,⟨Z1410,(R Z5203 u84 84),Z1410,Z1410⟩,⟨(R u107 Z2238 107),(R Z6248 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R u90 Z2985 90) 126),(R Z6958 u64 64),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨Z616,Z4487,(R Z7655 u94 94),Z616⟩,⟨(R Z1672 u94 94),(R Z5375 u84 84),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨Z2480,Z6456,Z2480,Z2480⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z7059 u16 16) u94 94),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z982,(R (R Z4768 u72 72) u84 84),(R Z7802 u64 64),Z982⟩,⟨Z1884,(R (R Z5720 u29 29) u93 93),Z1884,Z1884⟩,⟨Z2639,Z6734,Z2639,Z2639⟩,⟨Z3412,(R Z7310 u16 16),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3432,(R Z7321 u16 16),(R u1 Z8 1)⟩,⟨Z993,(R Z4777 u72 72),(R Z7814 u64 64),Z993⟩,⟨Z1889,(R (R Z5726 u29 29) u93 93),Z1889,Z1889⟩,⟨Z2648,Z6742,Z2648,Z2648⟩⟩,⟨⟨Z163,Z3677,(R Z7422 u64 64),Z163⟩,⟨(R u87 Z1200 87),Z4925,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2061,Z5851,Z2061,Z2061⟩,⟨Z2840,(R (R Z6855 u64 64) u94 94),Z2840,Z2840⟩⟩,⟨⟨Z455,Z3886,Z7557,Z455⟩,⟨Z1419,Z5248,Z1419,Z1419⟩,⟨(R u43 Z2243 43),(R Z6270 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u90 Z2992 90),Z6963,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4517 u29 29) u93 93),Z7662,(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1677 u94 94),(R Z5382 u84 84),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R Z2485 u110 110),Z6470,(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨(R Z3236 u64 64),Z7069,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,(R (R Z7344 u16 16) u94 94),(R u65 Z32 65)⟩,⟨Z1009,(R (R (R Z4838 u29 29) u72 72) u93 93),Z1009,Z1009⟩,⟨Z1965,(R (R Z5746 u29 29) u93 93),Z1965,Z1965⟩,⟨(R Z2678 u84 84),Z6781,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u65 Z226 65),Z3761,Z7447,(R u65 Z226 65)⟩,⟨(R (R Z1275 u26 26) u29 29),(R Z4951 u84 84),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨Z2086,Z6007,Z2086,Z2086⟩,⟨Z2869,(R Z6883 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4032 u72 72),(R Z7588 u94 94),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1449,Z5270,Z1449,Z1449⟩,⟨(R u107 Z2275 107),Z6318,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3052,Z6979,Z3052,Z3052⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4538 u29 29) u93 93),(R Z7733 u94 94),(R Z747 u16 16)⟩,⟨Z1770,(R Z5405 u84 84),Z1770,Z1770⟩,⟨(R u113 Z2516 113),(R Z6578 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3297,(R Z7140 u94 94),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,(R Z7373 u16 16),(R u65 Z65 65)⟩,⟨(R u22 Z1108 22),(R Z4861 u72 72),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R Z1993 u110 110),Z5774,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2731,Z6803,Z2731,Z2731⟩⟩,⟨⟨Z305,Z3818,Z7469,Z305⟩,⟨(R u90 Z1353 90),(R (R Z5009 u29 29) u93 93),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2176,Z6072,Z2176,Z2176⟩,⟨Z2885,(R Z6919 u16 16),Z2885,Z2885⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4212 u29 29) u93 93),Z7608,(R u107 Z554 107)⟩,⟨(R u87 Z1606 87),Z5298,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2320 109),Z6372,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3091,(R Z7003 u94 94),Z3091,Z3091⟩⟩,⟨⟨Z809,Z4578,(R Z7765 u64 64),Z809⟩,⟨(R u107 Z1830 107),Z5665,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2550 113),(R Z6628 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3319,Z7224,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,Z7401,(R u65 Z118 65)⟩,⟨(R u87 Z1183 87),(R Z4882 u72 72),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2044,Z5803,Z2044,Z2044⟩,⟨Z2815,Z6824,Z2815,Z2815⟩⟩,⟨⟨Z359,Z3854,(R Z7503 u94 94),Z359⟩,⟨Z1385,Z5044,Z1385,Z1385⟩,⟨(R u107 Z2226 107),(R Z6166 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2960,Z6939,Z2960,Z2960⟩⟩,⟨⟨Z599,(R Z4274 u84 84),(R Z7634 u94 94),Z599⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R (R Z5363 u29 29) u84 84) u93 93),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6428,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7031,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z907 u26 26),Z4712,(R Z7788 u94 94),(R Z907 u26 26)⟩,⟨Z1867,(R (R Z5708 u29 29) u93 93),Z1867,Z1867⟩,⟨(R u113 Z2603 113),Z6719,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3357,(R (R Z7298 u16 16) u94 94),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3437,(R Z7325 u16 16),(R u65 Z19 65)⟩,⟨Z997,(R Z4783 u72 72),(R Z7822 u64 64),Z997⟩,⟨(R u109 Z1918 109),(R (R Z5731 u29 29) u93 93),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2652,Z6751,Z2652,Z2652⟩⟩,⟨⟨Z182,Z3684,Z7426,Z182⟩,⟨(R u22 Z1214 22),Z4929,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2065,Z5857,Z2065,Z2065⟩,⟨Z2846,Z6863,Z2846,Z2846⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z3988 u72 72) u84 84),Z7568,(R (R Z480 u14 14) u26 26)⟩,⟨Z1423,Z5253,Z1423,Z1423⟩,⟨(R u43 Z2247 43),(R Z6282 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3011 43),Z6967,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4524 u29 29) u93 93),Z7668,(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5386 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2496 49),Z6480,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3246,Z7078,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,(R Z7357 u16 16),(R u1 Z37 1)⟩,⟨(R u22 Z1096 22),(R Z4848 u72 72),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1969,Z5753,Z1969,Z1969⟩,⟨(R u49 Z2682 49),Z6787,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3765,(R Z7453 u94 94),(R u65 Z237 65)⟩,⟨(R u90 Z1283 90),Z4994,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z2097 u72 72),(R Z6026 u64 64),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2873,Z6891,Z2873,Z2873⟩⟩,⟨⟨Z512,(R Z4048 u72 72),Z7593,Z512⟩,⟨Z1458,Z5274,Z1458,Z1458⟩,⟨Z2294,Z6332,Z2294,Z2294⟩,⟨Z3067,Z6988,Z3067,Z3067⟩⟩,⟨⟨Z752,(R (R Z4542 u29 29) u93 93),(R Z7737 u94 94),Z752⟩,⟨Z1779,(R Z5414 u84 84),Z1779,Z1779⟩,⟨(R u113 Z2521 113),(R Z6586 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u126 Z3302 126),Z7148,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3585,(R Z7383 u16 16),(R u65 Z69 65)⟩,⟨(R u22 Z1112 22),(R Z4865 u72 72),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2006,Z5780,Z2006,Z2006⟩,⟨(R u126 Z2762 126),Z6808,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R Z323 u23 23),Z3825,(R Z7478 u64 64),(R Z323 u23 23)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5018,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R Z2202 u110 110),(R Z6108 u16 16),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2889,(R Z6924 u16 16),Z2889,Z2889⟩⟩,⟨⟨Z559,Z4226,Z7615,Z559⟩,⟨Z1617,Z5307,Z1617,Z1617⟩,⟨(R u109 Z2324 109),(R Z6400 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3098,(R Z7007 u94 94),Z3098,Z3098⟩⟩,⟨⟨(R u78 Z819 78),Z4608,(R (R Z7775 u64 64) u94 94),(R u78 Z819 78)⟩,⟨Z1841,Z5675,Z1841,Z1841⟩,⟨(R u113 Z2554 113),Z6674,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3323,(R Z7248 u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,Z7407,(R u65 Z128 65)⟩,⟨(R u87 Z1188 87),(R Z4886 u72 72),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2049,Z5818,Z2049,Z2049⟩,⟨(R u87 Z2820 87),(R Z6839 u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z366,Z3861,Z7526,Z366⟩,⟨Z1395,(R Z5196 u84 84),Z1395,Z1395⟩,⟨(R u107 Z2230 107),Z6218,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2972 u26 26) u62 62),Z6944,(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z609,(R Z4300 u84 84),Z7646,Z609⟩,⟨Z1659,(R (R (R Z5367 u29 29) u84 84) u93 93),Z1659,Z1659⟩,⟨Z2435,Z6436,Z2435,Z2435⟩,⟨(R u126 Z3186 126),(R Z7036 u64 64),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R Z957 u23 23),(R Z4742 u72 72),(R Z7792 u94 94),(R Z957 u23 23)⟩,⟨Z1876,(R (R Z5712 u29 29) u93 93),Z1876,Z1876⟩,⟨(R u113 Z2613 113),Z6723,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3375,(R Z7302 u16 16),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,(R Z7330 u16 16),(R u65 Z23 65)⟩,⟨Z1001,(R (R Z4790 u72 72) u84 84),(R Z7842 u64 64),Z1001⟩,⟨(R u109 Z1931 109),(R (R Z5735 u29 29) u93 93),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2660,(R Z6767 u16 16),Z2660,Z2660⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3708,Z7430,(R (R Z192 u72 72) u84 84)⟩,⟨Z1218,(R Z4940 u84 84),Z1218,Z1218⟩,⟨Z2069,Z5976,Z2069,Z2069⟩,⟨Z2859,Z6871,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z486 78),(R (R (R Z4006 u29 29) u72 72) u93 93),Z7572,(R u78 Z486 78)⟩,⟨Z1433,(R (R Z5259 u29 29) u93 93),Z1433,Z1433⟩,⟨(R u43 Z2251 43),Z6298,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3033 107),Z6971,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u78 Z708 78),(R (R Z4529 u29 29) u93 93),(R Z7677 u64 64),(R u78 Z708 78)⟩,⟨Z1743,(R Z5392 u84 84),Z1743,Z1743⟩,⟨(R u113 Z2508 113),Z6540,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3262,Z7103,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3522,(R (R Z7363 u16 16) u94 94),(R u1 Z41 1)⟩,⟨(R u22 Z1100 22),(R (R (R Z4852 u29 29) u72 72) u93 93),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1976,Z5757,Z1976,Z1976⟩,⟨(R u113 Z2712 113),(R Z6792 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z260,Z3793,(R Z7457 u94 94),Z260⟩,⟨(R u90 Z1336 90),Z5001,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2101 u72 72),Z6042,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2877,(R Z6900 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u43 Z525 43),Z4076,(R Z7598 u94 94),(R u43 Z525 43)⟩,⟨Z1578,Z5282,Z1578,Z1578⟩,⟨(R u45 Z2301 45),(R Z6346 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3077 u64 64),Z6994,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z772,Z4554,Z7741,Z772⟩,⟨Z1784,(R (R Z5655 u29 29) u93 93),Z1784,Z1784⟩,⟨(R u49 Z2525 49),(R (R Z6598 u64 64) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u126 Z3306 126),(R Z7162 u64 64),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R (R Z7391 u16 16) u64 64),(R u1 Z91 1)⟩,⟨(R u87 Z1175 87),(R Z4871 u72 72),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2021,Z5790,Z2021,Z2021⟩,⟨(R u126 Z2777 126),Z6813,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u87 Z343 87),Z3830,Z7483,(R u87 Z343 87)⟩,⟨Z1362,Z5026,Z1362,Z1362⟩,⟨(R u43 Z2212 43),Z6124,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2893,(R (R Z6931 u16 16) u64 64),Z2893,Z2893⟩⟩,⟨⟨(R Z586 u16 16),Z4242,Z7620,(R Z586 u16 16)⟩,⟨Z1626,(R Z5353 u84 84),Z1626,Z1626⟩,⟨(R (R u109 Z2328 109) u110 110),Z6410,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3102,Z7016,Z3102,Z3102⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4648,(R Z7779 u94 94),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1851,Z5687,Z1851,Z1851⟩,⟨(R u113 Z2558 113),(R Z6700 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3327,(R Z7261 u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z146,Z3649,Z7412,Z146⟩,⟨(R u87 Z1192 87),(R Z4893 u72 72),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2053,Z5828,Z2053,Z2053⟩,⟨Z2827,Z6844,Z2827,Z2827⟩⟩,⟨⟨(R Z375 u16 16),Z3866,(R Z7532 u94 94),(R Z375 u16 16)⟩,⟨Z1407,(R Z5200 u84 84),Z1407,Z1407⟩,⟨(R u107 Z2235 107),(R Z6242 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R u90 Z2979 90) 126),Z6949,(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z613,(R (R Z4472 u29 29) u93 93),(R Z7652 u94 94),Z613⟩,⟨Z1669,(R (R (R Z5372 u29 29) u84 84) u93 93),Z1669,Z1669⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6446 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R Z7056 u16 16),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z962 u23 23),(R Z4746 u72 72),(R (R Z7796 u64 64) u94 94),(R Z962 u23 23)⟩,⟨Z1881,(R (R Z5717 u29 29) u93 93),Z1881,Z1881⟩,⟨Z2626,Z6731,Z2626,Z2626⟩,⟨Z3394,(R (R Z7306 u16 16) u64 64),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,(R Z7335 u16 16),(R u65 Z27 65)⟩,⟨Z1005,(R (R Z4794 u72 72) u84 84),Z1005,Z1005⟩,⟨Z1956,(R (R Z5740 u29 29) u93 93),Z1956,Z1956⟩,⟨Z2671,(R Z6775 u16 16),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z200 1),Z3756,Z7439,(R u1 Z200 1)⟩,⟨(R Z1226 u23 23),(R Z4944 u84 84),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2078,(R Z5996 u94 94),Z2078,Z2078⟩,⟨(R Z2865 u64 64),Z6875,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4012 u72 72),(R Z7577 u64 64),(R u78 Z496 78)⟩,⟨(R u90 Z1440 90),(R (R Z5265 u29 29) u93 93),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2271 107),Z6310,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3042 107),Z6975,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R (R Z4534 u29 29) u93 93),(R Z7699 u94 94),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1755,(R Z5398 u84 84),Z1755,Z1755⟩,⟨(R u113 Z2512 113),(R Z6568 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u126 Z3293 126),(R Z7117 u64 64),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3557,(R (R Z7367 u16 16) u94 94),(R u1 Z45 1)⟩,⟨(R u22 Z1104 22),(R (R (R Z4856 u29 29) u72 72) u93 93),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1985,Z5765,Z1985,Z1985⟩,⟨(R u113 Z2719 113),(R Z6797 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3799,Z7463,(R u78 Z291 78)⟩,⟨(R u90 Z1343 90),(R (R Z5005 u29 29) u93 93),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6054,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2881,Z6913,Z2881,Z2881⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4080 u29 29) u93 93),(R Z7602 u94 94),(R u107 Z545 107)⟩,⟨(R (R Z1594 u23 23) u29 29),Z5289,(R (R Z1594 u23 23) u29 29),(R (R Z1594 u23 23) u29 29)⟩,⟨(R u45 Z2309 45),Z6356,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3085,Z6998,Z3085,Z3085⟩⟩,⟨⟨Z776,Z4564,Z7748,Z776⟩,⟨(R u107 Z1818 107),(R (R Z5659 u29 29) u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2530 49),Z6614,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3310,Z7197,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3617,(R (R Z7396 u16 16) u64 64),(R u1 Z104 1)⟩,⟨(R u87 Z1179 87),(R Z4876 u72 72),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2032,Z5798,Z2032,Z2032⟩,⟨Z2792,Z6819,Z2792,Z2792⟩⟩,⟨⟨(R Z348 u72 72),Z3845,(R Z7492 u94 94),(R Z348 u72 72)⟩,⟨Z1369,Z5036,Z1369,Z1369⟩,⟨(R u43 Z2222 43),Z6140,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2937 113),Z6935,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4269 u29 29) u84 84) u93 93),Z7627,(R Z590 u16 16)⟩,⟨(R Z1647 u64 64),(R Z5358 u84 84),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6418,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u45 Z3117 45),Z7023,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4692,(R Z7784 u94 94),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1858,Z5697,Z1858,Z1858⟩,⟨(R u49 Z2579 49),Z6714,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3339,(R Z7294 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z159,Z3660,Z7417,Z159⟩,⟨(R u87 Z1196 87),(R Z4898 u72 72),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2057,Z5840,Z2057,Z2057⟩,⟨(R u87 Z2831 87),(R Z6850 u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z406,Z3881,(R (R Z7538 u64 64) u94 94),Z406⟩,⟨Z1411,(R Z5204 u84 84),Z1411,Z1411⟩,⟨(R u107 Z2239 107),(R Z6256 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u90 Z2987 90),Z6959,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z617,Z4494,(R Z7656 u94 94),Z617⟩,⟨(R Z1673 u94 94),(R Z5377 u84 84),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2481,(R Z6458 u94 94),Z2481,Z2481⟩,⟨Z3211,(R Z7063 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R Z986 u84 84),(R (R (R Z4773 u29 29) u72 72) u93 93),Z7804,(R Z986 u84 84)⟩,⟨Z1885,(R (R Z5721 u29 29) u93 93),Z1885,Z1885⟩,⟨Z2642,Z6735,Z2642,Z2642⟩,⟨Z3413,(R (R Z7311 u16 16) u94 94),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3433,(R Z7322 u16 16),(R u1 Z9 1)⟩,⟨Z994,(R Z4779 u72 72),(R Z7816 u64 64),Z994⟩,⟨Z1890,(R (R Z5727 u29 29) u93 93),Z1890,Z1890⟩,⟨Z2649,Z6743,Z2649,Z2649⟩⟩,⟨⟨Z164,Z3680,Z7423,Z164⟩,⟨Z1201,(R (R Z4926 u29 29) u93 93),Z1201,Z1201⟩,⟨Z2062,Z5853,Z2062,Z2062⟩,⟨Z2841,Z6857,Z2841,Z2841⟩⟩,⟨⟨Z459,(R Z3910 u84 84),Z7558,Z459⟩,⟨Z1420,Z5249,Z1420,Z1420⟩,⟨(R u43 Z2244 43),(R Z6272 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2999,Z6964,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4518 u29 29) u93 93),Z7663,(R u109 (R u78 Z651 78) 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5383 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2486,Z6472,Z2486,Z2486⟩,⟨Z3237,Z7070,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,(R Z7348 u16 16),(R u65 Z34 65)⟩,⟨Z1042,(R Z4839 u72 72),Z1042,Z1042⟩,⟨Z1966,(R (R Z5747 u29 29) u93 93),Z1966,Z1966⟩,⟨(R Z2679 u84 84),Z6783,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u65 Z227 65),Z3762,Z7448,(R u65 Z227 65)⟩,⟨(R (R Z1276 u26 26) u29 29),(R (R Z4991 u29 29) u93 93),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨Z2087,Z6008,Z2087,Z2087⟩,⟨Z2870,(R Z6885 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R u78 Z503 78),(R Z4036 u72 72),Z7589,(R u78 Z503 78)⟩,⟨(R u90 Z1451 90),Z5271,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2276 107),Z6320,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3054,Z6980,Z3054,Z3054⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4539 u29 29) u93 93),(R Z7734 u94 94),(R Z748 u16 16)⟩,⟨Z1771,(R Z5408 u84 84),Z1771,Z1771⟩,⟨(R u113 Z2517 113),(R Z6580 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3298,(R Z7141 u94 94),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,(R Z7374 u16 16),(R u65 Z66 65)⟩,⟨(R u22 Z1109 22),(R Z4862 u72 72),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R Z1994 u110 110),Z5775,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2734,(R Z6805 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z309,Z3820,(R Z7473 u64 64),Z309⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R Z5011 u29 29) u93 93),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2177,Z6086,Z2177,Z2177⟩,⟨Z2886,(R Z6920 u16 16),Z2886,Z2886⟩⟩,⟨⟨(R u107 Z556 107),Z4214,(R Z7611 u64 64),(R u107 Z556 107)⟩,⟨(R u87 Z1607 87),Z5300,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2321 109),Z6384,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3093,(R Z7004 u94 94),Z3093,Z3093⟩⟩,⟨⟨Z810,Z4580,(R Z7769 u94 94),Z810⟩,⟨Z1833,Z5669,Z1833,Z1833⟩,⟨(R u113 Z2551 113),Z6638,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3320,(R Z7226 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,(R Z7402 u94 94),(R u65 Z125 65)⟩,⟨(R u87 Z1184 87),(R Z4883 u72 72),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2046,Z5807,Z2046,Z2046⟩,⟨(R u87 Z2817 87),Z6825,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z360,Z3858,Z7507,Z360⟩,⟨Z1388,Z5046,Z1388,Z1388⟩,⟨(R u107 Z2227 107),(R Z6168 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z2968 u26 26) u62 62),Z6940,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z602,(R Z4280 u84 84),Z7639,Z602⟩,⟨Z1656,(R (R (R Z5364 u29 29) u84 84) u93 93),Z1656,Z1656⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6430,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3143 109),Z7032,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u90 Z929 90),Z4720,(R Z7789 u94 94),(R u90 Z929 90)⟩,⟨Z1870,(R (R Z5709 u29 29) u93 93),Z1870,Z1870⟩,⟨(R u113 Z2604 113),Z6720,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3359,(R Z7299 u16 16),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3439,(R Z7326 u16 16),(R u65 Z20 65)⟩,⟨Z998,(R (R Z4787 u72 72) u84 84),Z7833,Z998⟩,⟨(R u109 Z1924 109),(R (R Z5732 u29 29) u93 93),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2653,Z6758,Z2653,Z2653⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3686,Z7427,(R (R Z188 u72 72) u84 84)⟩,⟨(R u22 Z1215 22),Z4931,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2066,Z5859,Z2066,Z2066⟩,⟨Z2847,(R Z6868 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R Z483 u26 26),(R Z4002 u72 72),(R Z7569 u94 94),(R Z483 u26 26)⟩,⟨Z1430,Z5254,Z1430,Z1430⟩,⟨(R u43 Z2248 43),(R Z6284 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3018 43),Z6968,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4525 u29 29) u93 93),Z7669,(R u78 Z698 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5387 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2505 49),(R Z6498 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3258,(R Z7081 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,(R Z7358 u16 16),(R u1 Z38 1)⟩,⟨(R u22 Z1097 22),(R (R (R Z4849 u29 29) u72 72) u93 93),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1972,Z5754,Z1972,Z1972⟩,⟨(R u49 Z2688 49),Z6788,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3769,(R Z7454 u94 94),(R u65 Z239 65)⟩,⟨(R u90 Z1284 90),Z4996,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2098 u72 72),(R Z6028 u64 64),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2874,(R Z6892 u94 94),Z2874,Z2874⟩⟩,⟨⟨(R u43 Z519 43),(R Z4058 u84 84),Z7594,(R u43 Z519 43)⟩,⟨(R Z1464 u84 84),Z5276,(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u45 Z2298 45),Z6334,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3073 u64 64),(R Z6991 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z753,(R (R Z4543 u29 29) u93 93),(R Z7738 u94 94),Z753⟩,⟨Z1780,(R Z5416 u84 84),Z1780,Z1780⟩,⟨Z2522,(R Z6588 u94 94),Z2522,Z2522⟩,⟨(R u126 Z3303 126),Z7152,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3598,(R Z7384 u16 16),(R u65 Z70 65)⟩,⟨(R u22 Z1113 22),(R Z4868 u72 72),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2017,Z5783,Z2017,Z2017⟩,⟨(R u126 Z2768 126),(R Z6809 u94 94),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u87 Z340 87),Z3826,Z7479,(R u87 Z340 87)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5021,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R Z2203 u110 110),Z6112,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2890,(R Z6926 u16 16),Z2890,Z2890⟩⟩,⟨⟨Z565,Z4232,(R Z7617 u64 64),Z565⟩,⟨(R u87 Z1618 87),Z5309,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2325 109),Z6402,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3099,(R (R Z7008 u64 64) u94 94),Z3099,Z3099⟩⟩,⟨⟨Z822,Z4618,(R Z7776 u94 94),Z822⟩,⟨Z1843,Z5679,Z1843,Z1843⟩,⟨(R u113 Z2555 113),(R Z6686 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3324,Z7251,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,Z7408,(R u65 Z130 65)⟩,⟨(R u87 Z1189 87),(R Z4888 u72 72),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2050,Z5819,Z2050,Z2050⟩,⟨Z2821,Z6840,Z2821,Z2821⟩⟩,⟨⟨Z369,Z3862,Z7527,Z369⟩,⟨Z1397,(R (R (R Z5197 u29 29) u84 84) u93 93),Z1397,Z1397⟩,⟨(R u107 Z2232 107),(R Z6234 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z2973 126),(R Z6945 u64 64),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z610,(R Z4302 u84 84),Z7647,Z610⟩,⟨Z1660,(R (R (R Z5368 u29 29) u84 84) u93 93),Z1660,Z1660⟩,⟨(R Z2456 u64 64),Z6438,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u126 Z3189 126),(R Z7044 u94 94),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R Z958 u23 23),(R Z4743 u72 72),(R (R Z7793 u64 64) u94 94),(R Z958 u23 23)⟩,⟨Z1878,(R (R Z5713 u29 29) u93 93),Z1878,Z1878⟩,⟨(R u113 Z2614 113),Z6725,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3382,(R Z7303 u16 16),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,(R (R Z7331 u16 16) u64 64),(R u65 Z24 65)⟩,⟨Z1002,(R (R Z4791 u72 72) u84 84),(R Z7848 u64 64),Z1002⟩,⟨Z1939,(R (R Z5737 u29 29) u93 93),Z1939,Z1939⟩,⟨Z2662,(R (R Z6770 u16 16) u94 94),Z2662,Z2662⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3712,Z7432,(R (R Z193 u72 72) u84 84)⟩,⟨Z1219,(R (R (R Z4941 u29 29) u84 84) u93 93),Z1219,Z1219⟩,⟨Z2072,Z5978,Z2072,Z2072⟩,⟨(R Z2861 u64 64),Z6872,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u90 Z488 90),(R (R (R Z4007 u29 29) u72 72) u93 93),Z7573,(R u90 Z488 90)⟩,⟨(R Z1434 u26 26),(R (R Z5261 u29 29) u93 93),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2252 43),Z6300,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3035 107),Z6972,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),(R (R Z4531 u29 29) u93 93),Z7678,(R (R u78 Z719 78) u110 110)⟩,⟨Z1744,(R Z5393 u84 84),Z1744,Z1744⟩,⟨(R u113 Z2509 113),Z6552,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3263,(R Z7109 u94 94),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3545,(R (R Z7364 u16 16) u94 94),(R u1 Z42 1)⟩,⟨(R u22 Z1101 22),(R (R (R Z4853 u29 29) u72 72) u93 93),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1979,Z5761,Z1979,Z1979⟩,⟨(R u113 Z2713 113),Z6793,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3794,(R Z7458 u94 94),(R u22 Z263 22)⟩,⟨(R u90 Z1337 90),(R (R Z5002 u29 29) u93 93),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6044,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2878,Z6904,Z2878,Z2878⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4077 u29 29) u93 93),(R Z7599 u94 94),(R u43 Z530 43)⟩,⟨Z1579,Z5284,Z1579,Z1579⟩,⟨(R u45 Z2306 45),(R Z6348 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3078 u64 64),Z6995,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z773,Z4556,Z7742,Z773⟩,⟨(R u43 Z1789 43),(R (R Z5656 u29 29) u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2526 49),(R (R Z6600 u64 64) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3307,(R Z7175 u16 16),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,(R Z7392 u16 16),(R u1 Z92 1)⟩,⟨(R u87 Z1176 87),(R Z4872 u72 72),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2022,Z5791,Z2022,Z2022⟩,⟨(R Z2783 u86 86),Z6814,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z344,Z3831,(R Z7485 u64 64),Z344⟩,⟨Z1365,Z5028,Z1365,Z1365⟩,⟨(R u43 Z2213 43),Z6132,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2898 49),Z6932,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z587 u16 16),Z4244,(R Z7622 u64 64),(R Z587 u16 16)⟩,⟨Z1627,(R Z5354 u84 84),Z1627,Z1627⟩,⟨(R u45 Z2330 45),Z6412,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3103,Z7018,Z3103,Z3103⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4674,(R (R Z7781 u64 64) u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1852,Z5692,Z1852,Z1852⟩,⟨Z2575,(R Z6706 u64 64),Z2575,Z2575⟩,⟨Z3328,(R Z7262 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z152,Z3651,Z7413,Z152⟩,⟨(R u87 Z1193 87),(R Z4894 u72 72),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2054,Z5829,Z2054,Z2054⟩,⟨(R u87 Z2828 87),(R Z6847 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z377 u16 16),Z3868,(R Z7533 u94 94),(R Z377 u16 16)⟩,⟨Z1408,(R Z5201 u84 84),Z1408,Z1408⟩,⟨(R u107 Z2236 107),(R Z6244 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z2983 126),(R Z6950 u94 94),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z614,Z4478,(R Z7653 u94 94),Z614⟩,⟨Z1670,(R Z5373 u84 84),Z1670,Z1670⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6448 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z7057 u16 16),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u87 Z979 87),(R Z4747 u72 72),Z7797,(R u87 Z979 87)⟩,⟨Z1882,(R (R Z5718 u29 29) u93 93),Z1882,Z1882⟩,⟨Z2628,(R Z6732 u16 16),Z2628,Z2628⟩,⟨Z3397,(R Z7307 u16 16),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3493,(R Z7337 u16 16),(R u65 Z28 65)⟩,⟨Z1006,(R (R Z4795 u72 72) u84 84),Z1006,Z1006⟩,⟨Z1959,(R (R Z5742 u29 29) u93 93),Z1959,Z1959⟩,⟨Z2675,(R (R Z6778 u16 16) u64 64),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z206 1),Z3758,Z7440,(R u1 Z206 1)⟩,⟨(R u87 Z1236 87),(R Z4946 u84 84),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2080,Z6000,Z2080,Z2080⟩,⟨(R Z2866 u64 64),(R Z6877 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4016 u72 72),(R Z7579 u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1442 90),(R (R Z5267 u29 29) u93 93),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2272 107),Z6312,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3044 107),Z6976,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(R (R Z4535 u29 29) u93 93),(R Z7700 u94 94),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1756,(R Z5399 u84 84),Z1756,Z1756⟩,⟨(R u113 Z2513 113),(R Z6570 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u126 Z3294 126),(R Z7128 u94 94),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3559,(R (R Z7368 u16 16) u94 94),(R u65 Z62 65)⟩,⟨(R u22 Z1105 22),(R (R (R Z4858 u29 29) u72 72) u93 93),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1988,Z5769,Z1988,Z1988⟩,⟨(R u113 Z2720 113),Z6800,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3800,Z7464,(R (R Z296 u72 72) u86 86)⟩,⟨(R u90 Z1347 90),(R (R Z5006 u29 29) u93 93),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6056,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2882,(R Z6916 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u107 Z547 107),Z4086,(R Z7603 u94 94),(R u107 Z547 107)⟩,⟨(R u87 Z1603 87),Z5292,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2310 45),Z6364,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3087,(R Z7000 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u78 Z804 78),Z4566,Z7755,(R u78 Z804 78)⟩,⟨(R u107 Z1819 107),(R (R Z5660 u29 29) u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2531 49),Z6616,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3315,Z7215,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,(R (R Z7397 u16 16) u64 64),(R u65 Z115 65)⟩,⟨(R u87 Z1180 87),(R Z4878 u72 72),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2035,Z5799,Z2035,Z2035⟩,⟨Z2795,(R Z6820 u94 94),Z2795,Z2795⟩⟩,⟨⟨Z354,Z3847,Z7496,Z354⟩,⟨Z1371,Z5041,Z1371,Z1371⟩,⟨(R u43 Z2223 43),Z6154,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2942,Z6936,Z2942,Z2942⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4270 u29 29) u84 84) u93 93),Z7628,(R Z591 u16 16)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5359 u84 84),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6420,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u45 Z3119 45),(R Z7026 u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4694,(R Z7785 u94 94),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1859,Z5698,Z1859,Z1859⟩,⟨(R u49 Z2588 49),(R Z6715 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3351,(R Z7295 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z160,Z3672,Z7418,Z160⟩,⟨(R u87 Z1197 87),(R Z4900 u72 72),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2058,Z5842,Z2058,Z2058⟩,⟨(R u87 Z2832 87),(R Z6851 u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u1 Z414 1),Z3883,Z7542,(R u1 Z414 1)⟩,⟨Z1412,(R Z5205 u84 84),Z1412,Z1412⟩,⟨(R u107 Z2240 107),(R (R Z6258 u16 16) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z2989 126),Z6960,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z618,Z4496,(R Z7657 u94 94),Z618⟩,⟨(R Z1674 u94 94),(R Z5378 u84 84),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R Z2482 u110 110),(R Z6460 u94 94),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨(R Z3232 u64 64),(R Z7064 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z990,(R Z4774 u72 72),Z7805,Z990⟩,⟨Z1886,(R (R Z5722 u29 29) u93 93),Z1886,Z1886⟩,⟨Z2645,Z6736,Z2645,Z2645⟩,⟨Z3417,(R Z7315 u16 16),Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34292 ok34292)
