import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s38826 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140204578889919) (lf 9002893888271801679880) (lf 57349)) (node (lf 1026915284316102818) (lf 107213658980392) (lf 9002839861568947552294) (lf 1026915284316102818)) (node (lf 8389107757) (lf 9371783742546483036184) (lf 8389107757) (lf 8389107757)) (node (lf 761883) (lf 954865383906115642) (lf 761883) (lf 761883))) (node (node (lf 84122371432583) (lf 3326251) (lf 1153022668266995724) (lf 84122371432583)) (node (lf 8633859947400709554314) (lf 918844280247222307) (lf 9445579740334361378866) (lf 8633859947400709554314)) (node (lf 125907840311429) (lf 9371765731446508404766) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990891) (lf 950360685572194312) (lf 1990891) (lf 1990891))) (node (node (lf 7600770206283894702214) (lf 3440993) (lf 7674701296663068655630) (lf 7600770206283894702214)) (node (lf 1417385) (lf 9371630615761105649680) (lf 9445804925813288452156) (lf 1417385)) (node (lf 114912724082885) (lf 927833890268758056) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 1153044111562899498) (lf 16040943819) (lf 16040943819))) (node (node (lf 101715094446217) (lf 79172890550288) (lf 6936741473815424745508) (lf 101715094446217)) (node (lf 9076653869361651925158) (lf 7822338300747308433424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728707) (lf 8265042160611307880494) (lf 1728707) (lf 1728707)) (node (lf 68727597867123) (lf 6567707497755597504520) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 1597579) (lf 8658067577) (lf 846754799297871884) (lf 1597579)) (node (lf 8486322024707362447522) (lf 1144021519279570988) (lf 9445795906519405789222) (lf 8486322024707362447522)) (node (lf 69823216705591) (lf 9371873814539030609944) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056403) (lf 9371873840927309676616) (lf 2056403) (lf 2056403))) (node (node (lf 7379454317793767399556) (lf 3522875) (lf 1098992666072973324) (lf 7379454317793767399556)) (node (lf 12684992683) (lf 1008918477656555596) (lf 8560136028093227171896) (lf 12684992683)) (node (lf 40136939708425) (lf 7822338308443889827870) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 116011093688332) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731956873) (lf 3244397) (lf 6789140490831622602772) (lf 9731956873)) (node (lf 1089973376418857106) (lf 7379454313390888255504) (lf 9445831951809099235396) (lf 1089973376418857106)) (node (lf 100949364644900102929432590) (lf 783720901215895596) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1067481769849749676) (lf 1098979471933464632) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1269899) (lf 819744752580083736) (lf 7674674287159932289060) (lf 1269899)) (node (lf 991289) (lf 79173159682064) (lf 991289) (lf 991289)) (node (lf 8117540287063797563540) (lf 9371954891426951331886) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8121147507) (lf 9002749773083725561864) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 11074084997) (lf 3326217) (lf 846766893925957644) (lf 11074084997)) (node (lf 101716168335525) (lf 107214061666350) (lf 8707709972986590625834) (lf 101716168335525)) (node (lf 140200551833759) (lf 7822176178857304195102) (lf 140200551833759) (lf 140200551833759)) (node (lf 14832804045) (lf 8265096220299510841420) (lf 14832804045) (lf 14832804045))) (node (node (lf 9887797105876965343236) (lf 3408201) (lf 6936714440123032567822) (lf 9887797105876965343236)) (node (lf 61026049810447) (lf 1008922877850550356) (lf 8707908139066776682552) (lf 61026049810447)) (node (lf 128107132035269) (lf 9371954882630858309662) (lf 128107132035269) (lf 128107132035269)) (node (lf 6912794663) (lf 1062965520469164052) (lf 6912794663) (lf 6912794663))) (node (node (lf 5704458261) (lf 3539321) (lf 9445534687845413175316) (lf 5704458261)) (node (lf 7852204069) (lf 9371720687753653223440) (lf 7852204069) (lf 7852204069)) (node (lf 53331750412305) (lf 7600959372857044434988) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718415) (lf 1098994320709419076) (lf 17114718415) (lf 17114718415))) (node (node (lf 4228112399) (lf 107212585271320) (lf 9002866882067200196644) (lf 4228112399)) (node (lf 33539064487963) (lf 6715371531134182948888) (lf 33539064487963) (lf 33539064487963)) (node (lf 2023641) (lf 9371846809433940754486) (lf 2023641) (lf 2023641)) (node (lf 113643749955258445950943288) (lf 8781415865796572561416) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 13355835527) (lf 3408159) (lf 1044928579017981964) (lf 13355835527)) (node (lf 32438747504683) (lf 1144021519950659638) (lf 8781713122063677227050) (lf 32438747504683)) (node (lf 565315) (lf 6715398556030482104350) (lf 565315) (lf 565315)) (node (lf 1153045214564942040) (lf 1144027563506499662) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 81605370723245044590043142) (lf 3342673) (lf 8781415869095107444750) (lf 81605370723245044590043142)) (node (lf 16040452239) (lf 139651063988344) (lf 8707746011679214305340) (lf 16040452239)) (node (lf 15772262603) (lf 7600878305864728363048) (lf 15772262603) (lf 15772262603)) (node (lf 13282196222757233557544) (lf 1153044111160246308) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 10268893319) (lf 734170311808974864) (lf 9003056024455457079316) (lf 10268893319)) (node (lf 93696104730989123407757334) (lf 9371765723749927010320) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101206735) (lf 954857687056285740) (lf 15101206735) (lf 15101206735)) (node (lf 2105581) (lf 846751500762972168) (lf 2105581) (lf 2105581))) (node (node (lf 204817) (lf 954870333990141982) (lf 9445795905419894161444) (lf 204817)) (node (lf 138001260109995) (lf 774702707113295896) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288969) (lf 7527172404258653405242) (lf 6510288969) (lf 6510288969)) (node (lf 70926889558125) (lf 9002839845076273135624) (lf 70926889558125) (lf 70926889558125))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445881521099733975230) (lf 8781587002582412951560) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 900814494413422636) (lf 8560136018197622521894) (lf 1368103)) (node (lf 4228341815) (lf 8265042148516679974936) (lf 4228341815) (lf 4228341815)) (node (lf 614427) (lf 102262903865402) (lf 614427) (lf 614427))) (node (node (lf 110512261111943) (lf 3375413) (lf 1044938474622779404) (lf 110512261111943)) (node (lf 33538124898341) (lf 927851487487967304) (lf 9002893911361545863218) (lf 33538124898341)) (node (lf 8412670170696942895236) (lf 8264979101420431556638) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 1004417075240370184) (lf 1990819) (lf 1990819))) (node (node (lf 7600842271574514024582) (lf 3539297) (lf 8560226076996030562318) (lf 7600842271574514024582)) (node (lf 1466419) (lf 6715326490739862650896) (lf 8560226103384309628990) (lf 1466419)) (node (lf 130306960629957) (lf 1008898683561574440) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 950367285460631602) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 828746454143238280) (lf 89619862355984) (lf 8707628904894762926116) (lf 828746454143238280)) (node (lf 9076653868811560468630) (lf 9371864802941729341456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135043605) (lf 7600977388355065577518) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867093) (lf 9002677715489687502856) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 1089541) (lf 17249059040) (lf 1062927584632881164) (lf 1089541)) (node (lf 1384489) (lf 900815593925050414) (lf 8707664936990316838954) (lf 1384489)) (node (lf 69823216672815) (lf 9371900836136794882072) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056347) (lf 9371900862525073948744) (lf 2056347) (lf 2056347))) (node (node (lf 2885787659) (lf 3408193) (lf 1099005860212703244) (lf 2885787659)) (node (lf 130304812884139) (lf 1144026466477916236) (lf 9445579743632896262200) (lf 130304812884139)) (node (lf 48933166948361) (lf 9371864810638310735902) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241445) (lf 127557509644300) (lf 15638241445) (lf 15638241445))) (node (node (lf 114358941237384) (lf 3211631) (lf 9002749779680795328532) (lf 114358941237384)) (node (lf 3825623061) (lf 8264898028930557345808) (lf 9445795929609149972560) (lf 3825623061)) (node (lf 131405532717199) (lf 7600878308063751618604) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826438094895) (lf 950367286131720252) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12550660251) (lf 900809545872900120) (lf 9002839860469435924516) (lf 12550660251)) (node (lf 8120639529) (lf 6346391613663047041048) (lf 8120639529) (lf 8120639529)) (node (lf 729171) (lf 7379535399074901999670) (lf 729171) (lf 729171)) (node (lf 8523800631) (lf 6936723444023752441864) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 13221798021) (lf 3293453) (lf 1044925280483049484) (lf 13221798021)) (node (lf 15637749927) (lf 900819991971561526) (lf 9445588743135569625130) (lf 15637749927)) (node (lf 1144019321196298398) (lf 9371702681051725103134) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 778319) (lf 1008918474770874444) (lf 778319) (lf 778319))) (node (node (lf 9887797121270329483268) (lf 3375437) (lf 8781388847497343172622) (lf 9887797121270329483268)) (node (lf 61027123585039) (lf 116561319788628) (lf 8781713129760258621496) (lf 61027123585039)) (node (lf 128106595131529) (lf 6715389554328785485864) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 1004400584444756004) (lf 16040911047) (lf 16040911047))) (node (node (lf 14295408787) (lf 3391869) (lf 7674674278363839266836) (lf 14295408787)) (node (lf 7852236821) (lf 7822203192758487072784) (lf 7852236821) (lf 7852236821)) (node (lf 53331750363153) (lf 900814491796176940) (lf 53331750363153) (lf 53331750363153)) (node (lf 9372022478413690945710) (lf 1153037517043269712) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 105014031999119) (lf 878296495940796446) (lf 9445615761434799013924) (lf 105014031999119)) (node (lf 94905178124558541550600218) (lf 756688308335345688) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728663) (lf 918834387595395126) (lf 1728663) (lf 1728663)) (node (lf 113643749955257345633878072) (lf 6936777487219280986120) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 1122313) (lf 3227941) (lf 1153014971685486604) (lf 1122313)) (node (lf 90068884532267570048622626) (lf 927843788759089210) (lf 9445831937515448074282) (lf 90068884532267570048622626)) (node (lf 1663171) (lf 7822203200455068467230) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 116556555026516) (lf 876647) (lf 876647))) (node (node (lf 87420906365063) (lf 3473749) (lf 6936804512115580141582) (lf 87420906365063)) (node (lf 105015105904783) (lf 6198790635077291409424) (lf 8560226102284798001212) (lf 105015105904783)) (node (lf 15772246155) (lf 8264979106917989695528) (lf 15772246155) (lf 15772246155)) (node (lf 15638241449) (lf 1153037514224697382) (lf 15638241449) (lf 15638241449))) (node (node (lf 10671546503) (lf 711647910458277904) (lf 9445831925420820168724) (lf 10671546503)) (node (lf 135802102669491) (lf 8264979093723850162192) (lf 135802102669491) (lf 135802102669491)) (node (lf 14027432137) (lf 1008900882853265452) (lf 14027432137) (lf 14027432137)) (node (lf 1908945) (lf 1098953083653816328) (lf 1908945) (lf 1908945))) (node (node (lf 1297089471254298640) (lf 1008913529518686238) (lf 6789167522324991524902) (lf 1297089471254298640)) (node (lf 9224227824150619963546) (lf 8264925054926368129048) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973286937) (lf 900822188109135930) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672658288700) (lf 7674692286165279014920) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1335429) (lf 2105473) (lf 9003056017858387312648) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 954870334929666092) (lf 9445579733737291612198) (lf 88859811084653856798556166)) (node (lf 4228309039) (lf 7600977376260437671960) (lf 4228309039) (lf 4228309039)) (node (lf 1810643) (lf 8265060189303468556360) (lf 1810643) (lf 1810643))) (node (node (lf 110511187435657) (lf 3522869) (lf 1153024867290284044) (lf 110511187435657)) (node (lf 59927477723179) (lf 109962102505544) (lf 9003056040948131495986) (lf 59927477723179)) (node (lf 13893181639) (lf 7527172388865490616350) (lf 13893181639) (lf 13893181639)) (node (lf 7315726437) (lf 1153044109281198088) (lf 7315726437) (lf 7315726437))) (node (node (lf 44531361898509) (lf 3309923) (lf 8707908115977032499214) (lf 44531361898509)) (node (lf 92487031319406406267060242) (lf 7600770206279531741200) (lf 9445831948510564352062) (lf 92487031319406406267060242)) (node (lf 1062970472298815690) (lf 1144006672785539112) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 13429788191944845590572) (lf 1099000916571226162) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 972878684850667656) (lf 1143993478645571600) (lf 6789203550022498926628) (lf 972878684850667656)) (node (lf 8120639543) (lf 927820696397660176) (lf 8120639543) (lf 8120639543)) (node (lf 102762974708232082422267924) (lf 8265069182209072152622) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8389566549) (lf 6567779555349635563528) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 801722100888010764) (lf 4630585349)) (node (lf 31338833174537) (lf 954858789453594670) (lf 7231952432688632627242) (lf 31338833174537)) (node (lf 105015911309487) (lf 83571206193176) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510321741) (lf 109959485259848) (lf 6510321741) (lf 6510321741))) (node (node (lf 11476787339) (lf 3522881) (lf 1153051255569743884) (lf 11476787339)) (node (lf 130304812884133) (lf 1008919577168183374) (lf 8560172056890246201400) (lf 130304812884133)) (node (lf 99135164195684672269221896) (lf 927828392979054622) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547845) (lf 140751649374220) (lf 16443547845) (lf 16443547845))) (node (node (lf 10134659219) (lf 3482023) (lf 8560036929110215540756) (lf 10134659219)) (node (lf 7852236851) (lf 6420241635954756255760) (lf 8781713156148537688168) (lf 7852236851)) (node (lf 8781650092566125265038) (lf 9371765739143089799212) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503584176538449985582) (lf 1098994320172548156) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14832607381) (lf 927831143637172248) (lf 7674692301558441803812) (lf 14832607381)) (node (lf 12416630952) (lf 7526983234382605828120) (lf 12416630952) (lf 12416630952)) (node (lf 729111) (lf 837769594571014198) (lf 729111) (lf 729111)) (node (lf 17114783927) (lf 8781397851398063046664) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 2617368583) (lf 3293455) (lf 1153011673150554124) (lf 2617368583)) (node (lf 101716168319113) (lf 927848737836482614) (lf 9445615764733333897258) (lf 101716168319113)) (node (lf 516157) (lf 7379472335485979164702) (lf 516157) (lf 516157)) (node (lf 1827023) (lf 1144026463994839116) (lf 1827023) (lf 1827023))) (node (node (lf 43432789811215) (lf 3359055) (lf 8560036925811680657422) (lf 43432789811215)) (node (lf 12819226795) (lf 123158389522528) (lf 9445831945212029468728) (lf 12819226795)) (node (lf 8560226109437932765320) (lf 7600833269868454576168) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266164902) (lf 1004406082002976804) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14295408773) (lf 3539325) (lf 8560136008302017871892) (lf 14295408773)) (node (lf 11363716799950965997588) (lf 6863008529720864587792) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 12396644407632368042000) (lf 918828890037256236) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17248936169) (lf 1153051261139943532) (lf 17248936169) (lf 17248936169))) (node (node (lf 999903581552427150) (lf 878301993499017246) (lf 9002947946860493013028) (lf 999903581552427150)) (node (lf 103916399648939) (lf 6715389545532692463640) (lf 103916399648939) (lf 103916399648939)) (node (lf 1630359) (lf 8265096208204882935862) (lf 1630359) (lf 1630359)) (node (lf 8389615675) (lf 9445534681248343408648) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 40134926016521) (lf 3211559) (lf 846777889042399244) (lf 40134926016521)) (node (lf 102816082665643) (lf 1008908582051905594) (lf 7674674294856513683506) (lf 102816082665643)) (node (lf 97926681079912863791333380) (lf 9371729702649489375262) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 1144037459111116896) (lf 1925349) (lf 1925349))) (node (node (lf 113810124972175) (lf 3424599) (lf 9002839848374808018958) (lf 113810124972175)) (node (lf 131403384938639) (lf 6862873421732043227152) (lf 9445669817824467091516) (lf 131403384938639)) (node (lf 59928551710733) (lf 8265042157312772997160) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449976939) (lf 950363986388828202) (lf 7449976939) (lf 7449976939))) (node (node (lf 1253401) (lf 819734301515366416) (lf 7674593222366639472676) (lf 1253401)) (node (lf 101717107859607) (lf 7527172381168909221904) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027432081) (lf 1144008871808827436) (lf 14027432081) (lf 14027432081)) (node (lf 7852679219) (lf 6789041405042750504968) (lf 7852679219) (lf 7852679219))) (node (node (lf 1351843) (lf 107212987924510) (lf 6936777503711955402790) (lf 1351843)) (node (lf 499771) (lf 8264961083723387158552) (lf 499771) (lf 499771)) (node (lf 14564368537) (lf 8265060181606887161914) (lf 14564368537) (lf 14564368537)) (node (lf 70927023726655) (lf 9002857859474782650376) (lf 70927023726655) (lf 70927023726655))))) (node (node (node (node (lf 1335431) (lf 70927023808609) (lf 9445831918823750402056) (lf 1335431)) (node (lf 100616656707719) (lf 107213927415852) (lf 9445669805729839185958) (lf 100616656707719)) (node (lf 8523341871) (lf 918817895189413912) (lf 8523341871) (lf 8523341871)) (node (lf 1827019) (lf 7822347338732888768584) (lf 1827019) (lf 1827019))) (node (node (lf 7379382255801213173892) (lf 3522871) (lf 1153029265336860684) (lf 7379382255801213173892)) (node (lf 59926403915789) (lf 1144024269602144328) (lf 9445831941913494585394) (lf 59926403915789)) (node (lf 13893165191) (lf 900806794946347038) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 116009617113100) (lf 7315693637) (lf 7315693637))) (node (node (lf 1140957193) (lf 3309929) (lf 9445795893325266255886) (lf 1140957193)) (node (lf 133603213598867) (lf 711647914283483152) (lf 9445777908613570691140) (lf 133603213598867)) (node (lf 61028331806735) (lf 7527055302971760164908) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726061) (lf 950367285863284792) (lf 15906726061) (lf 15906726061))) (node (node (lf 3959644171) (lf 774708756306296856) (lf 9445534696641506197540) (lf 3959644171)) (node (lf 66524279136297) (lf 9371900831738748370960) (lf 66524279136297) (lf 66524279136297)) (node (lf 134705007206597) (lf 8265096203806836424750) (lf 134705007206597) (lf 134705007206597)) (node (lf 134706416615636) (lf 7674584199774221926408) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 2483200005) (lf 3178761) (lf 747687700647411724) (lf 2483200005)) (node (lf 57728185999397) (lf 1008901980485607470) (lf 9445561721537805353002) (lf 57728185999397)) (node (lf 140200551866543) (lf 6420223629252828135454) (lf 140200551866543) (lf 140200551866543)) (node (lf 8389369933) (lf 8265069198701746569292) (lf 8389369933) (lf 8389369933))) (node (node (lf 909820593553129611) (lf 3227973) (lf 7674512145478718750734) (lf 909820593553129611)) (node (lf 25841409253391) (lf 113260637421646) (lf 8560226100085774745656) (lf 25841409253391)) (node (lf 110514274869385) (lf 954849990743326750) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 950352989795991572) (lf 1892455) (lf 1892455))) (node (node (lf 12013756563) (lf 3424633) (lf 6936777493816350752788) (lf 12013756563)) (node (lf 4094107685) (lf 7527046280379342618640) (lf 9445831971600308535400) (lf 4094107685)) (node (lf 53331750412365) (lf 837764096744439852) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943791) (lf 1153044112770859068) (lf 16040943791) (lf 16040943791))) (node (node (lf 14765490330) (lf 1008913529116033048) (lf 9002857874867945439268) (lf 14765490330)) (node (lf 1531963) (lf 711652312061558808) (lf 1531963) (lf 1531963)) (node (lf 103367511432038938879508502) (lf 7822320307239519846454) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 70926621122617) (lf 6936741458422261956616) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 11208302727) (lf 3490073) (lf 828755793682972684) (lf 11208302727)) (node (lf 15637881001) (lf 1008913531129298998) (lf 9445669807928862441514) (lf 15637881001)) (node (lf 499769) (lf 8264916051025648255006) (lf 499769) (lf 499769)) (node (lf 8657838161) (lf 1008919574282502222) (lf 8657838161) (lf 8657838161))) (node (node (lf 43433863667727) (lf 3178833) (lf 6936741461720796839950) (lf 43433863667727)) (node (lf 11745419407) (lf 1144037463741677664) (lf 9002866895261339729980) (lf 11745419407)) (node (lf 1663051) (lf 774711503206318120) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004648) (lf 1062972118612672548) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 3691192343) (lf 3441023) (lf 9445588731040941719572) (lf 3691192343)) (node (lf 34638307680295) (lf 7822239221555506102288) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912858316945) (lf 8265069181109560524844) (lf 114912858316945) (lf 114912858316945)) (node (lf 1958097) (lf 1153055659991761012) (lf 1958097) (lf 1958097))) (node (node (lf 6509813785) (lf 900827138461597726) (lf 9003056033251550101540) (lf 6509813785)) (node (lf 105015911276715) (lf 7600833261072361553944) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288981) (lf 1008906380411404342) (lf 6510288981) (lf 6510288981)) (node (lf 17114816699) (lf 7674674271766769500168) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 79791760605864921497911300) (lf 3162411) (lf 1044936275599491084) (lf 79791760605864921497911300)) (node (lf 129205167055019) (lf 102265521143866) (lf 7010609522600271380530) (lf 129205167055019)) (node (lf 125907840344261) (lf 7822239229252087496734) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 950340894362599432) (lf 1925351) (lf 1925351))) (node (node (lf 96217938911367) (lf 3490139) (lf 8560136005003482988558) (lf 96217938911367)) (node (lf 11745435793) (lf 7822104113566684741648) (lf 9445777904215524180028) (lf 11745435793)) (node (lf 59928551661581) (lf 8265060171711282511912) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 1062965521945559082) (lf 16846266603) (lf 16846266603))) (node (node (lf 3825410057) (lf 918841536031588368) (lf 9002758795676143108132) (lf 3825410057)) (node (lf 100617327796375) (lf 900799098364952592) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101206673) (lf 8264979110216524578862) (lf 15101206673) (lf 15101206673)) (node (lf 16577880243) (lf 8781289765007005958152) (lf 16577880243) (lf 16577880243))) (node (node (lf 1351717) (lf 878296496611885096) (lf 9445534697741017825318) (lf 1351717)) (node (lf 8389107771) (lf 7822257240352062128152) (lf 8389107771) (lf 8389107771)) (node (lf 778333) (lf 8265069188806141919290) (lf 778333) (lf 778333)) (node (lf 115457138711701987074490430) (lf 8560145008904202862600) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))))) (node (node (node (node (node (lf 90117) (lf 140204578824383) (lf 9445615746041636225032) (lf 90117)) (node (lf 8412490009117514285188) (lf 819749701120606252) (lf 9445561719338782097446) (lf 8412490009117514285188)) (node (lf 12685107373) (lf 7527172385566955733016) (lf 12685107373) (lf 12685107373)) (node (lf 680011) (lf 1008908579166224442) (lf 680011) (lf 680011))) (node (node (lf 110510650499207) (lf 3457325) (lf 855787287454646284) (lf 110510650499207)) (node (lf 8633913990596238000266) (lf 918844286085726280) (lf 7674701316454277955634) (lf 8633913990596238000266)) (node (lf 8412670172896167502018) (lf 7379535385880762466334) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 1004403881100640264) (lf 1925315) (lf 1925315))) (node (node (lf 7600842263877932630150) (lf 3473761) (lf 8707718964792682594318) (lf 7600842263877932630150)) (node (lf 1417361) (lf 6198817656675055681552) (lf 9445831947411052724284) (lf 1417361)) (node (lf 130305886871749) (lf 9371873823335123632168) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 950360688390766642) (lf 16040943787) (lf 16040943787))) (node (node (lf 119307280490633) (lf 89619862323216) (lf 7010528450110397169700) (lf 119307280490633)) (node (lf 9076653869361651925142) (lf 8265060158517142978576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990867) (lf 900815591039369262) (lf 1990867) (lf 1990867)) (node (lf 66528306159701) (lf 6789068426640514777096) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 1335443) (lf 8658067553) (lf 855761998686830604) (lf 1335443)) (node (lf 8486285992611741450374) (lf 878301994572759086) (lf 9445804913718660546598) (lf 8486285992611741450374)) (node (lf 34638576082975) (lf 8265096191712208519192) (lf 34638576082975) (lf 34638576082975)) (node (lf 1728667) (lf 8265096218100487585864) (lf 1728667) (lf 1728667))) (node (node (lf 1138699) (lf 3244351) (lf 1153035862406725644) (lf 1138699)) (node (lf 15906218155) (lf 1008918479804039244) (lf 8707709980683172020280) (lf 15906218155)) (node (lf 57729259986953) (lf 8265060166213724373022) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906709733) (lf 122608163454988) (lf 15906709733) (lf 15906709733))) (node (node (lf 114908697059465) (lf 3309933) (lf 6936714443421567451156) (lf 114908697059465)) (node (lf 8929061901273685835922) (lf 7527028265980833103888) (lf 8707908152260916215888) (lf 8929061901273685835922)) (node (lf 100949364644899552838074382) (lf 783720901484331052) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 1098994319904112696) (lf 1957999) (lf 1957999))) (node (node (lf 1532059) (lf 878301993096364056) (lf 8560118002699601379364) (lf 1532059)) (node (lf 8120639529) (lf 1143993478646005776) (lf 8120639529) (lf 8120639529)) (node (lf 9003002018649834406036) (lf 95665834098734) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523817079) (lf 9445471630853560107016) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 13221568645) (lf 3178765) (lf 855774093314916364) (lf 13221568645)) (node (lf 92919941079177) (lf 1144021519413788718) (lf 8781496949281563050026) (lf 92919941079177)) (node (lf 140200551768223) (lf 8264898036627138740254) (lf 140200551768223) (lf 140200551768223)) (node (lf 1810645) (lf 954875279242330188) (lf 1810645) (lf 1810645))) (node (node (lf 81000834017446539126980612) (lf 3424585) (lf 7674584203072756809742) (lf 81000834017446539126980612)) (node (lf 34637770711055) (lf 116559172272212) (lf 8781695115361749106744) (lf 34637770711055)) (node (lf 114912455598217) (lf 86869741076510) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040927463) (lf 1153044110086504468) (lf 16040927463) (lf 16040927463))) (node (node (lf 5704425477) (lf 3187075) (lf 6936804515414115024916) (lf 5704425477)) (node (lf 7852204053) (lf 6715398548333900709904) (lf 7852204053) (lf 7852204053)) (node (lf 53331750395977) (lf 7822320301741961707564) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718383) (lf 1153037516237963332) (lf 17114718383) (lf 17114718383))) (node (node (lf 86441664369572064459407374) (lf 1144003925751349272) (lf 9445588739837034741796) (lf 86441664369572064459407374)) (node (lf 67624059232307) (lf 7379454317788934766616) (lf 67624059232307) (lf 67624059232307)) (node (lf 1777815) (lf 7600977392753112088630) (lf 1777815) (lf 1777815)) (node (lf 113643749955258445950812216) (lf 9002776794681489833992) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 11208417415) (lf 3244321) (lf 1062942977795899404) (lf 11208417415)) (node (lf 25841543503883) (lf 900822190994817082) (lf 9003074050948594499626) (lf 25841543503883)) (node (lf 614467) (lf 6862972508620426952734) (lf 614467) (lf 614467)) (node (lf 1153045214564942032) (lf 1008922872817385556) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 87420906365067) (lf 3375445) (lf 9445498655749859262478) (lf 87420906365067)) (node (lf 105015105904807) (lf 139648916504700) (lf 8781532987974186729532) (lf 105015105904807)) (node (lf 13758980235) (lf 7822239234749645635624) (lf 13758980235) (lf 13758980235)) (node (lf 15638257865) (lf 950352991003951142) (lf 15638257865) (lf 15638257865))) (node (node (lf 12282175639) (lf 684626312694005776) (lf 9445777882225291624468) (lf 12282175639)) (node (lf 105015777091763) (lf 7379535378184181071888) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085573265) (lf 954857687324721196) (lf 123709085573265) (lf 123709085573265)) (node (lf 1941713) (lf 855758700151930888) (lf 1941713) (lf 1941713))) (node (node (lf 6509764625) (lf 1008893184392323102) (lf 9003083054849314373668) (lf 6509764625)) (node (lf 7010609527555859234970) (lf 9371720692151699734552) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8120967257) (lf 7600959380553625829434) (lf 8120967257) (lf 8120967257)) (node (lf 68727329366077) (lf 9445561702846107680776) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1106053) (lf 9445881521099197104318) (lf 9002947931467330224136) (lf 1106053)) (node (lf 30239724216359) (lf 900827139401121836) (lf 8707709970787567370278) (lf 30239724216359)) (node (lf 4228341807) (lf 900803496411463704) (lf 4228341807) (lf 4228341807)) (node (lf 1007643) (lf 1144016568390189114) (lf 1007643) (lf 1007643))) (node (node (lf 84122371432581) (lf 3391797) (lf 1062952873400696844) (lf 84122371432581)) (node (lf 24741897609229) (lf 954873085252239432) (lf 9445615769131380408370) (lf 24741897609229)) (node (lf 8412670172895966150788) (lf 837756400163045406) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1597603) (lf 1044951121154342920) (lf 1597603) (lf 1597603))) (node (node (lf 1187857) (lf 3162467) (lf 8781587005880947834894) (lf 1187857)) (node (lf 3959873587) (lf 6862900443329807499280) (lf 9445777905315035807806) (lf 3959873587)) (node (lf 8707854109071898132676) (lf 1008898683830009896) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 1044951123972915250) (lf 1941613) (lf 1941613))) (node (node (lf 972861642219094152) (lf 79173159247888) (lf 8781415881189735350308) (lf 972861642219094152)) (node (lf 1515577) (lf 7822347307946563190800) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632900) (lf 7822338317239982850094) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389599349) (lf 9445399573259522048008) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 872488965) (lf 3187075) (lf 1071934784021839884) (lf 872488965)) (node (lf 31338833174565) (lf 900827139535339566) (lf 9002812842170206535722) (lf 31338833174565)) (node (lf 69823216672799) (lf 1008889887468552216) (lf 69823216672799) (lf 69823216672799)) (node (lf 9224371956932425629850) (lf 1008916275747618888) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 2885804043) (lf 3440961) (lf 1153049056546455564) (lf 2885804043)) (node (lf 12684992677) (lf 1144026468625399884) (lf 9002866893062316474424) (lf 12684992677)) (node (lf 57729259970569) (lf 7822347315643144585246) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 129756532932620) (lf 16443613413) (lf 16443613413))) (node (node (lf 1204243) (lf 3244399) (lf 9445471637450629873684) (lf 1204243)) (node (lf 7852204083) (lf 756683910288834576) (lf 9003083079038570184784) (lf 7852204083)) (node (lf 8781650092566125297862) (lf 8264961094718503436332) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503584176538450182222) (lf 1044951124644003900) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 12550627475) (lf 900827138058944536) (lf 9445561718239270469668) (lf 12550627475)) (node (lf 8120639513) (lf 6420178589958019465240) (lf 8120639513) (lf 8120639513)) (node (lf 778329) (lf 7527109351664846848054) (lf 778329) (lf 778329)) (node (lf 17114783987) (lf 7674593206973476683784) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1105927) (lf 3326221) (lf 1062939679260966924) (lf 1105927)) (node (lf 12416524453) (lf 900827140072210486) (lf 7674728333653995716650) (lf 12416524453)) (node (lf 1144019321196232862) (lf 6420241643651337650206) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1040479) (lf 1008918475039309900) (lf 1040479) (lf 1040479))) (node (node (lf 1171471) (lf 3391821) (lf 9002749776382260445198) (lf 1171471)) (node (lf 11142328850567594852366) (lf 1144030864524427348) (lf 9003074058645175894072) (lf 11142328850567594852366)) (node (lf 128107132035209) (lf 6862963506918730334248) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911015) (lf 950360687451242532) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268876933) (lf 3416479) (lf 8707691946493453205524) (lf 10268876933)) (node (lf 7852040213) (lf 8264925050528321617936) (lf 7852040213) (lf 7852040213)) (node (lf 12396576851988690042896) (lf 9371846803936382615596) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17248936173) (lf 1153049062116687976) (lf 17248936173) (lf 17248936173))) (node (node (lf 999886538786652302) (lf 783715955963707422) (lf 8560226089090658467876) (lf 999886538786652302)) (node (lf 105016045559987) (lf 756688308603781144) (lf 105016045559987) (lf 105016045559987)) (node (lf 1827015) (lf 918834387863830582) (lf 1827015) (lf 1827015)) (node (lf 2056315) (lf 7674647250169005228040) (lf 2056315) (lf 2056315)))) (node (node (node (lf 22541129293831) (lf 3309861) (lf 828760191729549324) (lf 22541129293831)) (node (lf 90068884478223274941366282) (lf 927848738104918074) (lf 6936804531906789441586) (lf 90068884478223274941366282)) (node (lf 1613893) (lf 8264925058224903012382) (lf 1613893) (lf 1613893)) (node (lf 942187) (lf 1144030862041350228) (lf 942187) (lf 942187))) (node (node (lf 96216999387271) (lf 3490133) (lf 7674674275065304383502) (lf 96216999387271)) (node (lf 131403384971407) (lf 6346364587667236257808) (lf 8707800054874742849596) (lf 131403384971407)) (node (lf 8634004080183119200394) (lf 7527172394363048755240) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638012073) (lf 950357389318963242) (lf 15638012073) (lf 15638012073))) (node (node (lf 12282224791) (lf 878288798419763216) (lf 6272640672762163413028) (lf 12282224791)) (node (lf 105015777091751) (lf 837748703581650960) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912724066449) (lf 9371954890327439704108) (lf 114912724066449) (lf 114912724066449)) (node (lf 2105553) (lf 1152996279987568648) (lf 2105553) (lf 2105553))) (node (node (lf 303139) (lf 89620801847326) (lf 6936741474914936373286) (lf 303139)) (node (lf 9224218816401005428890) (lf 783709906099617816) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8120901657) (lf 900822188377571386) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672121417788) (lf 8560136001704948105224) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 1597573) (lf 70927023841401) (lf 9445777875628221857800) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 1008900885470511148) (lf 9445615762534310641702) (lf 88859811120682653817520134)) (node (lf 4228309023) (lf 7822338305145354944536) (lf 4228309023) (lf 4228309023)) (node (lf 1810635) (lf 918844283200045128) (lf 1810635) (lf 1810635))) (node (node (lf 110512261177481) (lf 3359031) (lf 1062953972912341004) (lf 110512261177481)) (node (lf 59926403964941) (lf 109964249989192) (lf 9003074055346641010738) (lf 59926403964941)) (node (lf 15503794375) (lf 7600959365160463040542) (lf 15503794375) (lf 15503794375)) (node (lf 7852597349) (lf 116008409006092) (lf 7852597349) (lf 7852597349))) (node (node (lf 1140973577) (lf 3178857) (lf 8781695092272004923406) (lf 1140973577)) (node (lf 102816619585683) (lf 7822131135164449013776) (lf 8707800059272789360708) (lf 102816619585683)) (node (lf 1062970472097464516) (lf 6715398563727063498796) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13429720636300764741676) (lf 1153037515030003762) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 972878684850651272) (lf 1144021517400522768) (lf 6936777502612443775012) (lf 972878684850651272)) (node (lf 3825655849) (lf 8265096187314162008080) (lf 3825655849) (lf 3825655849)) (node (lf 134704738771141) (lf 927837188803641390) (lf 134704738771141) (lf 134704738771141)) (node (lf 134706416615636) (lf 6789140484234552836104) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 1409392645) (lf 3293443) (lf 828743699054886924) (lf 1409392645)) (node (lf 57728185999399) (lf 954870335063883822) (lf 8560118005998136262698) (lf 57728185999399)) (node (lf 105015911309471) (lf 1143997876692516888) (lf 105015911309471) (lf 105015911309471)) (node (lf 8389402717) (lf 1144024264971583560) (lf 8389402717) (lf 8389402717))) (node (node (lf 13624270987) (lf 3547567) (lf 1153052355081388044) (lf 13624270987)) (node (lf 1062952877763674276) (lf 1008919579315667022) (lf 8707746009480191049784) (lf 1062952877763674276)) (node (lf 99135754527527676485877768) (lf 9371873817837565493278) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547813) (lf 140752454680588) (lf 16443547813) (lf 16443547813))) (node (node (lf 10403094675) (lf 3252619) (lf 6789167512429386874900) (lf 10403094675)) (node (lf 3422855189) (lf 6715389541134645952528) (lf 9003074085033454960744) (lf 3422855189)) (node (lf 8781650092016033906830) (lf 7379535393577343860780) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503584176538181550126) (lf 1153024867290472508) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12617728148) (lf 927848735823216664) (lf 8560136017098110894116) (lf 12617728148)) (node (lf 12416630936) (lf 7600770210677578252312) (lf 12416630936) (lf 12416630936)) (node (lf 974931) (lf 9371783759039157452854) (lf 974931) (lf 974931)) (node (lf 16577781943) (lf 9002758780282980319240) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4765048839) (lf 3326223) (lf 828753594659684364) (lf 4765048839)) (node (lf 128105521160357) (lf 954863187500105782) (lf 8560226092389193351210) (lf 128105521160357)) (node (lf 8657559613) (lf 7527046288075924013086) (lf 8657559613) (lf 8657559613)) (node (lf 2089183) (lf 1144026463994871884) (lf 2089183) (lf 2089183))) (node (node (lf 43433863553039) (lf 3408207) (lf 9002758783581515202574) (lf 43433863553039)) (node (lf 11745452175) (lf 123156242071648) (lf 7231979464182001549372) (lf 11745452175)) (node (lf 8560262138234951729288) (lf 7822194198753371848744) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 950367284521107492) (lf 1908841) (lf 1908841))) (node (node (lf 954846693886673028) (lf 3359103) (lf 8707709960891962720276) (lf 954846693886673028)) (node (lf 1499191) (lf 7379517363785671557136) (lf 1499191) (lf 1499191)) (node (lf 114912858317001) (lf 918828890305691692) (lf 114912858317001) (lf 114912858317001)) (node (lf 1958121) (lf 1153051261945249900) (lf 1958121) (lf 1958121))) (node (node (lf 8191210140077751713934) (lf 837759151492251678) (lf 9445669804630327558180) (lf 8191210140077751713934)) (node (lf 103916399648923) (lf 6862963498122637312024) (lf 103916399648923) (lf 103916399648923)) (node (lf 2023575) (lf 954863184614424630) (lf 2023575) (lf 2023575)) (node (lf 8523833403) (lf 6936804508817045258248) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 40134926082057) (lf 3227943) (lf 855785088431357964) (lf 40134926082057)) (node (lf 102815948431499) (lf 1008913531397734458) (lf 8707691962986127622194) (lf 102815948431499)) (node (lf 97926681115941660810297348) (lf 6863008537417445982238) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 1144037459111149664) (lf 1990885) (lf 1990885))) (node (node (lf 113811198713999) (lf 3490135) (lf 9445561706144642564110) (lf 113811198713999)) (node (lf 11745468585) (lf 7379382255796850196496) (lf 8707908141265799938108) (lf 11745468585)) (node (lf 59928820162629) (lf 900812292504485928) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742763) (lf 950367284923760682) (lf 7315742763) (lf 7315742763))) (node (node (lf 1677893641) (lf 837759150552727568) (lf 8560036937906308562980) (lf 1677893641)) (node (lf 135802102669479) (lf 7600959357463881646096) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101206729) (lf 6863008546213539004462) (lf 15101206729) (lf 15101206729)) (node (lf 16577896691) (lf 6936615357632695353352) (lf 16577896691) (lf 16577896691))) (node (node (lf 1368227) (lf 1144003926154002462) (lf 7010564480006927826982) (lf 1368227)) (node (lf 4094124077) (lf 819738703118647320) (lf 4094124077) (lf 4094124077)) (node (lf 15101272265) (lf 918836586618650682) (lf 15101272265) (lf 15101272265)) (node (lf 115457138711704186634747998) (lf 9445579717244617195528) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 1597575) (lf 8658083961) (lf 738668406630367244) (lf 1597575)) (node (lf 127005875314855) (lf 94568939749420) (lf 8781695105466144456742) (lf 127005875314855)) (node (lf 8523341855) (lf 9371864807339775852568) (lf 8523341855) (lf 8523341855)) (node (lf 2056415) (lf 8265069196502723313736) (lf 2056415) (lf 2056415))) (node (node (lf 7379454313395251101828) (lf 3359035) (lf 1044949469739221004) (lf 7379454313395251101828)) (node (lf 59927477723149) (lf 927853686511222860) (lf 7010609525898806263864) (lf 59927477723149)) (node (lf 8486430125394151096454) (lf 900806795214782494) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693605) (lf 116009885581324) (lf 7315693605) (lf 7315693605))) (node (node (lf 44531361882121) (lf 3342697) (lf 9445804900524521013262) (lf 44531361882121)) (node (lf 837769598262853778) (lf 9371657637358869921808) (lf 9003074065242245660740) (lf 837769598262853778)) (node (lf 100949364644900102929465414) (lf 7600842279266732589100) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676941) (lf 936849883133509688) (lf 15906676941) (lf 15906676941))) (node (node (lf 10404224882845061103626) (lf 878296495538143256) (lf 6936804524210208047140) (lf 10404224882845061103626)) (node (lf 66524279136281) (lf 1008885489422041104) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510330671253) (lf 954858786567913518) (lf 121510330671253) (lf 121510330671253)) (node (lf 134706416615636) (lf 8560027915313891016712) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 4630683653) (lf 3211529) (lf 765702099425329164) (lf 4630683653)) (node (lf 57727112224777) (lf 1008913530592428078) (lf 7010609518202224869418) (lf 57727112224777)) (node (lf 140200551866527) (lf 6715371534432717832222) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305045) (lf 927853681478058060) (lf 15101305045) (lf 15101305045))) (node (node (lf 42332338626571) (lf 3293509) (lf 9002677718788222386190) (lf 42332338626571)) (node (lf 61026049810471) (lf 113262784905294) (lf 8707800052675719594040) (lf 61026049810471)) (node (lf 114912455614601) (lf 9371900839435329765406) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944167) (lf 950360686377500692) (lf 7449944167) (lf 7449944167))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7674647256766074994708) (lf 7748434236364146507923)) (node (lf 4094107669) (lf 8264916043329066860560) (lf 9445804952201567518828) (lf 4094107669)) (node (lf 44535523155985) (lf 837764097012875308) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114718439) (lf 950373883738456132) (lf 17114718439) (lf 17114718439))) (node (node (lf 120958896783508) (lf 89620399194136) (lf 9445579732637779984420) (lf 120958896783508)) (node (lf 34638710399027) (lf 711652312329994264) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777875) (lf 8265042165009354391606) (lf 1777875) (lf 1777875)) (node (lf 66528306077753) (lf 7231889363602151653384) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13355786375) (lf 3522841) (lf 846770192460890124) (lf 13355786375)) (node (lf 15637749897) (lf 107214598504502) (lf 8707908131370195288106) (lf 15637749897)) (node (lf 1056829) (lf 774706005379743774) (lf 1056829) (lf 1056829)) (node (lf 106390194929471084095537232) (lf 1008919574550937678) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 81604190059559036492267526) (lf 3211601) (lf 7674611224670521081870) (lf 81604190059559036492267526)) (node (lf 16040452263) (lf 10939760760) (lf 9445588753031174275132) (lf 16040452263)) (node (lf 5302231115) (lf 9371720700947792756776) (lf 5302231115) (lf 5302231115)) (node (lf 13282128667113555558440) (lf 1098994318561935396) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3691241495) (lf 3473791) (lf 9445615752638705991700) (lf 3691241495)) (node (lf 93694038668630720082395158) (lf 8264961079325340647440) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709085573321) (lf 927836089292013612) (lf 123709085573321) (lf 123709085573321)) (node (lf 17248919785) (lf 738665108095467528) (lf 17248919785) (lf 17248919785))) (node (node (lf 253969) (lf 918841536971112478) (lf 9445777891021384646692) (lf 253969)) (node (lf 105015911211163) (lf 7822194189957278826520) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385289) (lf 9371954895824997842998) (lf 5973385289) (lf 5973385289)) (node (lf 16846315707) (lf 8560117987306438590472) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 79791760605869319544422404) (lf 3195179) (lf 1062950674377408524) (lf 79791760605869319544422404)) (node (lf 129205167022219) (lf 107214866972730) (lf 8560136024794692288562) (lf 129205167022219)) (node (lf 125908377215173) (lf 8264961087021922041886) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 950349690455752712) (lf 1990887) (lf 1990887))) (node (node (lf 113810124955783) (lf 3318163) (lf 8707709957593427836942) (lf 113810124955783)) (node (lf 1433769) (lf 8264825971336519286800) (lf 8781713131959281877052) (lf 1433769)) (node (lf 100344827939109294114947140) (lf 918826691014000680) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 1071972721200316458) (lf 15906726091) (lf 15906726091))) (node (node (lf 84628054252196339615170568) (lf 1008885487810928656) (lf 9445480653445977653284) (lf 84628054252196339615170568)) (node (lf 135801968418983) (lf 900799098633388048) (lf 135801968418983) (lf 135801968418983)) (node (lf 8265082710607389065360) (lf 9371783754641110941742) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16846315699) (lf 9002650693891923230728) (lf 16846315699) (lf 16846315699))) (node (node (lf 3020234789) (lf 1008898686447255592) (lf 6936804525309719674918) (lf 3020234789)) (node (lf 499757) (lf 8264979098121896673304) (lf 499757) (lf 499757)) (node (lf 761939) (lf 927843786141843514) (lf 761939) (lf 761939)) (node (lf 141304358985919) (lf 9445588724443871952904) (lf 141304358985919) (lf 141304358985919)))))) (node (node (node (node (node (lf 90119) (lf 140204310388927) (lf 8560226073697495678984) (lf 90119)) (node (lf 1026913085091496068) (lf 878301994438541356) (lf 7231970444888118886438) (lf 1026913085091496068)) (node (lf 12685099180) (lf 7600959361861928157208) (lf 12685099180) (lf 12685099180)) (node (lf 1007699) (lf 1008908579434659898) (lf 1007699) (lf 1007699))) (node (node (lf 92919001325703) (lf 3359023) (lf 882808885621522444) (lf 92919001325703)) (node (lf 8633913991695749628042) (lf 918844288233209928) (lf 8707718984583891894322) (lf 8633913991695749628042)) (node (lf 7822338331541218279556) (lf 7527109338470707314718) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 950367282642059272) (lf 1925283) (lf 1925283))) (node (node (lf 7600842271574581174410) (lf 3490145) (lf 9445588727742406836238) (lf 7600842271574581174410)) (node (lf 1384593) (lf 6346391609265000529936) (lf 7674728344649111994430) (lf 1384593)) (node (lf 121510062301381) (lf 8265096200508301541416) (lf 121510062301381) (lf 121510062301381)) (node (lf 16846250155) (lf 1004403883919212594) (lf 16846250155) (lf 16846250155))) (node (node (lf 119309428007061) (lf 79172890812432) (lf 7674611236765148987428) (lf 119309428007061)) (node (lf 9076626847213796245654) (lf 918813496874467344) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728659) (lf 900815591307804718) (lf 1728659) (lf 1728659)) (node (lf 8121131123) (lf 6936642379230459625480) (lf 8121131123) (lf 8121131123)))) (node (node (node (lf 1597587) (lf 8658034785) (lf 936826793187459084) (lf 1597587)) (node (lf 8486322021408760414342) (lf 837765199141748782) (lf 9445831935316424818726) (lf 8486322021408760414342)) (node (lf 69823216705583) (lf 954846691940007960) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056395) (lf 954873080219074632) (lf 2056395) (lf 2056395))) (node (node (lf 1006739467) (lf 3350935) (lf 1062977062656868364) (lf 1006739467)) (node (lf 103915460059301) (lf 112163273244748) (lf 8781496956978144444472) (lf 103915460059301)) (node (lf 57729796874309) (lf 918821193455861790) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 116011630624780) (lf 16443580645) (lf 16443580645))) (node (node (lf 14026940559) (lf 3342701) (lf 7674584206371291693076) (lf 14026940559)) (node (lf 4094107699) (lf 7600815242275805528080) (lf 8781695128555888640080) (lf 4094107699)) (node (lf 131405666967695) (lf 9371729710346070769708) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438324271) (lf 1099000916973879352) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10671579283) (lf 837759151089598488) (lf 8707691955289546227748) (lf 10671579283)) (node (lf 8120639513) (lf 1143993478646038544) (lf 8120639513) (lf 8120639513)) (node (lf 9002984002601856041108) (lf 1144009971320422446) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147495) (lf 6567788562548890320904) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 11074183301) (lf 3195149) (lf 882795691481792524) (lf 11074183301)) (node (lf 12416524455) (lf 837769597188259894) (lf 9445579735936314867754) (lf 12416524455)) (node (lf 860289795624386718) (lf 756691606870229022) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1810637) (lf 954875279510765644) (lf 1810637) (lf 1810637))) (node (node (lf 9887797121270329483274) (lf 3457353) (lf 8560027918612425900046) (lf 9887797121270329483274)) (node (lf 61027123585063) (lf 116561319755860) (lf 9003056044246666379320) (lf 61027123585063)) (node (lf 128107668906181) (lf 1144001175227400222) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 950352990869733412) (lf 15638257863) (lf 15638257863))) (node (node (lf 10268876947) (lf 3219847) (lf 7010591491709087449108) (lf 10268876947)) (node (lf 4093943829) (lf 6862972500923845558288) (lf 4093943829) (lf 4093943829)) (node (lf 44535388905489) (lf 8265042159511796252716) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040714415) (lf 1044951125986181200) (lf 16040714415) (lf 16040714415))) (node (node (lf 87421577519247) (lf 1144021517937393688) (lf 7674728330355460833316) (lf 87421577519247)) (node (lf 34638576115755) (lf 7822176175558769311768) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728711) (lf 7822338321638029361206) (lf 1728711) (lf 1728711)) (node (lf 113643491687329514818043960) (lf 9445498652451324379144) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 13356032135) (lf 3178789) (lf 1071950177184858124) (lf 13356032135)) (node (lf 58827026571307) (lf 900827140340645946) (lf 9445795908718429044778) (lf 58827026571307)) (node (lf 1614019) (lf 7379481342685233922078) (lf 1614019) (lf 1614019)) (node (lf 1153045214564909264) (lf 1008922873085821012) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 96216999387275) (lf 3391829) (lf 6789203537927871021070) (lf 96216999387275)) (node (lf 96218744414351) (lf 139651063988348) (lf 9002893916859104002108) (lf 96218744414351)) (node (lf 15772278987) (lf 8264961092519480180776) (lf 15772278987) (lf 15772278987)) (node (lf 15638257833) (lf 950362886608748582) (lf 15638257833) (lf 15638257833))) (node (node (lf 10671546515) (lf 878285499884830736) (lf 9003074038853966594068) (lf 10671546515)) (node (lf 101717107957927) (lf 7527109330774125920272) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027448465) (lf 9371900847131911159852) (lf 14027448465) (lf 14027448465)) (node (lf 17248886993) (lf 882780298318807048) (lf 17248886993) (lf 17248886993))) (node (node (lf 794649) (lf 1008895937332641822) (lf 9445804912619148918820) (lf 794649)) (node (lf 9224227824150620029098) (lf 7527055291976643887128) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288921) (lf 7822320309438543102010) (lf 6510288921) (lf 6510288921)) (node (lf 114852675792889672658419804) (lf 7010609499510527197192) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 1138821) (lf 9445881518900173848766) (lf 9445669789237164769288) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 927848737165393964) (lf 8781496947082539794470) (lf 88858040197222780681601030)) (node (lf 4228341791) (lf 900803496679899160) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608356753915930) (lf 7600977402648716738632) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 110511187370117) (lf 3424565) (lf 1071960072789655564) (lf 110511187370117)) (node (lf 59926403964965) (lf 1008916278633300040) (lf 9002947954557074407474) (lf 59926403964965)) (node (lf 1630279) (lf 837756400431480862) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 1062965519663857672) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9346855575561) (lf 3195235) (lf 9002947934765865107470) (lf 9346855575561)) (node (lf 3691405331) (lf 7379409277394614468624) (lf 9003074061943710777406) (lf 3691405331)) (node (lf 990906280989769924) (lf 9371954888128416448552) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 68726792233005) (lf 1062965522482430002) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 972878684850667668) (lf 107212048400400) (lf 9002776810074652622884) (lf 972878684850667668)) (node (lf 466999) (lf 8265069165716397735952) (lf 466999) (lf 466999)) (node (lf 102762089264516544363790356) (lf 8265060175009817395246) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121131093) (lf 6125057697579801018376) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1409359877) (lf 3195139) (lf 1098956382188716044) (lf 1409359877)) (node (lf 22542605918217) (lf 918841538044854318) (lf 9445534699940041080874) (lf 22542605918217)) (node (lf 69823216607263) (lf 1008889887736987672) (lf 69823216607263) (lf 69823216607263)) (node (lf 1810525) (lf 1008916276016054344) (lf 1810525) (lf 1810525))) (node (node (lf 5033287691) (lf 3473729) (lf 1071986461069115404) (lf 5033287691)) (node (lf 15906218149) (lf 954876381639639118) (lf 9445588750832151019576) (lf 15906218149)) (node (lf 57729796874249) (lf 8265069173412979130398) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 129757338238988) (lf 15906676933) (lf 15906676933))) (node (node (lf 3422724115) (lf 3309935) (lf 6789149498030877360148) (lf 3422724115)) (node (lf 4094058533) (lf 756683910557270032) (lf 9445804936808404729936) (lf 4094058533)) (node (lf 8191291231262545068174) (lf 819749698234925100) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13503584176538450182190) (lf 1062965523153518652) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 12550627467) (lf 918823944382414872) (lf 7010609514903689986084) (lf 12550627467)) (node (lf 101717107875993) (lf 6862900447727854010392) (lf 101717107875993) (lf 101717107875993)) (node (lf 729159) (lf 7822257256844736544822) (lf 729159) (lf 729159)) (node (lf 16577880247) (lf 8560036922513145774088) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1006706695) (lf 3162383) (lf 1071946878649925644) (lf 1006706695)) (node (lf 11342749833) (lf 918841538581725238) (lf 8560172049193664806954) (lf 11342749833)) (node (lf 1144019320927797406) (lf 6715389548831227346974) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 778271) (lf 9371954907919625748556) (lf 778271) (lf 778271))) (node (node (lf 43431850270727) (lf 3457357) (lf 9445471634152094990350) (lf 43431850270727)) (node (lf 11142328850567594819598) (lf 1144030866671910996) (lf 9445795916415010439224) (lf 11142328850567594819598)) (node (lf 8560262142083443769540) (lf 7379472340983537303592) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781927) (lf 1004403882979688484) (lf 16577781927) (lf 16577781927))) (node (node (lf 14295441557) (lf 3441021) (lf 9002839851673342902292) (lf 14295441557)) (node (lf 11363716799950966112292) (lf 783705508053106704) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 12396644407632502292496) (lf 7600977387255553949740) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16040960209) (lf 1153049062921994344) (lf 16040960209) (lf 16040960209))) (node (node (lf 999903581552459926) (lf 878297595452440606) (lf 8707800041680603316260) (lf 999903581552459926)) (node (lf 105016045559979) (lf 9371702677753190219800) (lf 105016045559979) (lf 105016045559979)) (node (lf 1826967) (lf 9371864823832450269238) (lf 1826967) (lf 1826967)) (node (lf 8523849851) (lf 8560090965708674318344) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 22541666230281) (lf 3326245) (lf 1098976173398310924) (lf 22541666230281)) (node (lf 90068884532266470469812234) (lf 954865386523361338) (lf 7010591508201761865778) (lf 90068884532266470469812234)) (node (lf 46734412161093) (lf 783713204634501150) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 1144030862041382996) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 113809185431687) (lf 3539285) (lf 8560117990604973473806) (lf 113809185431687)) (node (lf 105015105872015) (lf 6420151563962208682000) (lf 8781587031169715273788) (lf 105015105872015)) (node (lf 1679437) (lf 7600959370658021179432) (lf 1679437) (lf 1679437)) (node (lf 1049465172316979368) (lf 950360687853895722) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12282159239) (lf 878297594512916496) (lf 6789149506826970382372) (lf 12282159239)) (node (lf 105015777091735) (lf 837748703850086416) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101206733) (lf 94566322470956) (lf 15101206733) (lf 15101206733)) (node (lf 1153052362330144976) (lf 6051171642093026263048) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 319523) (lf 107212987891742) (lf 9445498668943998795814) (lf 319523)) (node (lf 9224227823600260169882) (lf 7379517368183718068248) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272277) (lf 9371846811632964010042) (lf 15101272277) (lf 15101272277)) (node (lf 114852675792886373586534460) (lf 8707709954294892953608) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 1138823) (lf 70927023841377) (lf 9445795890026731372552) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 1008913530458210348) (lf 8560226090190170095654) (lf 88859811120685952352403462)) (node (lf 8523341879) (lf 8265060162915189489688) (lf 8523341879) (lf 8523341879)) (node (lf 2056413) (lf 918844283468480584) (lf 2056413) (lf 2056413))) (node (node (lf 110512261243017) (lf 3408183) (lf 1153025966801928204) (lf 110512261243017)) (node (lf 33538124849165) (lf 109964250021960) (lf 9445795913116475555890) (lf 33538124849165)) (node (lf 13490512007) (lf 7822320294045380313118) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 116009482878988) (lf 7047258181) (lf 7047258181))) (node (node (lf 44531361898505) (lf 3211625) (lf 9003056021156922195982) (lf 44531361898505)) (node (lf 133603213631667) (lf 8264852992934283558928) (lf 9002947964452679057476) (lf 133603213631667)) (node (lf 1062970472298815684) (lf 6862972516317008347180) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 110016824868412175078228012) (lf 1153044112099770418) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1269787) (lf 734173610880778264) (lf 7674647265562168016932) (lf 1269787)) (node (lf 3825655833) (lf 954842293893496848) (lf 3825655833) (lf 3825655833)) (node (lf 119311307415701) (lf 927837189072076846) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443654372) (lf 6936714436824497684488) (lf 16443654372) (lf 16443654372)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 1098959680723648524) (lf 2483134469)) (node (lf 57727112241161) (lf 1008901980485435427) (lf 8707691958588081111082) (lf 57727112241161)) (node (lf 140200551866551) (lf 1143997876692549656) (lf 140200551866551) (lf 140200551866551)) (node (lf 6241820749) (lf 1144024264971616328) (lf 6241820749) (lf 6241820749))) (node (node (lf 11476885643) (lf 3178821) (lf 1153055653616320524) (lf 11476885643)) (node (lf 1433647) (lf 113260637388878) (lf 9002893914660080746552) (lf 1433647)) (node (lf 114912455614661) (lf 8265096195010743402526) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 950352989393338382) (lf 15369543845) (lf 15369543845))) (node (node (lf 12013707411) (lf 3375481) (lf 9445498659048394145812) (lf 12013707411)) (node (lf 7852154917) (lf 6862963493724590800912) (lf 9445795942803289505896) (lf 7852154917)) (node (lf 1712209) (lf 7527109346167288709164) (lf 1712209) (lf 1712209)) (node (lf 17114718443) (lf 1153037515701092412) (lf 17114718443) (lf 17114718443))) (node (node (lf 14765211796) (lf 954870333587488792) (lf 8707709969688055742500) (lf 14765211796)) (node (lf 101717040758936) (lf 7822131139562495524888) (lf 101717040758936) (lf 101717040758936)) (node (lf 974919) (lf 7527172402059630149686) (lf 974919) (lf 974919)) (node (lf 1144050111280365750) (lf 9445480638052814864392) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 9597689991) (lf 3375385) (lf 846767993437601804) (lf 9597689991)) (node (lf 128104447385737) (lf 954870335600754742) (lf 8707800044979138199594) (lf 128104447385737)) (node (lf 516153) (lf 7600833264370896437278) (lf 516153) (lf 516153)) (node (lf 1826975) (lf 8265096221399022469198) (lf 1826975) (lf 1826975))) (node (node (lf 43432789794827) (lf 3440975) (lf 9445480641351349747726) (lf 43432789794827)) (node (lf 16040452267) (lf 123158389555296) (lf 8560145037491505184828) (lf 16040452267)) (node (lf 8560262142083443769480) (lf 8264916056523206393896) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500509225) (lf 950373881590972452) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1237015) (lf 3383707) (lf 9002857866071852417044) (lf 1237015)) (node (lf 31339772796967) (lf 7527091316375616405520) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085573325) (lf 9371864818334892130348) (lf 123709085573325) (lf 123709085573325)) (node (lf 17248936145) (lf 1153052360651571310) (lf 17248936145) (lf 17248936145))) (node (node (lf 2080579601) (lf 878304192522305566) (lf 8707908128071660404772) (lf 2080579601)) (node (lf 103916399583387) (lf 7379472332187444281368) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076798002143725928598) (lf 954863184882860086) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114816755) (lf 7010591485112017682440) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 79790579942186610048679940) (lf 3309863) (lf 882806686598234124) (lf 79790579942186610048679940)) (node (lf 129205167038635) (lf 102265521111098) (lf 9002839868166017318962) (lf 129205167038635)) (node (lf 97926681115943859833552900) (lf 7379517371482252951582) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 139646433460344) (lf 1876163) (lf 1876163))) (node (node (lf 96217938911371) (lf 3359067) (lf 7231970431693979353102) (lf 96217938911371)) (node (lf 11745468561) (lf 7526956208386795044880) (lf 8781695117560772362300) (lf 11745468561)) (node (lf 44535388872717) (lf 900812292772921384) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960491) (lf 950373881993625642) (lf 7449960491) (lf 7449960491))) (node (node (lf 3825410069) (lf 837748700024881168) (lf 8707610890496253411364) (lf 3825410069)) (node (lf 105015642841255) (lf 7822320286348798918672) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085524113) (lf 7379517380278345973806) (lf 123709085524113) (lf 123709085524113)) (node (lf 16846332147) (lf 7674485120582419595272) (lf 16846332147) (lf 16846332147))) (node (node (lf 1400995) (lf 1144021518340046878) (lf 8560090982201348735014) (lf 1400995)) (node (lf 8389107771) (lf 9371765728147973521432) (lf 8389107771) (lf 8389107771)) (node (lf 15101272217) (lf 918836586887086138) (lf 15101272217) (lf 15101272217)) (node (lf 115457138711704186634616894) (lf 7231979435594699227144) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1204363) (lf 8658083937) (lf 765690004797243404) (lf 1204363)) (node (lf 127005875364007) (lf 107213927448620) (lf 9003056034351061729318) (lf 127005875364007)) (node (lf 34638576148527) (lf 8265069170114444247064) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826971) (lf 927851482454802504) (lf 1826971) (lf 1826971))) (node (node (lf 7379454317793297612932) (lf 3391803) (lf 1062963868517138444) (lf 7379454317793297612932)) (node (lf 11068532865973856010252) (lf 954875282128011340) (lf 7231970454783723536440) (lf 11068532865973856010252)) (node (lf 1646665) (lf 9371846796239801221150) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 116010422517772) (lf 7852564549) (lf 7852564549))) (node (node (lf 5435957261) (lf 3178861) (lf 9445831922122285285390) (lf 5435957261)) (node (lf 1089973376620322978) (lf 6346436645261274316816) (lf 9445795923012080205892) (lf 1089973376620322978)) (node (lf 100948774286038799349235726) (lf 7822203208151649861676) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906676909) (lf 1044951124375568440) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302683) (lf 783715955561054232) (lf 7010591500505180471332) (lf 1302683)) (node (lf 466985) (lf 1008885489690476560) (lf 466985) (lf 466985)) (node (lf 134704470204565) (lf 1008901982096457774) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443539668) (lf 8707601867903835865096) (lf 16443539668) (lf 16443539668)))) (node (node (node (lf 4630814725) (lf 3227913) (lf 801730896981164044) (lf 4630814725)) (node (lf 57728185999369) (lf 107214061633582) (lf 7674692304856976687146) (lf 57728185999369)) (node (lf 105015642808479) (lf 7379454321087469649950) (lf 105015642808479) (lf 105015642808479)) (node (lf 15101305037) (lf 927853681746493516) (lf 15101305037) (lf 15101305037))) (node (node (lf 42334217707533) (lf 3342661) (lf 6125057700878335901710) (lf 42334217707533)) (node (lf 34637770743823) (lf 1144027568137027662) (lf 9002947957855609290808) (lf 34637770743823)) (node (lf 128106595147913) (lf 1008893186003435550) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 950367283447365652) (lf 7047274535) (lf 7047274535))) (node (node (lf 1220629) (lf 3473785) (lf 8707664924895688933396) (lf 1220629)) (node (lf 7852236857) (lf 774698308798349328) (lf 9445831973799331790956) (lf 7852236857)) (node (lf 53331750412361) (lf 9371783753541599313964) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911055) (lf 1044951125180874820) (lf 16040911055) (lf 16040911055))) (node (node (lf 14765490324) (lf 107212585238552) (lf 7674701308757696561188) (lf 14765490324)) (node (lf 34638710399019) (lf 9371657641756916432920) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827033) (lf 900819989085880374) (lf 1827033) (lf 1827033)) (node (lf 70926621024313) (lf 7674611221371986198536) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 10134610055) (lf 3293467) (lf 855777391849848844) (lf 10134610055)) (node (lf 8560118005452542083208) (lf 100066497888310) (lf 8781695107665167712298) (lf 8560118005452542083208)) (node (lf 1056825) (lf 774706005648179230) (lf 1056825) (lf 1056825)) (node (lf 9445746397716005191888) (lf 113258020143182) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 81605370723237347941498886) (lf 3244369) (lf 8560054940210190172174) (lf 81605370723237347941498886)) (node (lf 12819226767) (lf 13087244408) (lf 7674728343549600366652) (lf 12819226767)) (node (lf 99740291179273090748661770) (lf 7600842277067709333544) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807751456828358694338600) (lf 1099000915631702052) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10268893331) (lf 3506559) (lf 9002947938064399990804) (lf 10268893331)) (node (lf 93696104730989123407855654) (lf 819734305072136208) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027448521) (lf 927836089560449068) (lf 14027448521) (lf 14027448521)) (node (lf 1941737) (lf 801715503818178568) (lf 1941737) (lf 1941737))) (node (node (lf 6509813777) (lf 927848736225869854) (lf 8781713118765142343716) (lf 6509813777)) (node (lf 138001528610987) (lf 8264916047727113371672) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901717) (lf 100063880609846) (lf 8120901717) (lf 8120901717)) (node (lf 16846250171) (lf 8707691939896383438856) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 79791760605869320014209030) (lf 3244331) (lf 1071957873766367244) (lf 79791760605869320014209030)) (node (lf 6862972516324592599178) (lf 1144016570873266234) (lf 8707709977384637136946) (lf 6862972516324592599178)) (node (lf 117111478853765) (lf 819742001653530654) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 950352988990685192) (lf 1892547) (lf 1892547))) (node (node (lf 113811198828687) (lf 3375457) (lf 8781496933888400261134) (lf 113811198828687)) (node (lf 1433745) (lf 684626316250775568) (lf 9003074060844199149628) (lf 1433745)) (node (lf 100344237589254090412032012) (lf 918826691282436136) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 1098994318964588586) (lf 15906726059) (lf 15906726059))) (node (node (lf 84122774184073) (lf 1008885487811190800) (lf 6567806592340562624548) (lf 84122774184073)) (node (lf 105015642742935) (lf 9371846788543219826704) (lf 105015642742935) (lf 105015642742935)) (node (lf 696403) (lf 7600959373956556062766) (lf 696403) (lf 696403)) (node (lf 9224480056519836713138) (lf 6051198663690790535176) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88255274378863047984037892) (lf 1008913530189774888) (lf 8560118003799113007142) (lf 88255274378863047984037892)) (node (lf 1024061) (lf 837753101628162072) (lf 1024061) (lf 1024061)) (node (lf 761931) (lf 8265096210403906191418) (lf 761931) (lf 761931)) (node (lf 141304358953151) (lf 7674728314962298044424) (lf 141304358953151) (lf 141304358953151)))))) (node (node (node (node (node (lf 155659) (lf 9445881521099734106334) (lf 8707800026287440527368) (lf 155659)) (node (lf 1026915284114751620) (lf 837764099630121004) (lf 7674692302657953431590) (lf 1026915284114751620)) (node (lf 1564735) (lf 7822320290746845429784) (lf 1564735) (lf 1564735)) (node (lf 1007691) (lf 9371954898024021098554) (lf 1007691) (lf 1007691))) (node (node (lf 110511187370119) (lf 3195187) (lf 936852081955274764) (lf 110511187370119)) (node (lf 1417261) (lf 927851485340483656) (lf 9445588747533616136242) (lf 1417261)) (node (lf 8412634141899923931268) (lf 7822257243650597011486) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 950373879711924232) (lf 1990851) (lf 1990851))) (node (node (lf 7600842271574581174406) (lf 3514795) (lf 7674728318260832927758) (lf 7600842271574581174406)) (node (lf 95669055717520) (lf 6420178585559972954128) (lf 8560172060188781084734) (lf 95669055717520)) (node (lf 130306155323589) (lf 954855488033030184) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 950362887414054962) (lf 15772246187) (lf 15772246187))) (node (node (lf 119309428007049) (lf 107212048367632) (lf 8560054952304818077732) (lf 119309428007049)) (node (lf 9076653869361651826838) (lf 918813497142902800) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1744981) (lf 9371846805035894243374) (lf 1744981) (lf 1744981)) (node (lf 68727329415253) (lf 7674512142180183867400) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 7158066364012550996100) (lf 17249067233) (lf 1044913185854963724) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 837765192699297838) (lf 6789203553321033809962) (lf 8486322024707295297670)) (node (lf 69823216705567) (lf 954846692208443416) (lf 69823216705567) (lf 69823216705567)) (node (lf 1663131) (lf 954873080487510088) (lf 1663131) (lf 1663131))) (node (node (lf 1812045835) (lf 3375425) (lf 1071984262045827084) (lf 1812045835)) (node (lf 130303739125925) (lf 112163273277516) (lf 9002857885863061717048) (lf 130303739125925)) (node (lf 44535120437257) (lf 918821193724297246) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 116012436029452) (lf 15638241477) (lf 15638241477))) (node (node (lf 14026940553) (lf 3162479) (lf 8560027921910960783380) (lf 14026940553)) (node (lf 3825623077) (lf 7822176171160722800656) (lf 9445777915210640457808) (lf 3825623077)) (node (lf 113813078204559) (lf 7527091331768779194412) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826438291503) (lf 1153044112502423608) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671579275) (lf 878304192119652376) (lf 8781478931584518651940) (lf 10671579275)) (node (lf 3825541145) (lf 6198817661073102192664) (lf 3825541145) (lf 3825541145)) (node (lf 9003002017000365523092) (lf 1144009971320455214) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147447) (lf 6789149491433807593480) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 13221666949) (lf 3244301) (lf 936838887815544844) (lf 13221666949)) (node (lf 11342766217) (lf 878304194132918326) (lf 8707718980185845383210) (lf 11342766217)) (node (lf 1144019321196298414) (lf 756691607138664478) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 794719) (lf 9371900864724097204300) (lf 794719) (lf 794719))) (node (node (lf 9887797121270128132100) (lf 3293515) (lf 8707601871202370748430) (lf 9887797121270128132100)) (node (lf 61026049777679) (lf 116559172304980) (lf 9445777902016500924472) (lf 61026049777679)) (node (lf 119310502109321) (lf 1144001175227432990) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 950357388916310052) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108257235091) (lf 3375485) (lf 7231952420594004721684) (lf 117108257235091)) (node (lf 7852236837) (lf 7527055287578597376016) (lf 7852236837) (lf 7852236837)) (node (lf 53331750395921) (lf 900814491527741484) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773255855) (lf 1062965524495695952) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 105014032031887) (lf 774708756708950046) (lf 8560172045895129923620) (lf 105014032031887)) (node (lf 94905178124558541550665754) (lf 8264898033328603856920) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023635) (lf 8265060179407863906358) (lf 2023635) (lf 2023635)) (node (lf 113643749955258445145505848) (lf 6789203534629336137736) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 7305658333200028598407) (lf 3195173) (lf 1098971775351734284) (lf 7305658333200028598407)) (node (lf 90067113590792198824411146) (lf 918836589504331834) (lf 9445804915917683802154) (lf 90067113590792198824411146)) (node (lf 1630403) (lf 7527055295275178770462) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 9371954912317672259668) (lf 843877) (lf 843877))) (node (node (lf 113809185431691) (lf 3424597) (lf 9002812826777043746830) (lf 113809185431691)) (node (lf 131403384971431) (lf 5829855753602429288464) (lf 9445615774628938547260) (lf 131403384971431)) (node (lf 13893197963) (lf 819747499211669544) (lf 13893197963) (lf 13893197963)) (node (lf 15638241481) (lf 950367284655325222) (lf 15638241481) (lf 15638241481))) (node (node (lf 12282159251) (lf 734173610343907344) (lf 9445795896623801139220) (lf 12282159251)) (node (lf 101717107957911) (lf 7822257235954015617040) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085556937) (lf 1008900882584829996) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105577) (lf 936823494652559368) (lf 2105577) (lf 2105577))) (node (node (lf 794641) (lf 1008893184392585246) (lf 9445831934216913190948) (lf 794641)) (node (lf 9224227824150620029082) (lf 7600842268271616311320) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120901705) (lf 8265042167208377647162) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672658419772) (lf 7231970428395444469768) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 1204357) (lf 9408965512754617893054) (lf 8781695088973470040072) (lf 1204357)) (node (lf 88859811120685952419553314) (lf 954857689941966892) (lf 9002857875967457067046) (lf 88859811120685952419553314)) (node (lf 8523341883) (lf 9371846792941266337816) (lf 8523341883) (lf 8523341883)) (node (lf 1827037) (lf 7822338331533634011208) (lf 1827037) (lf 1827037))) (node (node (lf 92919001391241) (lf 3506485) (lf 1098981670956531724) (lf 92919001391241)) (node (lf 33538124898317) (lf 1008916280780783688) (lf 9445669812326908952626) (lf 33538124898317)) (node (lf 5302198343) (lf 9371783745845017919518) (lf 5302198343) (lf 5302198343)) (node (lf 1876069) (lf 1153037512211431432) (lf 1876069) (lf 1876069))) (node (node (lf 1140973581) (lf 3228003) (lf 9445669792535699652622) (lf 1140973581)) (node (lf 7717969971) (lf 7526983229984559317008) (lf 9445795919713545322558) (lf 7717969971)) (node (lf 1062963875027697860) (lf 92367299215400) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13429788191944845590604) (lf 1098994319501459506) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7969822186296669536392) (lf 1144003925214478352) (lf 9445498667844487168036) (lf 7969822186296669536392)) (node (lf 3825655833) (lf 927820696129224720) (lf 3825655833) (lf 3825655833)) (node (lf 102762974726248130400632852) (lf 918829989817319470) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329300565) (lf 6272631650169745866760) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 2483101701) (lf 3227907) (lf 1152999578522468364) (lf 2483101701)) (node (lf 57727112241189) (lf 927848737299611694) (lf 6936804527508742930474) (lf 57727112241189)) (node (lf 96114251522628260181950494) (lf 9371954879332323426328) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6510321749) (lf 9371954905720602493000) (lf 6510321749) (lf 6510321749))) (node (node (lf 10403045515) (lf 3506497) (lf 1099008059235991564) (lf 10403045515)) (node (lf 15906349229) (lf 954876383787122766) (lf 7674728341350577111096) (lf 15906349229)) (node (lf 99135754527527676485877828) (lf 927828392710619166) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676901) (lf 134154579509260) (lf 15906676901) (lf 15906676901))) (node (node (lf 1812127763) (lf 3342703) (lf 6936723450620822208532) (lf 1812127763)) (node (lf 4094058517) (lf 9371702673355143708688) (lf 9445831958406169002064) (lf 4094058517)) (node (lf 8781650092566125297806) (lf 819749698503360556) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13503516619794991923246) (lf 1062972120223285308) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12684845205) (lf 918841536568459288) (lf 7231970443788607258660) (lf 12684845205)) (node (lf 101717040758936) (lf 7379409281792660979736) (lf 101717040758936) (lf 101717040758936)) (node (lf 974937) (lf 8264979114614571089974) (lf 974937) (lf 974937)) (node (lf 17114783975) (lf 8707610875103090622472) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2617319431) (lf 3211535) (lf 1098968476816801804) (lf 2617319431)) (node (lf 15637749925) (lf 927841589735833654) (lf 9002893906963499352106) (lf 15637749925)) (node (lf 4228358201) (lf 6862963501421172195358) (lf 4228358201) (lf 4228358201)) (node (lf 1843423) (lf 112158508515404) (lf 1843423) (lf 1843423))) (node (node (lf 25840603766799) (lf 3490125) (lf 6936723447322287325198) (lf 25840603766799)) (node (lf 11745452199) (lf 123156242038880) (lf 9445804923614265196600) (lf 11745452199)) (node (lf 7969930299079227113608) (lf 7527046293573482151976) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15503777959) (lf 950362886474530852) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108257235077) (lf 3506557) (lf 9445561709443177447444) (lf 117108257235077)) (node (lf 11363716799950966112276) (lf 783705508321542160) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 12396644407632502259728) (lf 8265060173910305767468) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1958125) (lf 1099008065611399276) (lf 1958125) (lf 1958125))) (node (node (lf 999903581552459918) (lf 819744752982736926) (lf 8781587017975575740452) (lf 999903581552459918)) (node (lf 138001528627387) (lf 6420241640352802766872) (lf 138001528627387) (lf 138001528627387)) (node (lf 2023623) (lf 8265069186607118663734) (lf 2023623) (lf 2023623)) (node (lf 8389615723) (lf 9002812823478508863496) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 40133852274697) (lf 3162407) (lf 1153019369732063244) (lf 40133852274697)) (node (lf 90068884532267569981440010) (lf 954870335869190202) (lf 7231952437086679138354) (lf 90068884532267569981440010)) (node (lf 46734143692805) (lf 783713204902936606) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892581) (lf 123153624793184) (lf 1892581) (lf 1892581))) (node (node (lf 96217938927759) (lf 3359063) (lf 8707691943194918322190) (lf 96217938927759)) (node (lf 131404458746023) (lf 6715299469142098378768) (lf 9002947960054632546364) (lf 131404458746023)) (node (lf 59928551710789) (lf 7822320299542938452008) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925227) (lf 950362886877184042) (lf 1925227) (lf 1925227))) (node (node (lf 6715326495144419672198) (lf 819744752043212816) (lf 6936723459416915230756) (lf 6715326495144419672198)) (node (lf 135802505339063) (lf 9371783738148436525072) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085556881) (lf 1144008871808794668) (lf 123709085556881) (lf 123709085556881)) (node (lf 1990771) (lf 6124958618387998687240) (lf 1990771) (lf 1990771))) (node (node (lf 352291) (lf 89620801880094) (lf 6789203551122010554406) (lf 352291)) (node (lf 1548349) (lf 7527091320773662916632) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 7822338323837052616762) (lf 14564368585) (lf 14564368585)) (node (lf 2089087) (lf 8781496930589865377800) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204359) (lf 8658083965) (lf 9445804897225986129928) (lf 1204359)) (node (lf 100617059377319) (lf 94568939716652) (lf 9002947947960004640806) (lf 100617059377319)) (node (lf 4228243487) (lf 918817894920978456) (lf 4228243487) (lf 4228243487)) (node (lf 1810587) (lf 9371864833728054919240) (lf 1810587) (lf 1810587))) (node (node (lf 6198790635083801870468) (lf 3424567) (lf 1098986069003108364) (lf 6198790635083801870468)) (node (lf 59927477723173) (lf 1144024267454660680) (lf 9003083062545895768114) (lf 59927477723173)) (node (lf 15503843527) (lf 8265042151815214858270) (lf 15503843527) (lf 15503843527)) (node (lf 7047258149) (lf 122606552645644) (lf 7047258149) (lf 7047258149))) (node (node (lf 5435957263) (lf 3228009) (lf 9445777878926756741134) (lf 5435957263)) (node (lf 133602945163411) (lf 711647914015047696) (lf 9445669822222513602628) (lf 133602945163411)) (node (lf 1695823) (lf 7379481350381815316524) (lf 1695823) (lf 1695823)) (node (lf 15906726093) (lf 950362887816708152) (lf 15906726093) (lf 15906726093))) (node (node (lf 3959676955) (lf 878288798956634136) (lf 9002812838871671652388) (lf 3959676955)) (node (lf 8120639543) (lf 954842294161932304) (lf 8120639543) (lf 8120639543)) (node (lf 134704738771093) (lf 9371873826633658515502) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443654356) (lf 7231862342004387381256) (lf 16443654356) (lf 16443654356)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 1153002877057400844) (lf 4630618117)) (node (lf 31338833158153) (lf 1008901984982138926) (lf 9002839863767970807850) (lf 31338833158153)) (node (lf 105015911243935) (lf 6346436652957855711262) (lf 105015911243935) (lf 105015911243935)) (node (lf 8389369941) (lf 7822347340931912024140) (lf 8389369941) (lf 8389369941))) (node (node (lf 13624500363) (lf 3195205) (lf 6789068429939049660430) (lf 13624500363)) (node (lf 34637770743847) (lf 113262784872526) (lf 9445615772429915291704) (lf 34637770743847)) (node (lf 128106595147973) (lf 954849990474891294) (lf 128106595147973) (lf 128106595147973)) (node (lf 9003074085041038983332) (lf 950350790772703252) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12013723795) (lf 3408249) (lf 6789203541226405904404) (lf 12013723795)) (node (lf 7852154901) (lf 7379472327789397770256) (lf 9445804950002544263272) (lf 7852154901)) (node (lf 44535523156041) (lf 8264979109117012951084) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943823) (lf 1153024867290570812) (lf 16040943823) (lf 16040943823))) (node (node (lf 120958896783508) (lf 1008895936929988632) (lf 8781496945983028166692) (lf 120958896783508)) (node (lf 12416516248) (lf 8264852997332330070040) (lf 12416516248) (lf 12416516248)) (node (lf 974871) (lf 7600959378354602573878) (lf 974871) (lf 974871)) (node (lf 70926621122665) (lf 6789167505832317108232) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 10134560903) (lf 3408153) (lf 1153012772662198284) (lf 10134560903)) (node (lf 12416524425) (lf 1008906383028650038) (lf 8781587021274110623786) (lf 12416524425)) (node (lf 1056831) (lf 7822194193255813709854) (lf 1056831) (lf 1056831)) (node (lf 1843297) (lf 954876379022393422) (lf 1843297) (lf 1843297))) (node (node (lf 43432789794823) (lf 3457359) (lf 6789167509130851991566) (lf 43432789794823)) (node (lf 12819226791) (lf 1144037461594194016) (lf 8707718990081450033212) (lf 12819226791)) (node (lf 8560262142083443753096) (lf 774711502937882664) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282196222757368004680) (lf 1062965521542905892) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 2080579607) (lf 3408255) (lf 9445579723841686962196) (lf 2080579607)) (node (lf 34638441930791) (lf 7600878292670588829712) (lf 34638441930791) (lf 34638441930791)) (node (lf 14027448525) (lf 7822347323339725979692) (lf 14027448525) (lf 14027448525)) (node (lf 2105583) (lf 1153055659186454644) (lf 2105583) (lf 2105583))) (node (node (lf 253977) (lf 900809546275553310) (lf 8781695104366632828964) (lf 253977)) (node (lf 138001394393259) (lf 7527046284777389129752) (lf 138001394393259) (lf 138001394393259)) (node (lf 1777753) (lf 1008906380142968886) (lf 1777753) (lf 1777753)) (node (lf 17114816747) (lf 7231952413996934955016) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 79791760533807327459983364) (lf 3326247) (lf 936849882931986444) (lf 79791760533807327459983364)) (node (lf 102816082649227) (lf 107214866939962) (lf 9445561725935851864114) (lf 102816082649227)) (node (lf 117111747322053) (lf 7527091324072197799966) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876131) (lf 116007603634184) (lf 1876131) (lf 1876131))) (node (node (lf 113810124955787) (lf 3391835) (lf 7674692289463813898254) (lf 113810124955787)) (node (lf 1433773) (lf 7600743184681767469072) (lf 9003056046445689634876) (lf 1433773)) (node (lf 59928820162573) (lf 9371846801737359360040) (lf 59928820162573) (lf 59928820162573)) (node (lf 7181262891) (lf 1044951123436044330) (lf 7181262891) (lf 7181262891))) (node (node (lf 31337759285257) (lf 900827137522073616) (lf 8781397866791225835556) (lf 31337759285257)) (node (lf 105015642841239) (lf 8265042144118633463824) (lf 105015642841239) (lf 105015642841239)) (node (lf 14027399313) (lf 8264961095818015064110) (lf 14027399313) (lf 14027399313)) (node (lf 16443662515) (lf 8559928836122088685576) (lf 16443662515) (lf 16443662515))) (node (node (lf 1466531) (lf 774711505823563816) (lf 9002812839971183280166) (lf 1466531)) (node (lf 4094124077) (lf 7379535382582227583000) (lf 4094124077) (lf 4094124077)) (node (lf 14564270233) (lf 9371864826031473524794) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711704186097745982) (lf 7674701293364533772296) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1335435) (lf 70926889590881) (lf 828740400519954444) (lf 1335435)) (node (lf 6715398561535624495238) (lf 1144008874291871788) (lf 9445777892120896274470) (lf 6715398561535624495238)) (node (lf 34638576148511) (lf 927825094175735832) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728715) (lf 927851482723237960) (lf 1728715) (lf 1728715))) (node (node (lf 7379454317793767399558) (lf 3440955) (lf 1071971067906097164) (lf 7379454317793767399558)) (node (lf 11611234469) (lf 954875284275494988) (lf 7674692312553558081592) (lf 11611234469)) (node (lf 57729259987013) (lf 7600977379558972555294) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564517) (lf 116010825220108) (lf 7852564517) (lf 7852564517))) (node (node (lf 5435957257) (lf 3195245) (lf 6567779561946705330196) (lf 5435957257)) (node (lf 1089971177395601554) (lf 6420223621556246741008) (lf 9445804930211334963268) (lf 1089971177395601554)) (node (lf 100949364644900102929465358) (lf 8264925065921484406828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906480301) (lf 1062965522885083192) (lf 15906480301) (lf 15906480301))) (node (node (lf 1269907) (lf 878297595049787416) (lf 7231952429390097743908) (lf 1269907)) (node (lf 466969) (lf 9371954874934276915216) (lf 466969) (lf 466969)) (node (lf 9003002018649834406084) (lf 1008901982364893230) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 8781388844198808289288) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000343173) (lf 3293449) (lf 828752495148040204) (lf 10000343173)) (node (lf 11342766245) (lf 95668451377198) (lf 8560136020396645777450) (lf 11342766245)) (node (lf 140200551833775) (lf 7600815249972386922526) (lf 140200551833775) (lf 140200551833775)) (node (lf 1843421) (lf 9371873843126332932172) (lf 1843421) (lf 1843421))) (node (node (lf 9887652990688889487364) (lf 3375433) (lf 6789140487533087719438) (lf 9887652990688889487364)) (node (lf 61027123585067) (lf 1008922875703066708) (lf 9445669815625443835960) (lf 61027123585067)) (node (lf 119311039013061) (lf 1008893186271871006) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927719) (lf 1044951121959649300) (lf 7449927719) (lf 7449927719))) (node (node (lf 5704425491) (lf 3506553) (lf 9002812830075578630164) (lf 5704425491)) (node (lf 3825508373) (lf 774698309066784784) (lf 9445831974898843418734) (lf 3825508373)) (node (lf 44535523123217) (lf 7527172396562072010796) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040911023) (lf 1062965523690389572) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302559) (lf 89620399226904) (lf 8707718976887310499876) (lf 1302559)) (node (lf 33539064487979) (lf 6346436649659320827928) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777863) (lf 900819989354315830) (lf 1777863) (lf 1777863)) (node (lf 113643749955258445950943320) (lf 8560054936911655288840) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 11208351879) (lf 3359007) (lf 936842186350477324) (lf 11208351879)) (node (lf 1400875) (lf 1144014371850010678) (lf 9445777894319919530026) (lf 1400875)) (node (lf 1441222253663977528) (lf 9371720695450234617886) (lf 1441222253663977528) (lf 1441222253663977528)) (node (lf 1013431976714764496) (lf 1144027563506466894) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 81605370723245044590043146) (lf 3293521) (lf 8707628892800135020558) (lf 81605370723245044590043146)) (node (lf 16040583343) (lf 139648916504696) (lf 8560172059089269456956) (lf 16040583343)) (node (lf 13893214411) (lf 783718702192640040) (lf 13893214411) (lf 13893214411)) (node (lf 13282196222757367775272) (lf 1153037514090479652) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 10671562903) (lf 3539327) (lf 9445669795834234535956) (lf 10671562903)) (node (lf 93696104730989123407855638) (lf 819734305340571664) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912858284177) (lf 8265096202707324796972) (lf 114912858284177) (lf 114912858284177)) (node (lf 17248919761) (lf 828737101985054728) (lf 17248919761) (lf 17248919761))) (node (node (lf 794655) (lf 954852741804097566) (lf 9003074047650059616292) (lf 794655)) (node (lf 102816351084699) (lf 774702706844860440) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385241) (lf 1144014369366966326) (lf 5973385241) (lf 5973385241)) (node (lf 1144052310303654074) (lf 8781478916191355863048) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 79791760605869320014209028) (lf 3309867) (lf 1098979471933243404) (lf 79791760605869320014209028)) (node (lf 8633913991695816810658) (lf 1144021520219095098) (lf 9002857882564526833714) (lf 8633913991695816810658)) (node (lf 117111747289221) (lf 819742001921966110) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 950357387037261832) (lf 1892515) (lf 1892515))) (node (node (lf 6420178585566483398790) (lf 3408225) (lf 9445579720543152078862) (lf 6420178585566483398790)) (node (lf 11611218065) (lf 684626316519211024) (lf 9445795918614033694780) (lf 11611218065)) (node (lf 100344827939109294114947084) (lf 8265069178910537269288) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846282987) (lf 1153037514493132842) (lf 16846282987) (lf 16846282987))) (node (node (lf 101715094462601) (lf 1008913528579162128) (lf 6789167521225479897124) (lf 101715094462601)) (node (lf 7010591510958326464662) (lf 7600977371862391160848) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1745107) (lf 7822320302841473335342) (lf 1745107) (lf 1745107)) (node (lf 2007157) (lf 6124985639985762959368) (lf 2007157) (lf 2007157))) (node (node (lf 774711505958748292) (lf 92369916461096) (lf 8707691956389057855526) (lf 774711505958748292)) (node (lf 8389107757) (lf 837753101896597528) (lf 8389107757) (lf 8389107757)) (node (lf 1007709) (lf 954865383637680186) (lf 1007709) (lf 1007709)) (node (lf 141304358887615) (lf 8707745983091911983112) (lf 141304358887615) (lf 141304358887615)))))))
set_option maxRecDepth 524288 in
private def p38826 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ec191542ba84e07f2a14c1ff1f32509e01a8f66a84b1bc4388542390f221bc13482670cd2001410854218d4e0ec41db836706d20614362c4c50baa1b14376541f8d4a1452a0ec22f0eba4012a0dc5ef0ba920ae0ff8f990d1e1a7c41554198b3a1e72a0bc365076150560328224a703011c9c0541383e607fc7cc8fe927460cb41a38fcb20160d943bb9342922f24cc48b41ab835a06ac0134845928a21129d3c87d10624e9aa08c6f5201120b64168008a81f1ddc805534588c21a742c484748a1307c49a245038a12140c315485b86c60ec241bc83710b550363128510840b07c43548204a81707c4102540980c21752a03c4650915501603285d4a75f1bcc0f780a909f24ebaa01c05f044550060589364a7ff087c11080150cf20a129fec6b3040307c410053afa75e09aa9fdd3d50e25249609a93ca906b20d449253f9928621ba9fbc1f100921ad41024831906221ca9ded3bd1f794fd63798268a7e71be437d862aa78f06c431553b99ece401c2328ffd0a1e13e4516420783e21acc3bb8207001e0c7a415d00b0a2b1ddc3ca41ff83e220ac9e38fd90a2a3e1c19493b906760d0c0ff8fcb1f7a3fa48058229047e093c3bb81ef0d663eac80282070d7a003c9e5831f1ece0ee41e583531fee4ec410793ed27e321c44a2887aa79b08fc0f882cf27de080c337867127994fbe005800d044619e41404771859e09fa0ffc82b27863ff40f882010ee207fa9f6c0a904de1bd4379900927d71d3c80353b1856e4ec47de53e983460f9a9d8c2b5058a0b0c9d853e783e2081a9f2d3d910854eae0f893aaa7c7119402486b5090d4f8623280490d6a12229efc1f10d5208029ecc94310f1145641581f1008a145480386af040d14567b3882b03e214549dc8fbca79b088c6a8c01505011456149870b008a20ac9e38fd903e2081c35486b50d6640147fe900b09f21eec6a8850f8a2a184c287482b83e20ab4155829f200e3fa47b38fbd279a20ac7fe84650d6a0814125824f1fb24f647c393e127c612249ed93dea7c7167419e900aa7bf11949ef848aa7c304d41928fcaa7bf009c32293dd89c614429edc017092a054c2fb84d4a7b33f6419d8fe8a7af1c549eac0c727a7248c424c8fb10914f462f793cf8c86168a9dbc847276724cc45c482b9ece00dc156900709f21a6423082ab1fd20a7c7de93cd01521bcc0f7828703e24ecc10286730d66402c3f18715123a2484415883110f222e4136847507720efc2c48fcb276e3e1a9d9cf67006e0ab480384f905560a7c7de80a9050e07c411f824f1f56401435e93cf10564eca9e7d0071ece1a6423080a90de607bc7f48879121609b433683b9077e1dbc7e58321026a04e40d953cd81521bcc0f7828703e2003c0148049008a3ff47c384610d3213e40638843108e20ac4188879117209b423a83b9077e16247e5900b27971ddc19053c7849607c49e18ffd278e08043b8c0451f0e3d9c014800f001a11840f886710ce61a3c35486af0d664014803900b09f2162423a88b5117220ac418886f1216211c3b88fbd279302a414980c68ee30a0415a82d505a60b3c8048f751f561bc435d805103da19b410a877106a60c7c7e553c784964f160f881fea78707c402486b504054f0649093bf926621a29ddc707016e0a0a9dcd3b91f0e4eec7ec824b040207fc33886b3001a402c141833706923f2c9dec3d11fd14eee19d832906863fa47e5900b07a21acc3bb8321001e081a9dcc04503fe081c12586730d663f64805833d06563fa47e583d1276f04d419053b58dfa1c829d9c843018d243e418890f0cd94ec67ba900901621c0c14053af8e264eb643c894312394eae1e5831b063a003c3398206a75318ec2f6865ea74f07bc02882b90421217e4aa885e820f189c2864105820a005408353a58eee1e629d1cf991fd20d147c34bc187520e5c1d58bc0a74307dc0cf81a306414e7e5ca87911741449e9cf9127069246ca9cfc347069645429cec04f0d7a08429cdc11f15e6075c58653998b7a16ec0d09397816e18aa9cac0b30c554e4e49c893b1155231649888c4a723193c2f985750cbd3e26074938a9efb3df47c483331f413df619b83351ef94e3e0a981b4a71b193c2aa84df0a594e2e0ce81caa6db19449b6516b83da07ac0f7916a898b131425b85d4a7131c14140538787d64e163ee87db0d194e0e0d3802689af1af410944d189ae16fc268538188ca1674358848aa6ff07c435a8206a6fb0ad406793788dff1c0437f862aa6f71dcc3ca53799756034c5d95377833e068401353758bee06429b9c8ff0dc3252c47246df8dc2199c36f5371834e02e227ec4db09f94dbe32985d5100218aa9b6c4910a614dae3ec880aa6d3137c28553678fb21dec19053658e060a129b1c27d0502068c38281938e0e18aa0c4c1930b86062246dc4a708e215441f2c8b7128a236a1f1c3e50c520f8a9b0c6f30e214d7e35d86f50e5d4d760d481cca6b70e34204935986160d7a9abc159028205ea9aac30b07e20d3a1cdc5eb07361f0a9a9c14d26a3062c0c6808f07614d3e9a78cbd03b62e6a9a7c1df2693079c58b45f9a69232f40eb8c2a8b5715f42d585f90b1d4d360ce81cca6970e7c1c68bf2a69307940ef8bb8a68f1a143389345808a081a9a1c135063d4d060f581fca08b411401a802f1ec94116822802b1f2d) (ReplayFast.packedGroup 6 0x1fc4499892b0e5921a63408794841b0ad40ff8f9903d6083411482d11f7a0b5c16e82df1f563dd4804822b00a202ac37a86bf1fb24e8c137887d126621cc43453a383fe3e641688fbd27460a3480382891fd20ee47fe53a3a81224cc43e93a2a813083411482b503fe3e640f5887305ae0b7416f8fab1eea402411580510d7e3f64434c21506a60ec2106c20d05ae3eaa106c2b504ce3f2c0ff8f9903d60b447de9409200e1a6c379828d281e0c2c434893310fa09ac001800503fa514c106486983d621a443981fd00020832a07c1ff1f320a3434d81eb2846250c432942aa81350247f482d11f7a0ad40ff8f9903d63ff41dc82dd05be3dd480480ab0dea1afc9d3826ea813099c7e581ff065a3e627fec2af08090aa61548404924b1aac390426784ce3f640ff8f991ffa0ce449283cb1fd14ef605a862aa7730b4437e827ea7470b7ca0893a2a76307dca1653a383fe3e640f582b505ba09ac0558f749ffb3fdc13384551fb1354636587031aa2089a3b8c6fd0ee13e1e0fb877906f650c4112492584ce3f640ff8f99067e0d047c388b9201522ee0fb83750d8e092416b8220917307dc49248798dea0b04055826a8e2b0b64363824928051b1609a831b83ee0c6a245c0ab057209aa1b4c63b0b450d9e03282228633054c189c643037109a6058945484cf099c13481ff274509a618c836304d2099ca288fe884d3099c7f4831906ca3eac1b18ff70d8a0c4c1b4836706a607dc0ff8f9903d6401c34d8297117221944348943126621bc43c8921108e09a47b38fbd09164ec445d8ffd0a1e13e468c82d507fa4024378871491774ec40ff8f991ece00d47f49007052e0d4c23280471176504c0a9827701620eb4094830691773fa40ff93bd1f31122e0ff8f9903ee1b1418c836706c60c4c1b28fab04ce401c45c8865128621bc7b3803503d60d4c7f4829710f23fdc1348fbd10d623ec45d869b06d23a1c744827327720b0c7ba848b0b0e11d47fe8465008e1654a048026891707fc7cc81eb06320d4c1338fe9052e22e4432894310f20d947d583631fee21bc1348fbd0d8a09cc0fb83131ece21a449988471242249ca0784ed09f23ff423280470916121401386a727b5503e0ff8f99006a07ac0638005281e5074109540f83fe3e6434d86690e254ee60ff8f9903d60c641a982671fd2401c14b88b910ca250c43c83651f560d8c7fb886f04d23ef4362827104e607dc1b383131ece00d443588fb117621a4499884712421a6c1b493b9281e504c7fe84f9018e0ff400287150cd20852a09c1ff1f3207ac02380270096510c10a86a70d7a4012a07c1ff1f3200d4803869b1fd2161c23a8ffd277b1674a1748b983fe3e64a1388b9126624ac1338fe903fe3e6414b831906ca3eac1b18ff72826503a45cc2671fd207fc7cc82970d360c64362831503d63a1c74488b91ece00d40fe9413068e08a4802900b0d4a50843cc8ffd0b0e11d623084f908e920ae9d4879684cf0c641b28fab06c63fdc36283b903ee20ac1e88fbd056e4ef413390071ece07fc7cc81eb1fee3eac15b93f510f62514494887d126621a401a81fd283b08bca07d4472009099e0ff8f9903d63d9c01a945704ce21f44998869283a07f29dec6c528b63d9a18cc6c503fe3e64a20900706320a5c14693bc8633510480381ff1f320c64a30900b0d3e1b141dc81eb1ece00d4a078fe907a23ef437980a9289a09b2a07c319281d517e9ec8864a8831b14a2f81a3288151860fb8777063d517e18c945983ee1dec18f544186321b140fb81ff1f323a1c744944109da140c7fe8f670d4200f4a2b945b28b1517647d88baa8b707fc7cc828b052a4ef2a2cc3b903ee07fc7cc81eb018e211c4218933128621a443c81fd0452503c18f8fe90cf60f441e58fbd1fee099c15a82b704423eaaa2bc0a3015202947de8f7505461bf4a2ac2d30501510618c9441055e3fa4a07c1f703fe3e641a3940f063d514e9fc8864a8a33fdc3b084532019504e0ff8f990d2e07aca09544f83ee19cc18f541383fa504ca255441863207dc18f943f8ce61a0439043198d8a07fc7cc8319287e3fa41e88fbd05163d9a18cc1ff026a4e8c0ff8f99026a3e1c01c86c50632005c1dc81f703d620ac1e883cb1f7a3fdca20834b2016512480393f5289b21f4499886903fa08a41d8544b845e3eaaa24c6ab0f29510615a82b71f56091410f542f868e402aa00c6a50f291b16a2081f703fe3e640f5942f06a60d8c1b28ff71f5650a436290050d2e1af411781fd10ca250c4378213041e014415a82b7058a3dd47de940120111b16a17836906ce07dc7438e8904b25124805877727961a9409a8799076e190c2f886c50b415126a17836306d207dc0ff8f9906963e1c09a8f6706421deca24944b0eba143aa25cffd1fee3a243a9875d0ece40244079007201a1fc43f084f91ca5512612c8e871d125082a23c7530eba1d9c8049007201a1afc37882c5288b1fc4396544383fe3e640f58e871d12122c24484ed098a401411784d7000a031c7b35441850e50fc2028fe8a87f07fc7cc82951ecd09a615b83bd04d2099c3348005042950f63798714a877125401354398152031aa1bc4610b1211caa1ac1f7002e0c7aa19c1f70cf21a041139431802e0c8aa17c1f703fe3e6418e831b0eee04d4805834b1f0d50b600a801d044e)) (q (ReplayFast.packedGroup 6 0x19aaa4ec23d1f45526e0c494998316058c1d85465892251927d8c5d1031523ae48388ea9f3f403c7cf822f1f6123464aa88d0a92f01b40388bd4a92b2cdc0398aeaa85307d4a1448738afe21caa49c6d50bce01c4247853f0965228e21d86531145524632a88a2a6bb19549ae54838aba4db24a4c7c307030e044a4546ba81e22a2a21cb1d0f8550be32a816b0352074a1c0c94b126d0dfe1bf85d3070150763e8878b28854fae0a681630be2063266dc6150c2e0f9a66bc57d0f12163a66ac4990135334e32a93ea8cd710d43354ccb8a4a041261bc6170c1e50ba5dfc09126e90e6e1cd8c36963b1b8449b49f7a6ee06d2040c08b0102009a1cdc39b19ae19540ce816b039a51ac20384411996336c32587a310361f4c3fa895312aa24d44fb8cd5283a2efc2f581e107562c743e18579110e520c669541d8caa0e6c0b5819d039a101c2208cdb0c96335c3d1881b28d6332c3e987f512a62554453941d07de523e1d0845ea83b27dc66a863f0caa0e6c0b5819d039a101c2208cdb0c96335c3d1881b28d6332c3e987f512a6255449a941d19a61774668c3a1199f1e343e149f98caa06740e58f8901c6048ca09818a93ef19541cd816b033a0734203844119b6192c66b87a3103651ac66587d30fea254c4aa88fd039627dc4fc81e503ce2efc58e8f8901c603c4a098cd1036a335c2f1862d0c8a196c29c8ccea91b1e8c9d4548b832e52229e8c57f27a152261af8895878e225444ec94b1139521e2be846d0b15224e4aa8892a9031e2c3f4547f8c8650729e7d423126923be4aa88ef0b7133663d587af0d1933362bf93ce9993193c2b985f30cb922c645988b087370e6c61bcc3703ae076c0ef8bbf163a3354482c5f50c9e18fc2bc865e873751fc6648655120a335431f948107362c740f08bbf0bea057c32f938b0196336429a88270ac215b42b98cdb19a2333c666864b0f9a123c26d94210a3a52164ad88d79262235a1cdc63f0caa335c66487a7272233342f38579110e197c66985c30bea15f49c58bbf01e205646688649091e16e44778955126a520c1cd5481920a335431f86550cc2198c2fa8bbf03c215e458e49058caa51fc6648cd7072e1e9c4fb89f90c8e178c0f281e7177e2c740af8f892716038c0788cd1290217c42fb8cd3199a18bc29e865b120a241c49f87c329071e2466c5481a8260ec40c6547f99ae208466c547d8f161f0a9acc7a707224d62a3dc5790cc551e632a843b26b950669c29418a8ef160c315541988620f9c1f48315283151d69bb81b8a8e703d401354718aca14c2a37c05501350da62bf8368a8db18f42b7865ea8d710cc9ae546982460642a33c3472331225e49d88969f573eac4a954658e8214aaa31c7d70faa1a32a2dc5830faa1df2a2bc6530fb210ec407545581e214b22d1c57f0b455146322855909be14322cfc57f0b3d51364838904a88f194c2218743101902860b484950ba9027e04f800b014151163e8944387ea1fa293cc30b24f1510639a873b0d1950c61c7835ea85f05ac0e6542d833a06e27c4c1691f1150ae0d380e30395226645988989ecf0ff47b353a3a7462392a14c6fd0501509e47e942392aa254aa10c64b0f5210543fa541d829a06daa0cc2790d1950563d484152751504e0a58145004d504624884d4a81f252c4a448e791ce1fa449d894ca81323944a588c0a7eb24ec47353eb886605ac9ae53a98c961f3440b8f670fea25249d1c94b12ad40260af818ca00f1b0c4034fcb920a241c49f4fab92aa229a1c1c1630f620e0a7b3c8171d131f343f448a382be4d72443c64f275107f601e81fc90f717bc32185a090e7190423b85a090df01e443789431071216636786cd0ba919ae3ec84d78f622022217c6930f6e1b621b3c1f30d9e5052188c1f307620dcc2ea86cf06cd0aa6342867900b2088a133c90710b1083e3589418841b099c7e581ff064e3e62003c2671f9607fc7cc8007066a402a003c20f0cd2001c80484d727d5001e1338fcb041a3fdc37a86f11f7a401c00383b907760aa47f44007856a07fc7cc81eb085e3eac33482671f9608347fb83590dea3ef41698f7500a208544388945110e21bc4a188430de2401c3559429054619ac3778311000e1c847b384ed1057043c060442f859e0b6ca088fbc841f083c217900905b63eac35e8753200910be1068ff70d7640143b384572019083e107900709ae10bc80444d7841a3fdc15a82671f9607fc7cc81eb05aa0b6c1708fbd1f563dd49d1835900a221f44188214885f083c803820d1fee0ad41338fcb03fe3e640f5882b128a21ec9d18fbd05a60b3c7ba8fab00a20d6410a88731266228c4959445201a10bc1dc83bb1fd20a84202442f84ce3f2c1068ff7059e3eac1ac82d31eea0ad474484d70fde070421753a383d60f1414693f4905708347fb82b5125220ac9d153ed8cf61e52415c929056a3a2439687ef09af20a426b86731055135e9d4879c841f08347fb82b504ce3f2c0ff8f9903d61d7480284d71f7a0f141078fab05b60b648048f75015609bc43d8945125208347fb82b50ec24e8e39687f12019083e1068ff704ce3f2c3ae900509ae3ef41e282b503fe3e640f58359045e083c438894510f64fb47b344d7841a3fdc15a82671f9607fc7cc81eb05a60b3c16a8f751f5640240288359045e1d8426b900d10e6) (q (ReplayFast.packedGroup 6 0x240aaaec15f0321556e1d88190aab30584a7849f982be27e2aabc5cf0a65555622081ccaaa70e943e154c18cde5302aa8d4430b1d553e3bd9342aa9b192c0ac87a9105e25743f95523aa46256aaa5c743101d55260d18404aa8f03ec9c555458c7e06e2aa1c6e10b1d55062e981ccaa7f05ac9c5553d808e06d29ffc63702824ffaa9dc6250a2554e610d87b30da154de0218098aa6b1ec4220880eaa67015404c5531887654be3ec8808a8e317940a09470aa5b16dc3e1552b8086143aa94c6070fe535462f68d50aa4f1a34a92c4e50e6e14aa47dc6f10d221b6c38988fb1229548e46b851eaa431f343d187f2aa3f00fc04c54c18cf61e4aa04d4090b151bfea60858a8a531bfc29484eaaa3b138c286551b891e1472392c72511e31b644788914aa33010c242551788d6162aa8ac4e10c554e4631f939082cf05b40b35373a6e6162aa89c46d0b1a13eca88c8cd11d1543e4499358a8e318bc3c69470aa1b1484a4287f6a7df4fbc9c5550b833a06d2a84c165004d541e3d195058f9a1fd2a81c5c32715540647b86d8a9ff1ac424354fd963a162a3cec4df0a551e5e3ce86730f2d53ee31f865ea987123c26d851ca9771a5c9a054b58c5e207c3c494718c8e4dcc2c75465833a509632181b48277059409d53ff8f22163a9f7c0cb0a390f0e1e188c6906720cc4794217842e0e1a9bfc04926fd4f6e26d851aa773011c24353af89be14b29cec6a709054d8e24884cca6af00fc02185a0a6ab05b49a9c05b0ba9354631d865c82cf059c013495589f6146c46888c891b7118446d494b8be24d4a4a2c6332969250e00593da927707d49b149398bee52ea499c293275d24c61c69354925f177c9ab49278692530a48fc55d28c9246e328947083fb1a840fe40a18caa02823b8c1f30ee124460fa93fe921b1a44a12490b83ea4ee2245c1ed091511d634c8474920f07d46a848b3846a4e7232dc1f527dd08460f68210842b07b410a426b83de09aa136c1ef04d909be0f7826e88e31184238447388c211ca2c8c57d0b211476324851c8b1f15f42c7458b8afa162a323c6470cb51fd632587f4838719340e147f78c961fda3f9c64b0fe5148e32485228a431924290451b8c92146a28fc6490a3d228645988a0912322cc448460d920e1832417c907105d00264998008907b24cc41e48f1928a23c2416c945105922de4a288b690cf251443348fb928a247a466c9311199220e49888828b7324ec2dc48f9927624e2446c93b111921764a5885c9197252c465488b9296222a463c955118d226e4aa889a910b255444248a5914a24ba47bc8a51235238645288e0917b229445e44dd91f613720cdc8fb0335237e47d88de90a323ec428483f91f620fa336c9430cd923d64a18926909b250c426466d921619b2479c9110cd923c6486866c8c1b23e430648c791ea183242ec8f70c1916e647885b8905f23cc2dc44dd918e13720cdc85d033500264178008a9f31af4109c1ed042553de1ec827f0d0209f400e8320a9eb0674a79c15f03991fe632587f8a00f194c803546d8c9e51b2a56c5f7295921ee2bf887a9f0f1b347c3534580764d1243cc1ef10f109a60fa8268a80707cca014f898caa3e229c5c65527154f2e0fb93caa71307d49c4536b8ca64daa9b3c1f726cd4d960fa936489071194241448988ca12223bec5830ef904ee2c2813a840707c4101422583e60892113c1f3044d09f60fa827c8cc7193c331465f8c9e197a32ec64f0cb9088e0f98222844307cc110421f83e6087a2d3c57f0b4d16862bf85a08b4b15fc2d244eb88d213aa242c4650909121e23284868a5b194429646658c9e199224dc46709350a160fa828484ff07d413f428383ea0a0a140c1f5050114be328852e8a57194429545318ca214c2299c6510a65203e329880e900f194c403480b8ca6202a7ccc1ff1f310c860fb8320864707dc191431f83ee0c7a18ec1f706394d0e0fb934283a319540e841cb8caa072a0e6c655039920263298808901b194c40645678be6159aa17c433285d516e3d5945a8e2b07cc38a53bb83ea4eea9e6c29f279953c6013941302ba062aa3dc63f28f553be31f8cc8a9db18fc32785f30ae6197a083c10729b153ae0218096a9d30fbc0dc54e7827a06d2a72c19d29c705ac21e81d38caa074aa70c407269b19549a654df8c2a06daa6ec4930ba9536e09e94d98c8a06d2a6bc01702a5535626f8510a9a703bc0d48437039f19540e754d1a79e1f0aa65c6532995533e2208c36a99b18cc3e687a32969532e0b584412699401e3d79006a993190c0a881b4a98f174c0c654c58ca212442ea54c386860d2c8cd542b8caa50aaa60c46b099d52fe385850e8acf193c2b348cf929e241c46754bd91d6253a472c20b2421215e47285b71296215c0bd40e981c603a401345678c7a159c32f54bb8aee02440c585d109a952d62f1881f29690e661cc87a70f8552e61c087e8a96f18f42aa850aa96b25243f454b3926e1efa9c9d39308bd52c6458845ea95f3eac22f48c39276230aa56c15f0122062aa55c5371a9d52a63d187d3081e529e3e3893512a7255432589530fe952963e9864b08421ea43fa547b8c9e51eaa2ac6550922157ca2a54a387321e9c3e344d78caa110426b54a191a222fa2c6c57d0b1919863278660a93f123c2594833801223ec419466b8ca6) (ReplayFast.packedGroup 6 0x5b2e47b887683c75b2c6218ba703c62c0ab65d6cb03b2077457456cb978e075459456c98d96500a1aec33b067e46e21adc35d0b6e0d6a0b7c17d02dd5b1e05882e505015b1601b8471276e0302b61c02f26815b0637e82a304d15afe34d96b92d7b4f0438956bb8d761a5cb2996b9806a4d02b5bc4c327c55ad61758280ad6722f44205137ad6644dc1a29190ad670cbc1969120ad6317d4a3656af8e521fdab56c48f0a7a1472b55d6ab229246841999270ad575aac89d833f23295aae193832922491cf639e84970a554dc607b9370aa0f204ca8356a989921a9cb53c04309115a96048893903161b9c2e89407099d5a8e2f0853d0c8d04ce09980af004d5a862f0969f8c66191a2d6c95b12ba235ca26851b0b5a191a045c5f10116053c0c5569d829a5092b30c0430d4e132424351fda3ea30ac1c78dd6a3eb0e441d28bf0a2e71e8cb304fcd85aa0a027d6c14d0b41374e6e991a322e608c47cd4dd39ba608ac11b8fac9ba73f6c11691fc9b37374c1058d9a9f4b3f3411d822f1f493f368fa822d1f99027601f809cad235a448d8828b210d5a461478289208d462691e905f052a4612831d0632312416c1469040a3130a4cb485063a11646d41459240a097412c14782952311412e831828920955a6e14992eaad335a64b4d9247051e424ab4dc29105364172b4cd2d724760a4c84156978032006c66c5695a0e21ef48485693a1220a2c922569185324602b47c8ed11220d42b46c33522d15a2e16a96898e0609fab43c20b22d95a1612693c4ad07380c1858dd6ad035a04b4191970686447ab41c341067e44fab40d275226e0d2c8c8567f8d5e0802b3ec63b0bda1982847d08f0f6e4222b3dc80b101a1ebca3155e18dd65782b3cc6310c8d59de33b86890f2959d633a86870f2959ce31885430c8d59c607d80f7004d59be02280490b4159b6321859eacd7068c0dc56698eee5122b33c31d0ef61de44045473ac9251949a6819d039e05440b49472accb1e5435885a0acc7204c3e696618f864f3c3f9565f8ba205a4296965d89ce009a439c5ef10e506f632181510379596e321942c81d35924074554f87d2553c1f15659a6ee0c4a074c0e9270759240e881cf02d24e0ab2bccd9101906ce0d98617037959563e887e8aca71b6cb28c8f710d9593e0d481ceac9b170c2e884d2ac971264076852cac471a043cc40938126588a44cd4a5113257aab24c1a502ca0732b23c70d2c8556a6ad484708277069409d5645832e0fe43e88894ac871f0c1c087ecac8306740db563f8db601e4b1ec83f123158ee46885390a3f136c28f56398c4a202aa84c1692a1158ce07781ceac5718f4b1948958616107c44a962aac6f17742f38c06abdb18f4af656358be615d433256338ade198a417c48f105d58ae0ad962aac6332345ff81d516d958be0cf84eb0c5558b631f81b4ac57107c9ac5629903e18ccaf3488f8f4e57c21a7c58f111e0d3a947d32f251e0cd48e95627a77e211ab12c70d0fd5588e375857709a158863d387a31bbd579e3c595e682df04c40b754d78016535a42ac045106f1acc9f347c5801a00740a945ab8bc6588224fc57d093e238c47686e111de20dc49b817b09461f12250c047280d127e2be85ab0b2212840bd8855106e23bc4a0849e8943128425588ef126a1f12a13d4270c8d58862ee85eb1845587e31a858eac3b18bc2c7561b8d661e62afbc30b16b5519eafb961b28ce4a02b0dc331066a46eaafbd1e72bee4c0a4a9c9530c8d58663d187a716c1585e3179550ac2b04d40a956138bba58463c686352aa1583e236858cac1b52f4744560b8c6e18e472156058bba5812b04c78b2c0f1f34a6887f49f971f0c7e58646ac0b1e34aa856038f461e9c6ed56018eee4d0aaffc3e727120f8aafec00d050157ee2369510abf3158433155f7865a4a62afac27107d157ce32281b8913322644af55f18bba57be3c486372aa1223e475888eabdb15b433155eb88424d62af4c78d0f16309aa6fc62929bd579e4a4941cabcb18a430a81b4abc724dca0787e907de06daaf0c4910aba1352aefc095075a058c9ba55dd834656ba23ec47d02a221eaae3d5c70999576e3a1880c92a7254c47e55d98f121f0aaebc3150f3557560068098aa27176ca8955d38162009aae8c0fd0a65573e38182e7050157363b1865cab97184c32e55c98e8a155c29755c78086501aae2c4690c55554e3c59552ab871d0c9b5449f893e1f12ae0c58b2b7f11ac28655bd8e8214aaaddc791288956e623692dcab6f174c0e955b5a8c6201aad9c7a30f8556c6479945d08e156be3ec83e6ab5b09e41f455ab8c8a18aaad4c8bd10d9569e2fa959eab4b1ab424355a3834e03dc0e555a189361752acfc63f0cc1544631a84fd2a22162aacec7d1118d566e2fa95998c7a565e2b6865e905f20bc49f55958f5216e44ac559386824142ac8c6b1090522861e388a112a1563e3ba8794ab1b0e443e1558b8fb2203aac4c5cf09a9561e248852aab0b05840c5558381220622ac0c4db118d55fe2b88510aafb189c288557b891e4f6aabcc64528a2137cabbc4890d5a1442abac1d32ae703d407c8026aae31b54a51556f8c8a542a9b4c55726d155b60478188aad7057ca158f89282555a618a877caacf1ea4a8255658d6a501aab1c15f2715558630881b6aabf174c0c8490391ae)))) (q (q (ReplayFast.packedGroup 6 0x3faa08c5f30ab65042bf1c14902a2009abf0c3810fc95f7e37286e928c55f762b087450cbe16fc29855f588721f64942c1a3080657d2923c1a1037148a69149247250a0efc96b5229afba49041dd9228afbb0f141de927cafb7119c2c085d4ac5f00742c2962ea9fb1774a7e57d99972077c73257d785b60b5c40757d59cce077c65d57d39f5a17c4a7f979aaab3170caac57d19cce582473257cfa16a0cd483757cda56e4b3427c9080a6a317042e987b126a15f2e71694451bcd5a3eb47961eaf9319c433c86ecaf8f16ec2e4818ca98f1704a63558382c2019aa4cc5f701225264ac157c599e234343d194429f6316fc7d857c3a5a2453c2c492b6aeb70244bad96909903103464057c189aa133c3539406af7f053455f8ac128255ef621c87432b155eee2fb818b031a02541d857b7af6e077cbdcc1e716115ede5ad81db18f55eb6bd6941aaf675eccbdac1df03ce2c62bd9ccbf2f63076c5ce57afaf5e076c0f38cb4af5f2c4c0ef8b92999f177466757ad8bee3eb40a684b9031522764ab889d078d58462b9865e90bb15f431a885ca813179c31c846d0f121bfea0484ae80ff17743c696110f8604f449b818b0dc2174437f407d80fa000403f47c18f8216bc3e457ab8f4618e43c583fd27515e463d183a10bba18d43c694432f221f0c6f597a9926a5e9ea119774af4b298452f9412af471fe4a42851ea9fb53f43e4559d832e5672045cfad2f36022ca7f408f82c6023c4e8c3ad0321085e21f87b102c60eb410b49cf939e274401357a193de27c4013579f82c2021c0c5579d829a06d2a21c5e70c6a11b43c69442af3705346665793881e0fd4bc95799886e4d72b11c6712c455e5e3d1841b275153463c485dd0f46106cbc9950708b25342bcac7b10f560c7abc9c7a30c6a1e249d4579187fa1e2c4a4578f8c7211b4bb8578d8bd60504b08578b9776076c57f578983a2073c2e186170cbd5e1e31c878908da5114bc2d4bd0b155e0e2df865eaf0305ac21e934caeff2bac0ed8ba8aefb0fcc22f577b8ac6197c2df85c30a5a5de631381caac1f18d4b074c818812103c6405777aeee076c0ef8afaaeef2edc0f38ae6ad7f0a64b5f56638f46598a44ac197112914a63098528aaff05940e5435d86860d7226ec6452afd118e23184dc925f0e3c497577590365dd2b5ac62f2d6952d635894b48fdb1f343f65717855e5c5a0b7c05702dd3f363818fcca6e3139c9b8568580825a12b1bc5eb2c6d5556322951ca7ff05acaaa491f8bbe4ffa0fec653123d07ae0f581fc8ee30a8c3b8490b8546242a23ac03708e9241e1738906aeeb1f4c20787f58f461fd2b2ec5310a5e1264b2e57738f5e1eaca3194411015506e2bf941aaee31e24a21d4430b155dbe29e848f0a355db62bf86432ed718ac294c0b30a5125263d189491d115da602d84b90935255626d8954aecf06a40e5574f88ca1a1c33a86432e9d5d9626d96acaec7208c4128adcaec34a8c83884f9253958ce0ce9632aebb5d74bb0833d068e4692bb0d2a325fa0d048da575f8c2a06e2baed2cb23be0ce497e575b8cfa19d4ba286ecaeb3119423486450ae21432473c79111cd5d5e2ec86370f12207c473c8e70b1d5d564ab940f0fc93eb63218faca96f119423494b6aea717b431d859ea2ef1194807c6870cea17b431d974e9f3f403c7cf8235047645daba8c4650d0e19d42f8974f8f2a167aba6c7df0c555d2e23284690a255d262b5850cae8f5a048a683272251486e1268202a01f403c90d822d23ad5d162bb9740ad23119423385f709a54626b489188ae8707e4831829720955ce61ed862a95371ec4b9c4a89953614e42a18a8895372a6c29e8a849f5b17c47d6574188ca119c04885f7099d5cfe2b2973cab7314dcadc56a58bee5a92b9ec46908ce56f2b9dc577012d168632185a0ae73058c2ea573783b226f2b9ac16b070d5cce1e58320ae632aac54c846d15995c8607384e70a595ad62ec8646a6c715749b154b58b3a12223f6c81728411f9e3f385ff0fd93b462f194b48e7f02c438196b48e731cfc39c868c9d5b002c0068108947f28fc520868c9adf03446c84d5b9ab61ca46b74ea384fa09fc00697209963034c6584e979da23a8c74b82971d595cbe0fb81f507d55cb6384868c916707b4459572b87fe33d2b94c059012d5c4630e861b0ca619541f383eb06d65c42b93d6510db15c960eb8bc6ae4707945d357218ce2080ab8fc1e517515c76780828b1d655c6e0eb81df17b95c661b5844cae2f0f3448557158d8e0882b89c2991ea55c3e354970eae230b8c226570f84aa5c3602082029da33b4414c82951e5d5c2e47a8912ae13106c2078c84ae0f21ac41f80749db301e441f886a9da33b4414d8ed8ae0b4f9443c49338d3224cab81c0a92e031bcc13556ff8d960882b7ec05f043d5bee3788712adf314649af56f79046205c6d056f5807e026ab79c05904455bc602c821eaddf1b1c1114815adde20544098d08addf343c40c8d0a87870434026807487830f041e156ed883610542078c72add7589c05f56e9909202fab73c04f2da15b963658222adc70af4055826aadc3013c10956df904a208473956dd895a1b6ab6dc05502115b662a3853b0a8a386ab6bc6bb0db55b5602882c72da15b4e0bc8074ada31afc10856cf99e233b429c8ceaa6cb02c49b256cd8db6) (q (ReplayFast.packedGroup 6 0x58cc5d8797316a4b441d697c51cca62e473357c5893a18d423697c5317f1b54a7e58bd8836408c17e8b9eb17713b4a6858b98c720ff44a45791893a20a40ab81bf09da0ee4206979131723eb42f8814d2f3653449f186b10f2a058c3bb844922b34a1c8ac8333238562e620681bf316d5e461dc85e7093a5e1cbc88e72b16f5f64bd597d4b16b1e2c3c68e64a9a3190c2f897ec97cf033c0688be682af53440ab58a19062211aa68c1d7037e5344c50978ab1631ec421f989ab14362840eb988f2bd16286a6881d7272230342f3988b186a623c3d18c270c6a11b42c586e1126e0e843e158458e0e13aa27ec53b09f95346a7681db29a160063d383972f1d5e1620d9506aeab23e4a965511a5ba13e484354d18c72075cbc298452c6e534457c8af315ee11b43c484db091e14dca88858b2812238c47486d511a22314466851d096213ec06a80d700561c3405f98a100e95346c459801315a5d543868bdb29a22f8ac22d89131615e1631c81d70c7e6264c589637308a2be45808af308da1e2420d9784b08b58dc31f98990c72075cbee98b5315a5d543868bd5179e2f6c5f1841708da1e24bc2d5072746162abaac6392f0a106c3e695072eaa255c3c4940f17b60ffc3f55785ac6e18e45f1984518520ffc3c497850fcd62d631f989903ae6006c008bf929a23002c00d801316758dc6079787185162c60eb988f160262be20d97aa915b14ec28e4883910622b2ae1c439104e570ac56c63f2fd162ae21c95c286d317b41b4543b88ce50eac54c1a32a89629e413866aab8f156c24885f32b8e5042c52c6ad0d461332c51c259076d6286422883ab13f11b4700589d8f6210fc40755db8f6210fcaed57dd81e65f72c4dc8272bb5626641395f8b12f1ec44035895904e3322c49c14111cd6246413967cb11f15e4443588b904e51ea9cbd3971275621620d84131bb521be459804f10dd5e5e41f8078aedb1e243f450238836105c6d04157a046075c5f8841323fa0ecc0ab8c2d0f160ff4bb6930d17b95db620197e9254e190c3cb530d8e1a5f9a881c417082635da811c15703ae068c61686390f160ff4bcb8c2f0ca610d43d8866b0fb2562cbde87410e961d545f48c1d082e03648118797261a4b64386840317b944063d897bca04713b4bb69103220213dc81158838eae562ac2cc8d711d12256206841b1c0d055ec3e83fd02ae622c3e8889503ae2fc20abc3a130fa0ff43c5863902ae622caa5d44527a352c44a8417b860610120abd8830f6261f41fe878b0c72101cc4281570fd21f2caa54157b112055c2f583a130fa0ff49e897250f16253c4a68267111a23e43e09859027a05ec11d8350b0571d04c15588d881a37f29e8c30527a1622e0eb8bfab11310345fd5887a3ce45a41999298b10b105c2068d78b10761f41fe987d0f16620a9d0d3a103696166c2c81b2a7db19bc9f65859880a0c0c9e8c1bf03ae5dda43dc5ef10f64f4423d974f0f2a1a243b9847d284a06849bb816782ce6162c41c6392f2e62060eb8c2eb0ff4a9c1a291a8a26f44dc8cd926b0666450a450c7d111425112c3ec1d718595936b26818ab0f719f434387b52fb55d36343868308d25d32c3cc46909ce504ac3bc5dd2aa161d60b1838689df19340cb87d109dd61ce6fe96451ba161c602a80feb0df0e1c1bf87ad064127de23e979f0c8627da761cee11d860ccc78a49f78f2a1a244fb586d978a01c457c556580925592c35c485008e06cac34c7a32f191d363a68806b0cf0114a055865808a60e2c31c135064161863358e04b0bf087c110806310b161762619357090d616e05b8284b0b31254a0d58578dfa0a0ac2ac5c10b860e12c29c6290371614635a850899af177466b584f91f21f22674cce9306a34dac26c04502a5612e3e888e68113125404484d290d319c4434584981a21472c23c055012d5d563e69754b08b30a42368c0eb0871ec44065755aeaa541ac20c5bd0c55600e3bb9802ab3b1934ace582d8bba179c711581b8f1618e43268daf305a37440cb87d1283a15f42ee8947129e231c475981b0b1611b46dd583f89b614e439485ad0ff160f637e827eb07714e4b3c58398d5e4f9ac1bd64517f55f86bf087c2b06b1004c1881fb129a22341a8583384e60fa2c00c639300160c638684010fcd60be359940ab05b36bcc008dda8847108c213842d1af1108e70384231b4158263d19608b057159429757f78c864f44bfb58298d561e4ac13c6430c5560966f386d519d1608e328849128355e361d2978caccb190c666d6651999608636a863508da53f2c0fd3cf2a0d60762d987c2b037136426d81fd1b9d56363d385e32b1960662a1854715e560362f186313019605e1309244b0031e2cc009444afff5ffc4a35815884a254ac09c5430a8e2d4ac08c70d017a13fac07d56b295960363c69372b01703c49c55809abbe5262c03c7a72b196016236931690bb016404d44efa81e1b8431c85dd0f12162c277885ca6e7150c23693730c8d600e3598794b003251c21397ffa846541abfec6530fb24e5c1f444ef89de1f92bfdc14d03655fe609e81b2afef4f8c2d357f58efe5fce2f8979aafe31e342c757ef84c20f22bf6c14d2fa65fae9ab818aafd3068c20181b8addb0e043e04db3882610346d94c81adda3204647548187fa5202bf3c45f28d61f9abf2c00b001a) (ReplayFast.packedGroup 6 0x2fc44db8027183a056c06b8c0908ee17bca1d8083099d035e3d3878b0bce123cc038935126e23bca0780d68bf75ddcbdb96452f3a2da2231caa117063054674814d2f890f26056878b0742209cb3e879725a2569c1d940d78c0a17eca4040ad87fa1e2c1d081df03b6606c32681bf309e21cc66a8797293255b4c2c97af16d225ec4be857d0bba18dc0cb840d0fa2579ca0e88e70b6e1e943d08947129e25340a1813f10be226c46388eb11f2070c1e480ad0dee162c3e08695106623cc06b8462b0b305ecb92c64503724c0c313876109b955b61fe878b074237c45c18e410fa2177431b948111ce253409e88f9301255b43e08e110daa33e298ac7b1262933564398163309e1ec4329981b0afe17c42ea97253112335432085f102c615c40a6985909be60d40d9588983be2a84c46572582c61ec4329857f0be2175421a958b0e826162439d84f07fa1e2c1d081d703be076cc0d864d182a2bec322857110e6308c2d5857d0c6e52645fd81970fa250744738947027a231c0d984d9306921ce0eb81df303630540ed8afb0ae226dc4dc87b10ca65264182972508ee21ccaaa8166ae4b077c0eb8c0931125c9436a97ada7261f02a4cc7b1293133569f5814d1f5a5eb4c2c83ad031611fc66a588d99d25342c27d81d309d6096c12851cb10b18dca22588385265f9ac2cd7f3029a3eb49f697690315613e0eb81db3036209cc4595a715e95e0e31e85552f061e72bcec1a30aeb1904bce447d8aea221a0b3c47d02ce5f8ac1ac40530571c7c28858258c0e17f4a4058218c663f2e2f18fca891b1234335581d904e57b2a96c5b12a595d562d89754b037077c03f58018af2209c33257d18e820e62bcfcfad2fa605340218188af3717d431f97918ed6197aaa5d8592a95055e236954a80ff055c03f97878bea18fc32f876b2b4d57d626d88acabc3209cad3407f83b601faaa5c5dd0c6a162aa6ec7410e86364243dc0952bc11f263d994dc89df100c0dd448d90521d541ccc7b1086a562a03fc4ef00fe2e7431c887b172617743c4848d16520ea43e48b5b0f4e104c0ad83992a9624d45b4889306c2082c5a595f516760ffcb2347c989de21ec3e4807f0f622e745c9978729322da2bc3c7890afa18e4a2289472b3a136426d81fd171912362778b9d10f62e4c3c485dd0afa18e40ab87c90bee193404a95df16b61e9c1cb815b0f865dc449a846b11de123437584d2aa970ea41fa954a90f713bc0ab87c9029a190c5ce807f10f65e1c5ad487b829a194c43d5787ac8a2da4986c1a30369400635684828f9313bc5bb8157173a400459483a90daa1f245c9878930411f265bb85e70c8617c40a6979b0efe1f2449b940f13ee2da40d181bb07de100c3f3870d167540062778b9d16ee179c03f815720022e4cbc38b69261a60045ad530d973a2e4c3c48217075a10d45a58797082e0e84955500189de2ddc2f3815709da190c2f8814d2f365f4c3bf935720022d6c3d383970f8624dca0789f731762da2800c163075a063a674c5f7029a11f4bcf8fad08ca5e42277c4ef00fd21861058d9e8b531e9cb2144ef82ae13b41d084ef027a05340a598b510c217dc048855f0b5240042ee86350b1e584c471879f0b6e1e9c42f97bd293237646e791031aee0ff447380d90c16070a2d4d8b5074216a42ee86350b1e584c47693f50f4e22c44a6930d2bbe33a4702840d2f970fc422f4ce9874218d42ee858f27ea25344fb830319d14c366d789f71bb116a63268e651bfa395431c87d1032e27dc26d8947129a231c47c85a9303921860ab84ef029a1e5cc5a814b027a0e84276848510c24004b09879f0f4e5ef498694998cd64c5621a9882a61b4c346ec8dbb08060ff423692e4a003055c277814d316a04f41d08e65060a3414c1a83031abd2186276815709de052c0a68485305a1e5cc5a813d0742218431a858f0dc24fd449b894d0f825f2c2369321256a060480084ad0ed64c52430d82d316a0e847328dfd311a18e44fb95e7032e251c2db85b310be56740e184d909b6032cc158e5489df055ca4c815726a20e8427697c5316a60b427797bd2f825f44986956d303638b46c088611a89606e31a846d0b1653f49fa86d5129a342cc18839aa61b0e84881981b0f4e510c716930d1a89606e6958dd9261b0ffc98657d19cca36646af886187fa105c98644efb05a62d41d097d10c6a13bc6f38e05288611b43d394fd303655b4c1244ef8c6a15f41d0864d032e1034c42984f2ada62bc71697cb0fa2579c2778947118e16dc43084d909b6070c70d80cb305562be31a978708da62fc68558858f4e5914a218e2cb09f3764bc38dbaafa360b4c5a83a11cca388cc398dfd2ada27dc682894d0daa613abe2c6430be2022cbe9969d02c64d5c0de81a30312101417f83b0af83100c0d9455f8922157cbe05499a9321bac49c556d875a55b2bc8d3772d39589631c83ff2c4927de31c944480ff20a40ab81bf2f220e84be297d1012215dc4fb85f70f2e62d49689019317a62dc98885dd0c6a01fc3d196031ce66024047836b07fa04f46869225045a5a3a4fbcfad0c8617c40a6979b2ea21ac44fb57d1973a62bc5cf57c59c5a62bc71757919052055c2f383a12f225f14c42960328865f442f8979b0efe1f0c49b940f317262ee0d1969cb173381470386391ecd5f161d085e7093a))) (q (ReplayFast.packedGroup 6 0x631640b80531a41630e47385af27511c1e3838280ac53178cb1458c18722585ac5fc753100d62bec0393cfa79e1fb2c4fc81d104639b2c2dc823315d60de00a82849b67208cc4f4c819b663202294c6270a5158762ec961cb05b1764c1b55698f5a55a2b07c5e3305955fe2ed960ea8670694abf53b18e0e616a171c37505c60f649d894330509127e2f4849eacb306f4b2c565f82ca597ab0bc5dd2c2d236e01888daaaaf555c40658bd89c21c22c5dc7911bfd364e06880cf1b2562e638f85128eb71d943ad850eb16f1c7c2b48510b15f207471a589f903a39d2106c20d1fb1562e21c958a99df18cc2ec88e6964f2c9c0378ceeb1271aa4284588d8b0a160c18f5555aaaa5f8a216c42d2d5d21ce32884df0aae21cc3ce57f18bc65fc2c44d2b709564b1ac3ec6e730f93fee0868ffab10710b4a8358818c665072c3ec6e30d1961ce38684feb0b315c4c1a55c58b025712c27c6330fd51d7e8c791e1052641423a6c75f0e9960fe3c69806afe318bcbf844ef834613bac1bc62f0b1551f61d0947cb037137c2ab8510afd31bac26657e1a5524b341489238ab93137cae457d981b22e42beac8b71229154e26f85532b0d1cf6328873d28ef1a349c29476ab7b1594ade57c592065a8a90ad005239608b490a57b78c4e06d2bd9c4970ba95e76318983eaf1f05340c457859206191abb9d45b2881529e3e994a6aabf1704aaf572faee62022b92c6ad280d5ac60d1972eabb34e44aec5645a72e02d41405611a78a4fdc0a885a6abb315bcaf986270f9d52d602394b48ad7104c2b555c1914a21daadfc07f19f1529e3d194a6aaf301149e245598ab255e2aa1c78d2a8536ce20d8db2ab3b01fc601559783ee07d41f15585808a60baabdc36b101103ce0798745123555de2478537096155c635686ab0b3d55b63c59806aaa32024403874308894ebe2ac93ae94c7298c29e8a68aa9714f471b54fda89a23ac323858b0a6a56fa9d1d507274602b2a78c63711cd52fe31381b8a88b5134b51543b8c6e624a9b4c7a30f9a5dc47e584f32fc135ceabe95f299af1774aec4cd58bce5e3a55fc5e72ae12a863c4980692f70b0413749439bd6627c6fa48f3972e2dec2368b868f9f55dc28646f78ade221a360cd9501a22d3a326c789288916ae9e987128ad7105c6b9456789be1564288447f827a57c2231c05f01fd0d86236954b02910d7ec4c87410ac2184c30a852b0b9e201a0a4c5372af503ae0d1947e81ab04f4056c63719ad014e029981b037e0e84056814901aa077cbd98e7315a62b5472580830f46106cbec98b50bba333c49a94232eea1fd41b08e0481ab0e841fe80d5083652bcbc240e588ee3eb206ac1df03b60ff43c5814900a602b441483a1303606fc7268b9f15ae2b6404187972faa03942ee90b50c8a03ac703857101a903ae98893032fd20f346b5988324d103960ef81c12046225488e81a301d60394a0994d8829302b40a481df30f9052602980ad06be16ac0a481df31010d7e1af83fd0f1602b402981bf03be075cbbb8c2f2f0a05244ab85e7281e30243f384770ad652fa1afc0ad3036077c0eb8c14815b11fc31e846306be02b40df81d72f1511fe1af80ad30360f260ed8b8686bf02b4029835f0c7a0f24231c5f52b2d0f261e485672c6e05240ed81d716010f262b6888686bf02b4029981b0c7e0d7c2fa961103b62e245b885e702910d7e0ed81d715e902b61d08053311e02b41af85672d6258dc0eb8c35184e57a43d1841b199e24d4a1197750fea2ffc1b0c5ff0346536caa8435f815a606c0eb8905183102b6029988f07420d7c2b3863d0ade5ac4b1b81d7029230a460780ad0daa0c145e64149874205221afc90500a6623c1d0981b272258dc0eb8c1b0293106cb0440d58c6e15f4a228947129e567447584d92b8102b63c486370f8253f449b846b0dc2143466b862729b5014e0eb81df303606fc1d08053309e5ecc5698ad51c9630b404198b51cca17740568dd90f4e104c0ad9807126a250444988b126b638140d195f307de117a056c1df309e014c0df97b315a62b54c0d8e4b03ae30b404198b50f2e5264c2c83f11c09020eb4e85f1029a3eb40d0819f08fe009c040958480a70e840ef81db303619340df878b07fa02b41e4808302925edcbd78b8312f625f43d3841302b615f42ee86370c8a57c466797712c86050c09f8935126e11ac385869910be224c477940f26d20d841af86c100a652045c6830f0c161f3c0e180d5106505260418797079202b41fe878b0742077cc0d814930e615f42ee863708c61e9cb2297712c8637c4235870b0bf715c428744638f16371c6d785710c8a5c94a0e9835128e1364ace414981060f2405683fd0f160e840eb81df0ca61f640a485710c8a5d640d181b5027a118c0a585fb0f4e104caf88abf0dee601c3e085d7305a1b4c048894329e2135427188738b8a18aa37bc3fd272517ee6e886372be2335c3cf88ed2f7a22c4881845e88c72fc461185ab0f4e57ba0a4c083079202b41fe83a103be606c6e38e410f4e104c06bd393199d020e1e480ad03ae077c0ed981b037e118c2fd981b03b6077c0eb83c908c6190405685710106035c0a694d90366189cc1a40d7b06e2fc2041d81b03b6077c0eb83c908c615c4320857f015a194c32687d92eb2068ca6494d90c5605340a484e309be) (q (ReplayFast.packedGroup 6 0x6045c953a9805e5b84a2993409733068c1eb9396972f092cb554b9585565a125c9c03f04ae0484c234311b0be0dc41884b8b87a20c825b3c69b05325ae25acc15f2ecd2d2639480d32a461fca589c2492ddd2276185889d294916b639484db0b5a5aba57ccb9716b22e2c5b38b9316262e6431983f515f22d2420c8b950f461e2c9d44b8b96262e645ac8b932f5e334cc8f4af996b25ebc5898b5917262e5c41181e515f2057cbc097992bd62d9a5c0c4d70c524ffa589cb8116262e5c5ac8b93033a4ffcc928b6711466452291c5b50a452e065c08b9696b32e5c5ac8b13170349fc5ca4b75aa2a1a325accb9529862d641cb94ed16ea179c5cb882132522e045cc84152c112e06a768b750c7e209cc0e98992b3e198c5c08b8b0b8614d49f7c48f09b64fbac94cb95172e2084a768b750bce530c5ac87a711aa23e4a3e54c3972a06749ff8cd317322d9c3d197751036256447c94c315f217aca3e8b96a987334c5b38b95033a4ffc5cc977512b6235ca61592780ca088aaf5cb59172a64942048b992ace256c02988d7162657ac57c94c382be64849c585350ada158406594ed17022e2ca618b74abd72d642048b952ace256444b81592bd564965ac8b93071a2e54b14c7a72c51648e10588a711260d6ac90c5f529f5647e32b8b9717262d6420a881d2ace256447c8b950bc655b2c8ec3fd071a117ac8dc43329e964660b5934c810f05840439374b22f1f14a6b8102b22b079457c55b7ab6e203ac89c71b0d1963ce0b581cca94f1094a5355b188c256c2c36c7d908094e9e9d3848aae5b16042c1861f0c425cb2593d86d164e01cc0368b74b0db61b4603585d8d4e1222b71c6f32dc5612e27984a708e15e7e2fa8664aef714642a540638b860dc4031576382c617dc3e456ab85560802b15c0a904db1bcc136406386ce089403185d4abb35d8cadacad510422b42622c4c91889368e6d18823104236726d1cda3104a367aa36c81f304149fe4108052a32f0054006809aa27f06040d94349869249fca368347065a44fa1a4d5b5069246e419b919286930cbc1a49196ab6b447c8918331225151b693f9139066a455293fc34b068a0ccc93f50638a322dfa825c015001a025a688d06320960a6c148903a9a0302ac43c80dd10a221fa679c62903a5337e3a08cd92b69311635386ec940317cc32e48cb91962f2450081e1165528065008d0911962f249c88cf303ae31142b18d0128da33ec29b84db091e18fca3d8579104e343c408865f1a22170c3e6938b269a032c07784070a3a576466f546d940234244658bc903ae31142b18d01272233cc247946d2c56170c408938b269a032c077840719be60743b08d0f1a22137439487cd09b2148caecd4852d5d518631b984a8adf15bca3095f30366189c023850ca8c31bdcaec4a01919607945e448cb9196311450081df1a11232e5008d091196079c59548cb9402342446596ab1a01280631f8a01188a24140ed8b2a940306742fa865f0af2057cb558d010396032c2fa8b2b28c2341cacc94ed19f633cc26d848f115a234c4ffc6e131e5232e50089ff03ca2f240ce946102be603cab58d07271633cca6c862f0bb2032c29e8cfb09b611b4bb288d311a2232c37088fd09f6162cb5187e11a1d5aaeb55985d1656158c68481e52f3d158e2b1977ab0bb0784bcfd56317915aae50089ff01e203ec07b8b2b03ce07846848bc9033a18fca0981b4a8c327fc50094610106644c5955461afe63eb4358814d0c8617c4a308d09110e6174a4d5461940227fca3081633226022c595546187623eb49fb8cfb2fe61ac40a686430be206340c4979f02ba0244c2e94611656151cb555913b222076c622408b8be233a4041808ab2230534a32590f961e077c5c1577faefe07840eb8b04b21b643419f833324ed64368a783272281642e0f081e5167557deafb8b68b2136424c85912b065e4662c85c345065a4502c84d1bb22ae0ccc94059079fe612ac9735905802e0074081590389f25afac80c3f919dd63ee40f98fab1ff4fdca0586a909a563f60588284b1f71e2cc1058f9887606a4a97936b0ba61cfc0e958f7929e5134b5a420580820812bf5c0b104f9053e2f8814f2fd563d63bb831cb1e7539cabf58f18c8a137c2ab982ab1df0134015810d00f163b634886bd2db963ae34a88b331d311c445b8870aed75dacadb58e78e0a0a0a93ad8e7232e49fc19c9274b1cf639c8dc8327254d639e192832d2351639632a819d2b89638ec468f12b1c3052c0d958df8a5614bc24c80feb1bb00541115121a2420cdc8d458db833a073ac6cc8592b414d2e1d0934ab1af1c1413f5169a2d24b4419f91e6b1ab15fc2c1879ab1a7206c02958d18f62203ac67c66b0f620a143828806aef703c4bbd86130c2e14b4c66c5d10395632e3ec88069a371a949f686ec905b0dac68d40bb88c221c443a88b7105a20fc23880bb00f163260d18318b15f00ac34884f9307312ac238514d854e60e268dc2ed0482087a68bc31b063a005c33d82269a2b450c8a6834722410d861b081e116610d8668c8579110e347469187891a2a349441398010cc653bc2df85c10c26185468b95bd100e346c39183609a2b221c68e8d2310261e242ee80532f26312c68a8cd3315e344ac62cd2503c22f3cc628c4b02be631cbd58d20b18f101c207935d1a29) (ReplayFast.packedGroup 6 0x50c46b48d6d0f4e2cdc2f38d5317c2056450e8a1b32c2078459f819d0ac63574324848f2fda24d4449942311de4d6c2be86051a76358ca1094c91ae210ec07457ed9ada179ccb0983f311e358aa18cd5303ca2f8244bd4a512b2225c0ac830b2861354ebf68d691aa6079c59f58c18f1a1e9cc604d53afda35a450e8a1b330a65cc6b8998918ba057ca6999393236602c6918d531a5e3574cc5c7a932756626bf681df1ad165cecc297ed1ad2228ccb957edab36354c6b685f50cae6584af0863f29da01fc6b88b3718ba1e8c1d0944302be5fb46b15985920a35a42028a1b143a077c62e956b0365660e03f8b3c966f53b459b4d498ae6221a5a4c15f2f312cde6a399832bc2352c3d199210a6a18fc2fa865732c256642bc85611a7e352459b8d4100fe1f3426d8c511692057c1b097ed2f32350cbc98d32b30753b45ea99853116660acc2d4ed17aa65846a581d703c2314459b863f0af2351c443865f1a920eac2f58d430b865384b03598383c22cda2d4c5dd0f1216a2cb0d96110226614a3d9982b30b658440895a73309661e2209842b30b07845ef882117c1660e59e8821167d63663de87b9222959beb378836a80b5014c6c46ff8bb611b429b848f0dfd660616997ea8327064c1f6597f816661c28f7d20122da0cd48f7597da2da0ccc8f7597b91264d6a8b8c0a522e165e60f28bdead9700c4b6559779a2a3ea2cbac629039965ce0ef8c5ca3e7082c8f9597185de5bfacb7c36b2dfd65b601f8152b2d7011c242596984425bfc366880ca3e710748f955878aba561acb3c6a50f26584633d86eca92f4ff4b085495a92e5252cb2c4f72d7d49e62049278a9170c2ca45474d8e9a198acb1c63f0cc56586cb088231042359acb0cd69104a35b2a55d9610a7a52aacb0cd450a7234facafc1d717bd65761e5831c838f036c4288874815f071c057995bb1be0412cacc2db2dc9655e35d86db12264fe415d88b290a7214c06e59558d7e146406e872f10a7229442956cd8be2167aa1bc2350d7a12ac34c96cd116500ee01d9436b2a7013c35e8235042505fe02b817f012d654645e884100f5492e35e924ab29f095c0c083b6a437010490d53a1b0c64e82c12c0432b4938fe34086ab080a1e6c32181a327e5385e27a811b16e137de36e963d00f53736bea86de9953394c93f8ca91bee3934b16813d074237326fbcdf7329e391c93f8ca902be4e2c065863710422aac55481e71712603c0788e171c7e5a8c247853d11fa23fc468940f304958b60ce962c9bef49fc654819d18360eac0f28e4d0c7e539c6e6d94f1c8e49fc65486370f122084c3b80ad0f4e4fd46e6894d19a662146fb594fb29e3934ca88c1b03c2221c2bc8b88b2a349fcc888ca8b29f49fc654819d03ca5a7460d57ef87e65fbaca6d7d30909572e16c84628ab717cc2ad95cb2b0d652e2f7809eb293547c0da5947a7fe18a4a9a54e581de5392ca2d5090ba9401e80386ecb023123c29f8520aa1b1ca4a8656ad89b66042291c6070a4517f640c85e30a7a17f4b5688d111ae23f44ad86470bfe1fd22fec5e30f46181c2fe8952b28714e4bb289032cf16506370982cb27f0fd43e887a7072e25143bf97f3097558e69c5865500360084c3d97810205581e3c487a32c0d54a6b51872911fa2344a1195292edd1fae46787eaaaaf58e4aab593d8a7e546aafdc5e70f1257ea306c7d10afa1e24306894f310964ee40e84192f39239e31b85db11cd16b631885390b595566aac8190b27319140ce956b036933a60418ce92fa560e632294bf0a2512f62ea84bd03215b2e34a9838a66f06a43ec843b07d145c608c80be83f307e48b88235242907e60fc823b2429492e10896cb0db1405e80b933709564c7a7bacf750956441a7ded24b09563ef2c9bc23b238b12ac8e2504580624112c9ad301248a0aec9085933888603f440786250c5214cc2e881d2ac0b0e843d1881b2c09523631b878929196236c4693430ef618aac98c09526e9551e0b09546b25f1e341d29876b25b0c9c94958bbaafe2de2704d8bb1c1164ae00c801f020564a637980a9018e4f94135447f8f4e11fac92c6e10159647e0c58257031964562c18320b18f4d6c0d18c8cb0e760c405e88cf30e55d560af81caaa1f04f4a78548996be49fc584489f8fa21e2c1fe83a106161e9c44f86012902579c4a385b12a1d227e3d383c729125d5444f58c5829606d2c0fca19143a49fc4e453b7888653d29cfc0b3020534966928cc30f2232da692c78b0f1a32e2690c98718e7076c4f64c618d020c8a2b5c56b1a4231cc2058c609a4310242088c629a3f001445e884100ed34769db80c69a3312acb624a9b8ca62a6a625c16126a515ae206856a979f13e4b6244bba73e1e3457c449b8976016c24d4b3182c6057c22243619a3e0d845988bcf2b3257b4c0e85c30bda20446928d211a3a348c93f83ab0f46312c66b98c7303d0d866908b3106c22f3a598c5f52b32348c68c863f0cbe19842bc8827318a2cc2c4cc66b31ae5a24403587fa55246ec1159210b06760cc3de87b925ed60ce98187bb25f1345611b823122dd249e68a892730fd5aae1268188a3230d1c8c855eb866249d2935d26b06560d048c9526ba3360cd49355523849e4f7aa8ac027035660ca39bc7372b0d530e30f94c4a8a700b434984ab0b1211ccbea86dc9727))))) (q (q (q (ReplayFast.packedGroup 6 0x231449e88d5104245dcba681d713c206544ed863509b6183228ed5a7091e195c4b289af137a271429f84db10365dd403f895b132e235cacf851d0b862f8249ec8c514a123564c381d513d923162f4863f128a2accacf86632cfa170c29a938b01962314552898713662b12462c5e9091e1924462851d0c06136c5558a4d10362772462c8d712b65dd40f089929187622c2bc864f07721604461863f28f66484ba68811110e067446289bd03ae27b2462c05313c227c4bc989f491870ee432785810c7e51ecbac974d10222a94029819d13b522febac89ae915b103ca4644b39526052425989770af2622cbac888715322a1454a9793151512ce0a4810b03b607844ec89ab0bea578410bc15f2c7105264a295d902922a4c54785e300a6276410b8a992eea2574a26983b150a5d640f38976842f2a4c2328a950c6607940f394cb135625dc5258fad2eb21e9c1cb8a8b27821e247e541498292085c4a295d90bc260ec47e88d12eca032c25997492ac61fa60f289bc89671784c1d88fd11a25d9406588ff281e18c4259938b2ac6170cba786ff0fa20fd43f4878903ca26d237fc1e513811bb60f289c489671784c1d88fd11a25d9406581e503be265cc0684651f5a558c02989e0842f25140a495d9042e12cc0f3897889672514aec8149042e12cc010801b02060ee40f281e70962636c4b2819d1662072a259c9452bb2052410b84b303ca079c25893b712c912ce1dc86830c8a1a1c3ef98e50963077c0f3896a895f03bcab142178a7a085cbac8aa6842f18ccb5088ff281e5d64a0e8aa4829357640a48aa32eb22a8c5688945091e25fc29f84b30dfe12c445388ab11362344a1188f911861474bba94930c12181c56c89fd0dda085c52c87a7072e2b542578cd715811bb651d840b2fde0c0450a44b192fe2b44010801b0dda28ec081840b09620e5c52c816303b64e2c4f446edafd22b44376840f115a29641cb84b1aefa12c2456c43d29e91bfe06580d12ac627a2259c1e1137112c6b408a14895f1904ba8414995a2251424795d909da14dc0a4897f0af612bc25984b100de12ac4dc86ff12fe251426d8ad108ca008400d88ad220e235c080810312b65dd4376d3b715b112c64a28ad109da15ec29b84af096625fc23280130042006c2588099000e28ec08180d31ee912c629b84db091e12c4c2486ed13d112c62f3846511aa230c258846d1ef11bb60af853727dd12ce4bf853709b6179c24786ed096622fc468851d0dff034c17d8a3a8ddb25fc232806f13723eb456086350f1a1bfa257c97f15a2004c33e867500361bb44fe809b0daa01c4802414995a2179c18289fd07521b5402989e9095e052439188c529522b62462cad113fa1b5429b85e7091e5024ca38ac114b22afc49e88c5293e01a403989b90be2057caad44af95a21b5429b85e7091e235446b88f91186256ca51949f095e5dd452c807308da2b64a6789b92ea22b02a04c6d528122b52bf4c1db13d15d260ef89ecae87025c26757418bde5d3aa59c7e9281e52cab40c64508ca11a4c5c55c588ca119c2f985732fd14dce0b581d0a24317649b9425584aa5a0419583352241565623284690c8a5d22688d7431a21464693a93c7232249aa9e3d275067a49aa807c1af278d3de67d68ac09ac71e44a0a4d2f8d061a1c3ef863f31c92af60f38af89577079c4c94ab78e52034c7bc4ab382d6008400d9781155f040c9c54a6b83c225fa528c1d713e127760ac9595294926ce0378d62928b2adc4d98abd1a5e25144ee8aaf14d62aeca658a510812227a557c9b3157a2acc3ec8a0d8c9e18fc0d195c49367283455d4945928a075c4d94a0d9a5e25144d9900f155e28344a688f92e822ada506cab331ee0ffc1fa8a0d315a29aac7bd00f155e18dc6978e890f122adaba3c5df07fa50ea807c465201e2ace4a28ab313655d061d587a319ad13ee3f184fa956707945594d2f956e208455d4945ae822af44a289dd31a62ada4a2d741128a2acc2fa864f02be5f6cba38a5132324e2cb1c836f1a5d5d1e4a28ab30c9e17d40af974106a661eaba0c9452bc22aca4a2cabb156e5d042328fad155e17643c4927f13ba53d42038945157a581c22c948c928b49fc4ee843b299629ac52883f50fa21e9c1cb8944ae83208c55d56df8caa06a4ae253698f1218cc40f85e326d10956b40974706520ccc8d4420584aa08129e0c5352e822a2230dc6210c361752388c6f10d361c449e096c29b2f03446cb4733a07e4164146907a8e6336842058e068cd31cc433487329b675b7c6d98e70a85f0aac9fe4e0b882e102c662942f1c1560be83f87bd21515fb616c9402af3b229444056098de26552affc11f095a01f2abbc693095600eaa53c1730961528627c9090a8d31acc9d25431853e486a9aac251305d35c631998f72b7535b62ee983e9ad365ac0da4d63891e11b426d9577294214726aec7912c39354e40996089a77204cb034d2f8bea51a4c904a2f945614f45174d23833a57ca62ed5ff05021a0418f4be181964e2a44bc4210f52225a59fc4292f3928761ca839717bd286e9aa9357012d18166a98be10c0a07946b446059ada2cdc2f386051a5e286c62e8cd31a76354c5f099612f02532c6918d7103c20eac59f94a70daa0c141cd4a1b9aa6075c5f046059aa62f8430281d718b90d7e413835e8c0b) (q (ReplayFast.packedGroup 6 0x175c2f88ac12c0e2b52376c8c511460656462808f012629ccaf0863f0cfa057c32a85f52fb61a1c3da865f033a057c32a85f52fb6008400d81cd039610f41b781030246557204cc7a702b223ba047c8c5012606544c98093118a06544e2860d0bc62514232815f033a3eb4a7a938b14de101c065862f011e2994b5185fd120229fc47c93ff14f62a84523408f918a18342fb86ed011e0262376cab31185147e669987a832b06542328fad0a3e10dcb1981488a3f079c0ca974f0bde170c28f864308ca3eb437698e50f96271430685e3128a1e8c37f86330eaa28bca7089528eab54a4c9d89772eb22a120cac51f138a18342f18657128a1a0c343867d0cea1d54b6f88290f9606543d188c1159218bc4e08a3f0832254c3ef85412eb22632460c60d0f465b7c3e586870cea1e4c4e285e3128a18cc4608965138228ca4b2c4193276254c54f85412eb22be2460c633138a18343c489af03ce079466988c1133e288a460c4372c662d244b241958eaa147c566860d032a32a4bac8aba832b18bc57296df0f96271430685e3128a0654c1d47558a3e1914460860d128a1e8c4ea8755327627045204755938a251430685e313aa60ec47e94230eaa170ca70950693ab1a1c30686750f26195c28f88290c8a27145538a9f0f1226bc51689c1886e58cca7a8148935f2514341867d056a1ca43a4933e93471ca420c87f88eab147c322875511832aac4e289450c1a178cc1d890111f22354c038cd314c11d56322851f0c1a1e8c3168615138a178c4a2875515922a7c3e68539307664ec4a988ff1466101ca0792852c4a28423aac60d19a61954c3d815f03ca27044d189af072e4da228fc1a9138a1194233843b0fb25b7c3169479039e170c2e980cb2a62515c39187550ea21334460860d0bc6147c5449784932f265ca2b451f928a2a2428f8521091e2a124e2c8250c1926d6a9889978ba651e2462c60d136a27a4462881f13e123164a289b513d2265c30680250026006c01089c5139e178c2328fad118a2784b5a890111f260fa4e2c997136a27a43068945138a024ca4c89d4938b27d43d1882508ca3eb446283a113c218bc3c68fca932f18344da809313aa25144f4899713e218cc40f85e3118a191c48088f913b259d44ee813d1da227144f049d9903e190c4ec49dd93d227c440f899708ca169c4ecd47113c127160d189f108d21604ba786430b7a18ac3ec89f50f46554a4dac9f122ee183404989b513a926f620c948c936b27843c48637104228343ec89f50f460e8466b8937281e3d9a4d9c1d7134d26ae31b899f87fa358a4c9c1e5134d261e4cf97451455240e29c86310b5e16d4323890327b525fe0f289968fd328b42368a2a8c1b1fa4bac860c91831f6432984690b02068cad547e9812629dc3f488c112fe2b445a4974892ff25fc3f448c18fd22304568897f920a1832460c945012629dc3f48a3d154a5d244518ae119a6662c52d47e9928a024c53b860d11821fa456848c1937a2a9426d81a30c7e62b49c88add22ee2864549960b158a1c3424785370bd211b44ff95131182529a306c97f0c1a26f24bfc98718e6024c53b802100362d645a4810292d71e2456048198f46178c3e98819302924f647f983a91ab2b343c48ae4918b150429c896b2eb2276a45fc5390f1260823efcad5154e16b4572425384a6619a0a4c1e511890266aca85e3104a11947d6809127825a4436983a10132240447c87c10f8e1e343d38a54813359e4b5a8a9e8127052404c894501261f7c45f8ab3096123160f38964917f5d142f1882503ca077c45f89973076532c47e97a713891f7e0498149013223543ef89b9127a5d6455181d713d219540ce94cb118a2b6249ec8d501321f7c484ca6b13712356049809929da5d144bf81db156627a2049c1490132024c46a85f729da5d144bf97e91187008400d865502be53d49c588c330f523563ef8a59137247d43d381e112fe5d6455195b515aa18e42599741158112ce259864c918b2b541dc85810fde5e4cba6864315811f7e9c887de8127052404c8945118a024c0f289a2878317bcb36409388120e5c2f188250772009434383230c9211940f281e712ca024c2bb88bf076a136c3188539307649c478d88fd12120f04a5848c58132008400d85f72e8a12c40ce815f29ea072cb1c88c38886040a456c78929651f7e232801308ce006c2f995c50ae65d0a047c5f7011e5d6a28ec15f177d12ce1c08cd68293052456880990fd22b44ba2821783ce261a0a4c099042e26f49c895e1130e0524639421781324e44306419591fe503ca4041498bea085a080d1e121620a2c9324099928a008400d81490966230c0ca87df0202578441386870cea45dc3c9809912ca27044de89b5132e20843c480d122390266343867522ee1e4c46a80130036578404c88270a3a20840eb896b13c201bc3c490188fbf209c010801b2b3e17042e19447155d14760f0898c832b18fc1dc86830d0e065440891770fbe639428e8d210c7e1a1c1dc86830fbe639432b8013004a008400d88ad154e01fcbd048ad8c7e1a1c1dc86830fbe639493f89db13ea5e4c4f0451d8c7e1a1c1dc86830fbe63948bb856d2d026484c0f851d138226f493f89968a3b0fcc28e860d83c2261a28ec1d713e227d445689e0832b57b431f864f0772251432485810a3a) (ReplayFast.packedGroup 6 0x20fc34b8ef11dda3dd477a8eff0eb23bea802c57f32d63c6a77fcef11dda39f40178697047636cc435883f10da23dc7ba8ef50d761dac77f4f75895a01e4026804f1d6a3b8c12297ed0d721b6a486c90d1cf93bfe77f85830afe1b6c21784ab1dfa3bcc3588798921b00bc8028ef90d36464477b823b1b6621b441a88f7121a1d5c3b58efb1dea1aecb6e490da3223bdc8028ef91ef20a1c2bf86110b763bfc32e87591df624343f08f74a32318442dd87670ed219726d9cf79050e36cc9a05129856a0b8416c8efb2dce3b8a818c1191d353de67bc90310c2216ecbc851218b0216140f98059004e188c30f8097024202e2822c57f0b0a0604cb64f79a0621d9c77b9045232247d477a88291df240c43ab8efb0de244a47bc869f0c42171c3f7880f24d64484432886d11ea23dc395853d0db549ae7788eed0c42171c114822f04763b8c73e97d706d65bc28fac76b206146463b09030a2ab060404f5045a0621d8482251298d761d5c77d512196ce3a6a822cef92062187c308876b1dea3a6c288829909ee353a818ceff20622a4c7788eed1ef2411431085c71012201c77f874f0ea60c1477c8ef705de1f843db8d0f045e3b8a822c6210b8e201c40482df1dfe17142dd83070e9e1d643a982571df23bd477b8e7d09aa1f843db84ad1c6140c630885bb0cc129ee2558a7aa00b18442dd87612b993de677e857f0f2d3dd63cb8efc9e431e443c58d609e37188c30881b49de30ce41938eef1dd6394422a8ef09da3188c30881b89ca3160c2c297329c2f187c2bf86110f9e12126d9c68f0d3e635477e4d638b7661021f2c47107ca152a697c6450a21237608a88dc92db04444b648dd89e62372690c6bf2daa345eae0872e9a031464639d6d510ea214406e4be18d7600bc11d84ad15cb594c9a04ae1ad8612b4b294add84725afa56cc34132592b5627c8f3a958b1aacc6a4abf89ee3cfa55dc57f304d2ace1ae83cb04a9176e2ed9486955715142a18b9a954f38c44118e2a954b19143e74aa18b9e20142954a8b9516426498b84f726392a562538e168a4f19442e285270c552a4e6d9881d1036205c7374a8b95164ca427a90b0951713cc27c90a2951332a47284a85816203fa52ccba1102e2e8a520d077148241ea51dc8211c95249e22298970895216e1a4885b06bb249c51d835d22460d048aa4a3d947a49ac93a4a438bce354a520c4f320e928f6af591909477249c1ae8339067a44a2519c6bf2751288e37a82bb144528b637a82bb0152288eb7393f104d527361ee9738932700ac08d807892db01444b64987848e264a46eca73094e4ecc46e977a92db0b1c052960885db0dd41768d168fcb06a4ad746c18d82033cbec47bf811e1efc3f28a3b0aca25b23f2c7bf1476261c3f2896d83ce25b24c3c6830d0e19f433a8a3f145e290c3df8a3b103a023c23384690a561c8c51e87e98c66178ca138a588fcb1efc51d808f08d2119c29680f1139a11940ec898728a2150c51641578f12055a3dfc08f08ce11a42b0852b0e460d7c5218675110e28f45208a330f46204c3e68a590bba1e2431b895712b21b84a0788f90b161f943df870b0da6288cae387e888e712ac23940638ba6018a53fc2c11a01227e410889e94f700c4c7549f58c6e27d24cfc03d133d0f0e01583c28e8f18e43a34a778f626262539c699309529ae40f988087230e44b144a618c624482177c2ef32dd296e1b1995c8e6f01a482244e589ca1cda01dc69d00752966409952094a31dcca0045298c3e14a2526c04126a9291e05b98448e0f02dc3834a2fae7a023a515d73f011d288ea5b808e941b0b94a0186792d8d27fe2ec94fc93fb15dcb5249f58bba5dc24eec5eb2aa52766410947c93ab06b4bfe49c5904252024e0c6372b7515d631385748fe71fcca429810843b08741c349b98fb655a24d9c17700f526be3228643280d269e0548d1c933f1a84ad481ea93270164cac4595826a1654023815285e30bc4b6449778d364d024b5c3d32c4e2d9a1e9c03509ee0444061413987a604e49e54965a356468c3db91a8928b468c11a916c91df0ccc19b91e681df03bcbf548c58caa18ac2e481cc918707d4006802101624e0a460c201278a19c40068282834f5fac13e81a7039d20bec0c8afb0a8a30223efd033206a0cac81847558d365b0a3a3c53b2d5902362fb808d03151bb617593648c1b05acc3745a7996a32fc3c48cbc8a3f1d1cc9943c18bea60020cac96b15a9024e03f8aa2811f0654047860d012649fc56a40938126023c3068a0d0fb2147c02940938126204404780530c19024e0498195011e29ccad389b2832b077c047c60d032a024c1e089a70bd6023c53988c5033a18fcc7287cb0756169c9ff8a7b22ee291c4108a6f0f4e57bc31b878919ae04f4af145a781260f04462808f1a5e29ca1e0c6ed011e231456a860d032a26e42f589452b6a0eac3aa8a590f4e0f042d38ac1028257ba2d3cad508ca190c2d396df0efe1f64c0393cf15b10f064dc8a5902b21e9c1d595b515aa17ac32484650d0e19d409e87952be22b041e083b30f162a3ca3e8f21105d1d5666988c48dff1e24b3146ed832a23148bb81a90026009431f938e8a3f208440d8ae4832b231432a815f032a1bb437f85f50a3d1bfe37688c5032a057c04786550c1a2b6440d8cd329222964c3d8407072e))) (q (ReplayFast.packedGroup 6 0x3bfe30a98529dfb19bc33c96569007189440185329df7034ca864ef981d23bde0ce94c89de717fc8b94e8582be022a696c7d907d9333e31b87cd102e0eac3d187892972335a5e0d06f23320a2c9164b1d864e0cac8f347e5aeee07843f245918f1a333c58e859092d70a644b54a1d9d0a2f0477942ef85de28746964ef58e660a4c14c917e9de70e9c1c98bf29ddf171cbb54ed5873a117a769c16b087a55d2746d75327720da23f2d77703ca075c58a452588761f92175c2eb00aa14940918e869d171a6401b84709d0f02c40814e859d0a2f045e44e85872a2f046734e7b8ea61d6426a4d879b0e106420d8c649b0f361c20b8c9c9cef203c3ab880895072df471080d11939216e34b823b26811e6637a82bb04d51c2611a82bb10dd04262ea8611024a197c090861f2fb60424267850d0e121e647538e771d563a942798a828f33186c2ea81090242049426787090c3e184428683050606197cbed879932c2216c32c86d31c2239ec79f84a71d1939eecb08811052600b439f88071a07393440b8e4a90b7184409286231e8e0a6476a957903691e6636986110cbe042c3cc87671a063cec7438f450956216a681cd031d0a3cf4256885a9a072a0c74584a510b52a0e253885b9c222a0c0f281df18063244ab5818a8f331b4c7a18e8f1e923d4401b8a73094e22f4708884b1082079403b800501811c260928611060a0c0c32f81210c461d843a796c10eba00b438486af040601140da47098c3e184428687091d4e39dc7528e951d623aa42538659047633c2384c70932c20a2c73d8ed51da6129c27a86591c211c267a18edf1d1e3d247aa8f4b0516129c11d96ba8213175430881250242188c30f857f2fb6186c08485110eba1ab426a953d0911042618183052786048409287990e1226cc084802d1dde0a4c1458ed68e13187c2c1857f0ea61d7435381090906501c384801130f91e6618183052786049409099610736401426a87150ece340a084c57f024a187c30885112aca0c1418182fd0c46160c39f80b1330209a42958671280e12840058109039a0f343cc885a9ddf39dc7558e95051a65841cd8eb104761d9c754486f805621ba776d41303651faea0981888c1756140d94609a146046480642b18d5e0ac428444ff8c12182c3f584fe9dd70d74c318a3c9dd34b6c77492808faf1f543eb94412cad3ba61e292449dc746ac19491989d373a6c7d44e698bc617647344ec5801e026a74dce9b24110206040818a999b17c46664eb985720b04906489b9136229a74dc23b22dd39f62c299149bef1554a6a4ad5a95e559a369c6d315aa3d1a681cee91dbe08b474742e985d25faa670c4c32a3130fe2d580c888573384681842b187d36ce7608f4f0b123cfa177c3ab143a2f42120c24105dd2afea2f9700936715fc2e285bb2e4a400402184d48da713d455f4581add221fa109c19102a500b62c08ec50b06161401682ab1dde084c1258eed0da60c841928eea8da73bd473e85811d8a084c11f8ee3009e093c77b802d04523a6c01582ad1df20aac31186210b0615fc2c283eb02320c7c1a994f910e221d445b883f315e01e4779849d27c1084e2c08ec5005a0aac31186210b06161410986d306420c7c1b183e88da71604762802d05563bbc77585811d8a0cbc1988eb92b0a3bf2109c5811d8a00b41558eef08b23bb2016c5811d8a1b4c9fe8ef51cfa160476286d310aa3ae40168229047e092c1278ee31dda3bdc02786bd1b663bcc25589b310724fe4109835306aa081c7754db38b024dfc76246d39dea16047628efd0da636cc114823f0496093c7718eed1dee1a4c3dd98511dee1af473e804f1de600c425586dd122624649fc883f04260e3c03d4db38b0255e476246d38b023b1431186111b663bb43698ef70d522e5c0dd46d39d7216047628db31dda092c9e18ef30b123bd42e485bb031617142dd8ef50da6134c73e8ef3095615fc0b98c069b673bd473e8eb9005a1604762857f0b9216ec1c58177031e36cc114823f049e3b8c77b804f0d7a1a4c3dd94531de64f8424e8df69b673bd473e81770b023b140f8857f27863bcc2c48bc5046208f47718ef70d521b1c6d94ef58b023b14b4285811d8a093477d95851dfa3bd477682ab067a3bba77dc5811d8a188c3088efb1d723bd477685811d8a0104126857f24365c3c9e186b31dee3bcc77e85890f76341c1198ee32f8e448277ac5811d8a5a142c08ec51dea188c3088efb855606ea77ac0410afe16140c081529de3010cb924eb58d2e08bc70bc6bd0db5243631195608b033bc47768581208a3c6a351c49d013d160630f85c50c2216ec73e8eff1eea3bd42c08eb5022a385c48686a30d4e3be42858ef3099e13cc2538b70921b3bfc73e890d045a3b8c36381f31b671d743a9972c921b385c7ba8ef51cfa160475a8115009a171430f852d1de23bb477f8259121a00bc6d98b25165221ac29e97969c2f0c0c7bc45819eea3bd477f8e7d005e1c54771822d009e36cc435883f0b02042c03a807902e612742538eb91de6011c70b45819cfa3bfc38a8ee3045a00bc6d9886527f244a4436883510d651747ba8ef51ef20a1c310861f0b0616042bf85c50eba1d4c77c8efb0a561c2434d8a732df664acc3e8ef309da4e727bac7691dff3bdc77f90311cf93bfe73e802f047636cc43688f710d6) (q (ReplayFast.packedGroup 6 0x1392294c6190a510b861708125199502ee01580ba883f107ca4544bd8bee12f2a40c63930e527fe31789fe9c17106470544b3904212ca2d4c6370b512e6611a99569347100c5cc489d8842227204cc5eb01310f4e05283d28e63268c398464d90421932a3ec2c12df102be31380ae83f301a40fc54778a6e57eaa1dc4ad326d177e2ef943aa8e30504c9748fb8d7623eaa2fcaff28b349fc57354538eee3332a28c1d7198d511e2e787ad2a4d348628c82c71a4106b60d684e328ed511620484111689364e6c98c6d01a632baa20c13b01014f762b893dc8ca319443d997b2a84f5f141d3c4db074d02060af942b0101109633a86870849179623384690bc950261308d66a80b4a9491782c121d111de23b850ea80359f457c53f18972026a936d2ab233a0cd493653ef87961b129edc08f0aca40c21d3c5372a350e4e1d383929b1f363cc4f88171cc91d261738748943715fc50d53cf813e3fca446c88d11554f0646895f4a7731d649784b75a70a2dd26e5d72113f5240e39489033275363ec4f8e6699fb363c6e5820b19f94ebe688996099cb36346e3820b19f10e9e1ca83a719c94e3e7038da104c235aa1cfc39f177127e631e89f8a6d311b497353658c9256029aac419083631b299fc40f0836322a43dc5f710f5453e20c841b18d5401620a840f1b5d109621284692ba2023a7d5d2e9236208bc90349a38832103c6bc452388321ca44d185232d5d2d660788b589ddf117c7d589a2909b21340704c85990611b464245558aaa1e72723c5d510b2649a21ec43d31e53916b06858e9c871e447374e418e82520a71bccbd1046330a707c46d193137be5308de89b8b0a0400682029b1701547434cf38f621104b9a451f8886147cb24808f2009147e221851f01fa174c0e849318b82170c4984ca188764daa609c80d1016174c67943ed887606a41f64b43873665848a2415d802e0574ad0439387262fc2498d97510110e4e1c98bc691132d442058b428b630c2c498834f111216c42d7997a967f51ac76a43c7871a0f1a566c0f1275d2a7e2569120953b568c07d802693f315b4c15455f8bee02442af48cf919e14aa4a9c7a9167d233e312862707cd226e2a38af88faf1f5cb9743c788120fc4185845f11360f1a364cacd1596009a301c717322517a638186c90e911796299808e8a4363e499b43c193f2391c30183c1194227e472385e91c8220746e287a91c8a18cc0f28c1303ce2be4a7a840702be27e472385211bde1f4c2f48e41153e2a742f2980f3016233c4a9495b884e065c3e9895a8a4317a47208abd078232844fc8e4729a6362c2908e4493f327e41e08ca093f327e46098e431c1e37bc2f48e4129ea11046e283911c89383e4fc88a3182527e62f481e51c8117a62f4882713f117a67218e451c8e17a46e287ed12b223e44fc881129da383c2f3956c913f102444f48d78fb2235a4fcc9f928f62be24fcc1e12b4e304a4adc3f91139235e0d48655087654c4777936a8bcb2a7c54e85e10bca383cc078c12919f552c70743c19c86634c1e08e468c0717a472243c183b62be40ef8e4103ae0f0460945e98c0617a46c546038c062be40ed97811941180ea7286028fe7078457c45e98bd2180e650927f1c8517a62f48c13102e1f342908af903ce3904c9095630196390ca7685610f46383c71b87290fe517a60f081d715f23284290c5210e461ca48a78e368a4314844678e408a432a7c54e8521182617d44fc99208a43158c71b93911c1e123c99f895b11ae205c3e685e90a4214d4301533f902e1f343f687f71b8a101cc8c4603b242180c60983ab1c85233e40b87cd153e2a7431981e51826057c467980f30161fdc7078e37288a2572301c19d0c7e53eca7485c329c24cfa290c51b0a42180c065954d271605ac6e2533f902e1f34a5787f6919f101c20794911bdd1d1e3a388cf2c494a16942933f23660a6c824533f852e0a648445285a14a475414a92f29f4f08bc7d3527786e60dc4a02452780c217143158527273d49d60fb81f1069145167f991bb04764be2822d09125fe0a4c92249fb81e2159439c89fb228a4e2c2e890450c4e184c0da926b807e04a2686cd0d119547d61498fdca3233f8411a9200a2e72a4c771512db2fa44b25e4c3a1073e0e745e44ef58e82453a4fdd14f0e8a07d40f880f10ac60c0c182874f271605ac0af83af13f64d2c39981e513311cce77a92350e660a2c8d249fb946e284c4fd839d03ea07c40f9816b02be295c1d7820b1dea47fa8b4c1e51385453e07885650a5e246c31398cca28b03c4013965f2ef2592a686c8251036343258ecb1d24ee46641a09298a25319ccb084b1d963a46ac19a92d0a243013c35e963e8e7311a439c50a38c26185c05c503188ce11a4295808e9a9b14ac39f87450e0e14b2266cef10999176e31a85da9a8352ac6ac8d4d0a86350239cc467208a023a212c745011e1ce2211d031084631ac2128cc08efb1e34b4743178d121eb401383170ef941162b2852ca063108c6445005aae64e0a7bcc27d2fd602d40e5459facde167a55fc0a9157e2d9a771d90d1dc644aa763c32b1d8d3dd68b48f559eaa0d041a1912a9eab453c1a591aa9e934aac8a2834b23393d1e02093c49e8b01bc61e4f3f8f6205ac1c3994705e20742407c7d50ee6203a79dc8592de50fa61f1945907d1) (ReplayFast.packedGroup 6 0x42c1828125024252cc84881b325e23fcc908802b2ad6013c67280770a6e2ac2050d563060a03ea043c42301425e04050808708460b3416e8ddb25b50b3617d956301f70e4c5df40a18846021c3c1873101422da45cf8b9b059a5dd2050c73125b619f4afd81e1014230545fd8c2f0fa603ec44287eb0602660451a40fb819656bc4728c1c8143028407d95af0af64bc207dc19d014203dc07d868328fe61ac97395e9121e1d64c9a836b07424aa2050c16b1e6a3ce4aef85f70f925fb451b92a906de531405095af1d0e4bc43ac9934946f0e841ce8d0891cb546c2da950c910b157448747838846021ca9f95fa8cfb35e46d0840f2c0e3674166c95f1162523a043c423010e576c220998725b61d04ae693b9059a102c6f8853b1bf10b366c6853b29b9021e2118087276e0bec9b442cbae161b5a043c4230cfa021c2bd92f12b5e39ea043ce410196127404395c7229e1e0c0f08b6916b60e54954845f114e22141658723059a0c0451b42cd96b65bf44728b2885970b2c166826104165744594478397f61e0c18097eb146b605c5ee478397e25bf44728bc6810f127433e8e410fde0674a7a815f28fe101c3c180870eb21d3c51a92f125fe2e0c27b9090810f021c1809931146f5fac1229934810f5bf4c9a8e870762021a51ac759121f56bc97847839b1a28e451a8b4b1aee36646c8853b25e21d643b1876926024bfc97c86910de21aec396892b122e243c36b8783105f17749c9467d9c821d0407b80fb146e19f4ae3882f03c22da4b19830132165facc0b482f982a20bc9788763185a4bfc3868bdd06021fae04f8bc72bde3fca33ec19d02be51fcc3592e71b021a0cc9a81f32966089c12382450cfa1faa341c1f531fa1a0c7764d819b1a36042368d98946f584451b87bf2b8e057cb064e41a1fe558c9c598db2b8e170c2e885d302d23904401857b2c524bc473dcb83171a14dc5bb48038e82200c4034e41a1fe3904b148b5b15f60e549549633048a095c9088e7b2c1558ce5ad8b29043e2392b14c1e101a63072b08c74101f607f431293b1100e64d43d78226ac1b568c07d81fd2826184cb2055418c2e18542219540ac170b1c9805609b20e4be2aa0d54110115286a5092e6a00b1c14c7e4ddba00a381c2048ddaac0f36846bc97751b3957ee223873125b55746114825904ae092c12292f91fe646ec90886972d86594475a55cd96d2102c5a555c7969656d60f08be8ab5f0474848559dab3a302a7a2cf45175e01c45d35569976215145d754cf95da036457b4f4580da3d129bcd37915cd4da650e8bbf876a4aa2450c26117b91df6726807f1ce1108e211947b29da59f4c3592e72b4e55a4ae681e12b41108e3be84231142014c17e934e91431df42118cc1197a3224207977512be22c417d845f0752310a3bec77d00a6571c2fc934f1c92065c2068bbf2bb639bc31c968325022284c7a87912fe6398a5dfd5c7081a4b6c5688acf166239bc04595ae8efb32f4a6795d1197a56d43be8305197a2edc1d583b725511df665189e513d2058c0458cb50efa325cc3593688efb27a44f28163011632d42ee8ca30bee577c0488bbf1886062c1c58303027a31640fd877caba332f4ae894cfabb6533c63d55eb85f60ec2ae8c7e519463224635840b25b657443a089270c2a189431481fd28fe35a4af58c96ab7f56fc46555ef95f601c460455eba6d232d2ae8cc6b195a0414ae88b14abd33924731846d1c55578e5cd807f170553a62d394e8aba3034c87f556983ae55a2707cca51c1e32da642cc85190d5736ac08af908da2c32ab4c1db15ea014cab44af595fa01fc57a55c79be201fc70155c587664aa2ae0c28b212156ee4c39210ab6b15ac22292daa813380ca048d9cab5f1e5c73195ab8f224c0aad4d5a900fe4d3aad4c1db170556865d88bb508da2ebaa50d4a125fd56563c496ecab032c3c0f08bb0aaeb075c0ed956da8be2bf2ab4d6352cfa61ac9738c0b182e11b46125567a5fe40049735561881e2c2a211c44b08464b6a456c7a30f9a22b2aadd07123360a2c9175553a0e255368cd82992545552e3e685deaa633d1c9e28045031154a60fd83a306a11ece2f8937f2cde5b3210ec7b30439549e3c895e9186154868da832724f9514e8db908d0516490a2d1c5f128a6168a6cbc0cf1b2d37de31e82af1bed511e2ae94473045546e394853b01a65e8aa89c7910f1a39d2a7ec2051fe553a63cb9302a29f52dc2058daea047408c8a78cc0a9cb20444109861152553863c58604a99f32fc44f8c88a993023ca22c0f10e712226a228888a9730844ae0872ca96f10242088d78a9675bfc11096fd0f5e072c3148806a95f52bc5ad48058caa119c234808f2fb603c4299880503a11f3e00687cea95f2da444f8b9c97df2fb42368beea95710642078c62a953528c5785393872e4e4cc0347cf89c61f3aa53c4d93279528e3d383970965527e03780711799524e20797aaa9171064bd544b38c6e12caa43c3fd0c094ea611693a8913b1f4c44e5485a06259729e3c6912df53cfe2208f3e957f0a3455f48dd80622372239c69508e525ae052896a8fd3207c3f443d385320f4a326c6370c993a2e1c593c69a77177469d40638b92018a665c23531d91096233842487db1f641f6485b805e216a539c4f91d1520b60188a728c33017c41644e58aba)))) (q (q (ReplayFast.packedGroup 6 0xd4348811112d6049411795bb2601243e97f80a702da4b9c848890f132628e6143937e932705b49739091014e243c35a8049135e3fcc24e8f351e72264c97884c125f21a4451c90ff0eb24c0454092451732484411f93f695030a7c16980b1127528e60b692e70d6a0124848802b014e12748b88847107a63bc114940a932705b49739091014e243c35a80491fe600ac24e811b09ee0324423883d281608a411f8993009e4842487d1bb0532127448792f109824be48a287592d764c02487d1bb05321a6c7f9802b023613dc09280c92602211c9df93410ea64512175c6af0dfa0a9c390416d85d605b448792ff146b1abc515c2ad2435243e175816d014e127484887eb121e4bc426592f914560a1cb424a2b94e6517449193c7133f1d64980490f921e0a1c149921b2e1e491433892f904d243fc472c0a511c9243e539945d12461a6423896fb01520294980924521fe228614f873e85d74244053816d05d64bfc8dd842311420a2c92296c10eba43fc97c82ef11cb044425148a1a122029c0b682eb25fe108c8dd86a1093a11c427a82ee910b160443c4471806e347423842eba37600dc24e87eb14e60a64a2e88bd1246212c06480c70152029492290ff05d6206608e92f085d7132c17592f9278e4c020b6c0a702da20643b182ad08d6548c268481982da3fcc8488037014e127497f869909f229cca2e88bd1232212c3878287052649149e6921110324be4431c2351c2d2066354824f0f03080c388c04503651c3e08c80c882db3fcc84880a7093a46ec350816d25fe108c2dcc19b05df1d8c978419b823613d4b62416da3763fcc01b84f914e60a644cf88bd228a08b4425921122e21c5487f41238246026a053d091014e05b43ae876308464be4978982525ce128c08580a7212205b43b192f1110a1d7497c84230e9e01dc01b84a3094a1a54088854108e243fc70688bd2d821c3c425924523760a2c063416d814e424403b865725fe066c97881270ed21d642bd92f926021bc438791bb053216e49738043329a027ca9995370602095c0b682ef25511c3e12680410136016c02a85330cfb184ca5f45b9a122640c11c8229255213c689f809e83374bfc29a88850336042c181812121fe029427892f90eda261c90884a325ce4f8c8dd822f12d5128e25284a289e31d4cb30970f26024b9c8dd80370d320a64092419b910a4bfc0cd92f9023a2dc425292e727c6010cca691bb013e0a641808b38833722143a9966126024b9c01b8699023a049414382992e1e46ea092c0c927a65bea053d0911e6a3ce47f980a725fe1d743b1842325f24bc4256811b03360c0c18282fd09464b9c9f190012b4a46ec5a18643001a0a2c09244a389ea1a54b62419b9fe61d8c978811b0eba4be4256874f26023cd479c8b7109ea19f4973864327c656948dd9145001a5aec590828705160bec092c93b2489029e7f980770cae228497887690eb24be498080a70a2e15ec0858303060a049487f80a5025e4b9c9f18862825f1a4427c8d18814f1bc497c86bb0d223fcc03b8f331e6e1c3c97393e32376451414c87552d7e1c44b5d886510d621b431884f12d42178425188f511ee23f4480872b0e5e1b64a1187a30f9a2064c4185b9118e04bc053819a8e1f1bc435d8691005613e425598af150222d4a2e95b111ea248c48c872b0e1e1b6c36b87a30c6608f43c08fca9143046c27b88a116e20c0c1828d3f19d60a6414991bb248a4f3490882352a464be2450c4f7023600ac25684a725f24b9c3a993e3260246ec37882990d3630fa211c0a9014a108c922488589ee13d497f982525cd218e8dd829916851fae27b84f925e2130c973477daf3e027a1cfc22f25f10d5e1ab94f8843355e40dd41eba48a0a4c84841e987420e7a03bc077315207a20b6c3530efa4aa4114800b009605b410c84992422019c12d824d25f246eca7c887110ce07ac973834129fe4c0a16fd59d175d07a60f4807719a60b7a3e4c38113891e0e24e857a85bf07a403b81a305be51fc4518797260662d47388dd71cde26ac731477d84ae092c12c82451fe646ec97c92110d2e1af49d442dfa3fa57120f4c07705be0bf40f4467d89ee13d4ab341e983d20b7c18283032b7e014c6b381fb23760b36abc81b283d307a465182cd197a19ac66084072f5632fa211d6c121fd0b360f482df060a0b3216fc423315619f416f92db08361df216fc2f7056a0ee416e82df05a20b5c87f9301248a484405586f50d7e09bc44088a50e5e034428c8b8316764bc43b192ff0e1a2e7233ec7e5034651fca74442383d2101c3f281a328fe108ca4c934f00a6330465a948d197d108e3f281a328fe108c180934f00a6328c62c8c7b196a32fc1cb870d0b51108e0f495a905990e4e65180531c910b366218c6b1e6a3ce42268c7b04164844cb8985f0b82632a0f4d2db03d2440c335902283d331ac81184110cd631ea07dd5e31629028622187431825021e2c48b2680ef108c0ce9545010e0bf4211808700ee02840b5938b269a0c0c182812101de3fcc84881b3248a03ec954817917d222845fd40fb86d655e490891bb051608b41cd40a1970205aca15938b1f1206741818683248a06cc0dc938f281204f4bdf862d2c0901de0438077060a4da203bc423010e57ec050810b037e05c40f48863107a057c0b88ef51456) (q (ReplayFast.packedGroup 6 0x9fe143827e9ddb4dfcc1c4e7b982a208c60c4e538caa6512720d5092715074ea8481d29c2f0054140490794ee241a01dd3b3007537e655d87969be30f843bd83228e931c0c36587489bb70104b9440c98d7e52e2062c0c5000603226d0cd23020936062e38621100d34fe9fb9838883f401c549415b82b6107a68ed4d7012d345e0158078887f10fcc21424181620902681cd03104620747294af7964a2bdc0398b729a1f3d847f684f91fcd067e0cf8152987f1bc46904c139fe23e1419b8fc8979f1eac4034b71905634244118d0e9687563c4034a9f953e2e844128b9c953f20844118b9a905720844128d0a8ee358d4a8c45b98e1a2e92243c6bb0d7e4822231c6451275108e34d96bd0ea90b1624e848684830b9423140a38d7e345cb73407781461d3c03b84ed25fe0b1497c86912122108c2dc822904823fcc3b8850f0d6a4f0ca189867050e2d0c92242418b7208a4211807701464bfc16292f9212213b40158235047a484495482f1279a090487f924525b60a4c9e493e52dc516e6211807701464bfc16292f90d2213b42dc8ff3130e093402092110d7a1d6428786b5278650c414392450de64e9c38990ff1242048402a89170136127436d45b9a5fe0b1497c90910d2200ac2dc92110ee24bc440cc11b153d1dc63ac80a28b73028c97f82c525f24244211823f05e24f3487f9245015604340978bce88470b1497c80a32376108c8a2822f2b75108e03b80a325fe424401a829909da2d9c435884901921d6440c42c58ea6028a0f5c02f2d8621ac41f804f024b047cb6940a380ee13b49808125014628d47f982c525f207ac90882352122108c01585b921fe5b04c9a8a7b2dce4b9c4388507108a4bc408d80c08b7300ac0868c1283d70b1497c8125014628d47f982ad047e4f0c84892e7320e108c34a85b8814704948dd80a303d643fcb60969283d746ec16292f903d648441178125260201dc27696d510e221148488423006a20aa0f5d1bb01465a4c0f5812500ee0b3ca1480b52be500f6350803d045a013c25398e92da109ae026811501b9028e8dd807709da0b1497c8697014649141359211045e4244177cc3f2c4e5ae2135c1250ee23fcc98086f503d601dc2768247073608e49549091084630fc42193d910f209ac87f82b5057e0bbcb7e477180ee13b442d8b7110d5028e8dd82c525f21a5c0f5812526025b0487f80a3242208bcb6a887110ce5ae484840a3a3764be434b807709da3cd479c8771059e50a48488015001a00740518035018e211c9df93410452451411c8223043e4aa4366836506e2391cc84818731912dc64248d1c858b1d7409241eb824a1c7c03b4125824a07ac143968516e107ae092828726024bfc69f82c503d519062568b98858b3fcc97f807709da4f34908952325f21a4411a82c5212200ac3208d8121fe04340528c128c8300ac11a86410a0a4f84978849d023644826c0cf351e722a0269fc12516e34bfc8dd855385324242162cff316e24b9a092d30125fe01dc276812525f24f1c48e892127b24ecc2a982c51fe634fc9088d81248a1e6405490909b030934a18829f0d661ad498192e7268a55e48ab4d3f8082093479a8f39279a0164922887921fe0484bf682d9308e026cb7881630bee2162162c553260201dc27693c71246212449093b3122e24749fc8f351e725b2c9738d3f242208d466588b32daa4bc415a9935058a43fc2808505053e4b6c4e697ea9a7f01dc27693cd248a4244054802b018d154e980807709da4f1c49188492376154c9228d1da12230fe01a94388aa701dc27693c712424efc8dd892310921bc42a99211045e2d9c8484553a376216c7f9807709da091c16796f1212200d4b5f80c70472029495490ff06ca2e4cc844125a5fe0494a7e9091260201dc276802b0aa6093c14f93de824b4bfc980807709da46ec8488035024a154e92280a9018e210c9ec88792e0243fc38a9934824b01dc98092ff024a3fcc8488d192422154c87f896d187d154e12d812100aa0b4c743855301361da4a954d1984b61b1c16796f28e1f4eb4b7d4125a3761a6c98090910e1e0494908470f805e01dc276822d2d8621ac424870e824b46ec017869b00ee13b438a90ff021a049261fc76925e1304eb6a98a101812fa634893c7024a248c001884901892f3e9fb92e6977f0a1c9e2412380aa048a5c0c18101392dc6c8396cb2faa5b5a5a5c02f2dd6216a515c699179d1e0e28b8782921f1a5c35e8eb5122624549fc8867042200049a047ebac7a5b5a177c36b25b505b61b985d4814f4dfc268407782da4b9c3f586ad05de28ac0b692e70fd61ab484891bb00ee0a1c14593b5248901de0b692e705de598497c80a709864bc43f58ef10c86010c23280770d2e424401a8423121e211c9df9341045e48440f9805928e9243e05f8547018d0bbe0b692e705de1fac156937e85df1fac05390911fe612745a5890f02360bba5a5d1bb1fe60a2c3a7924526025b043ae90ff25f2451434b86bb132763bcb1e86da921f424421191bb005602fc42393bf10b61d7497c47eb82da4b9c053849d21224bfc48784c70986010cb3087eb132609349fb4b4381521bcc8ab871300664f524c9d2f925fe4bc484891bb1562484479a8f39132643fc090824705b25fb4b7e984702c62162558c22f1d6a59445b349938532) (ReplayFast.packedGroup 6 0x15142a38cf0920f01dc03386e505aa1c0c6c586cb1526241c18096ff044619acc1b4d8b80ce01dc37282d51dfe01dc0338b711d361d643a98fab0dca0b5454987411b160c0ccb08a7703664a1407f81810769362e54f8d8b1e6f4ee479b81111fcb43e411790c09e6f410411790889d371b9416a8e9b1dff0c0418299612d161cfc3d78da30a432a4c54f87410a42034c06793ad1f093bc608b990e9d371d4c6e18b709cf7343c8c983292245343e193833f227103fe07f8cfc98274da49754a1d85920af49214801900246cc7ca823d23352006400823704723faa400d2a104763f4a21fd2f5247e0b0487c40ff846608bc8cd40af821e04647b940a1a11a416c160902080cf03fc03b80a1015e08fc1808305087e2a4c1808707049e1db4182823f049a07c432986cd0fe257642e085d30b9e200450e853300ce15ec26980492aca4ddc55d4a1d8fe2092c12699811942214eaaf87e4887f65846d18a9f1a1e02f41b3d08d20aa0aec82d40af814203fc03b843f015e2a4a191c80306463cdc90540af86060a7c0f883670ed21aa4818967b1b464e3c0578e9b2e2902be54f8da31d7202bc0d981b9008a047468789af274e422a1b3c76d1b02194c181829f16e2368c54f8c13101a214c74d96f130be0d9c6e4857b00da17dc73d84bf14393a6e77f9896943b194cc2f83670af617dc1da8a1d2ec1214e4298e9b2df9304e54f8b711d7206cc68793f718262e4c22e97609a1f079c51d4c138646343c08c9054887f0b3407f435989ea422a050c0ff00ee028454943239006343c11a92f309f24222050c2f705f6028416b8358842b202c05a975e814362ac21f82f705f601dc17e8b71182602843f295232d0a4f0c9e28fad001e0114a6f88070f560c8cb0d821498270b741acc80b2af2537a10acc13042a08d497b9151066e49ea10ad20f225e0cdc8f840ff80ee03fc372821506b209d454946838d0608ec7f78f7305923f92341d1b721820b248d6427586020c0c3418275319e3a6e778989684eb244410f822104ea632c33796968d071a0c9d74dc39b863a6a9d7cb711b462a7c9d790cf021e41529d7d3b5045e4bd416390f88d072dc454f81b30d06370c82a81191f511a0e058987100aa00fcc238ca10d050d661ac8a929be32aec3cd47afa1f6408414c90c08dd30a6484145b98dd24ed414c8df086b3658474b80ff250a1b9410a87070eda360453b8da306b20c143f885c10b9e1ebc2dc8533275e15ec77e8247044e134c0058015050224ec33889ae8b731b94366870705d202c42dc8ca130e14ebe37485330af612749da8ab11be34bec16390fa8fe3201cc6598d68d9b4dacc6b880a8b732a7ccb08e97250a1b9413499810e0a068c6508abb2c464d3c84787b702323fc21acc6e514ee6584183812716e24f7c77e891104421b34c6542158dca0ad416982d1059e0bdc17d82fd32c24a1477e86bd16e208bc8da91b7218241048d686f100a21fc4396892b106208541a98359232637c468180bd0b7137c6373880b003a37c277ed3af2415089621f82d71dfa08926e1cdc327bf08bc11a8f94a7ab1b046375103b0b6440c40b8e2ea75b209465651eb8d2e08ecb93885a9b933ee47f782c11ee5369eb7b8d9f103a369a6e1d1b31fd608b49044803a5be3f9c11a920486cf0d9c11087af100520366c08653308620342e0985e99fb48248b7823923f5214eb7e99872b95207eca088fe8dcf62acc73880a81ff1da407f8303060a0bf437287070dce4bec975881f21f62a4c6d18a77058e5c54905481fa36a422ccb08e970dca1c5409082693302482c7f686710e0a068c0d9822d157619642508cf909ea4b82373c6e501fe0c0ccb082fd060a1da49d68dc3275e1b9c8f58d0314ee2dc46d18a3b19fa082c40f8dc88dcf1da418199611b860bf437287071d2e09a4cc086710e0a068c0d98abb0cb212849d38a3a81ff1da437281f501fe0ad416982d1059e0bdccb086e725f64bac84590fb25ae482c08880a50a3201443f888530cd11b9e8188dc323d6340caab967b153e1b9c71c40ff81fe1b929e9c1110a3207ec59253b5a36e0b1c86053afa0aa0a648b746e9a11a0b1c81046e585664eba07fc769206207d407f99610e0e0c1c37486eb0dca2a4c54f967b28c6201c5508e39200f4bac6e1d1b10532421a07fc30101fe422c3b492eb099f047454f40ff83ea1da481893ad200e370c07f800b00aa018454993b50dce1b8cb3d9463015e201c0dc85c1135e133a9dac769153e02c49da8e390cfa637a6e1d03123d6340c54f8b711b464ee41058a3b0a82152470886e70dc6520ca3198971b8528ee51d8e48a773415408890cea3d74e9c27b9661211a41047b0902120aa1bc48f550078ed24eb48d892071b464d1407f8055200e3fa207fc1f520623a1c05880ff276a1b9c37184e519be2a4a9daca9319425f24c7e53adae2a5bbc00a98cf15254e9ea8884f709e642128f5c22d1a413ae675c920d23d60b04867538fa5da48f416082bb21ee1c549034eb9a71e3ae415d90fca71f490c16390d8a6d348f414691b09c735b6470885490a7e38e29a2d2ed058e43da52cca591042206c5d2412f814a0434097514f8d7a1b62881d85b1c59401e1168b70825b04b40044f859cba208c72c4e119c22384c40f8e149e6f13e482a4f3395761222778c615248d))) (q (ReplayFast.packedGroup 6 0x2865909483164901de03b806780ce032405082d904ea048412389872de65bc4367876306e2661c549437185b20414ae580b30a5509d606480a105b21c5403383710e9e1794b7e8b7104ea2a4a2f2c0670ec60c143a48a9e84eb09d4406443f8a8e2c821b8c0c900ce0ab411f967e844b1ec4abd40a7814e1e02050c0c900ce0284112837100b2091c4c38a352de25bbc18382a316e2368c5498d1d087e203411c836b2809122e3378678844b03240f982db0bca0dc402c8247044a2a4a1b8c0a100ce1d8c2458a9e82db0dc40b6432396f22aac5c240a1860a03240338b8d06061d7417e996106462a4c6d18b71014235cc1ac40a19056028468e8d17051608ec86c8dc9143a5bc41b588148cf319e43904d1d9a3a46da68bc43f280a08f411c8dc91a2e514c68ed0c105824602153c6fd054e1abc6e2460b8c163d82239c03108e52e363a78066921702945a54749921604743a4492b826e0c6a485d08702323fa23c0d2e91fd212ac96e460b9f720a2c7ca44cf8082502a064c0670e9e0322171c00d22990326549806701920d6435782e286b35b042f286fd03ea3364b3d98cb12150b8e1ac806701922a4c151875d05fa0c1453b82e316e10d6626780c900ce5b042f282a315261bf40fa876305f61c1c6d187f10a5e0d642e085cf19b2629430544cf80ce032415183070eba133c5b846d9802a5752267c0c900ce5b045c686d886cf0ab4b3f4323acfe019a064c32300ce032415683052cfd0c8e0338763099e0bec6d183670645133e03380c9055a1abc3c040c981920c14267418f8b92063a48bc0110046054a267c0c900ce0c0417d876332c246241b3cda3099e0d9a415d1b321120a2c91f4815a35a48ec14590828dbf00fc68e40c981922dc4033875d1b8603fc5c981b281933ae40648da28db33f9486740c99d72019c3ae80c9219e436487e90c121f21afc37a8697045e2054396892b1056245c36c40c985fa019c3b1875d1d722e346d080c9241a4bd48db80510d2e20ac92540c99d721b7c90391b1247a4ba402886f50d2e492c40d80c88dbf146436f8cff2b92520c67c854519e11b7e28c881d104a1524334892b122e20c436f96d524113686594882316592e3617e80670ec61d747d58da10a323cdc07f8dc30cb22e340d9948322a9368690692f5045e46da488c1711239122e488848a8d971b2cc6e95ce9ae719bc3388e17044534fe02080591bb65d8c04d4d17847e486c33796f29a2b0b1c37880c89a071d540278ed899fb201cc5e8cd899b712ac6e696ca999748f4b4d9086979f1d54b288cca954f1a4402887bd058e492a51dc11f25d5247601797070ea924464889087021a43da488c11b022a408202bc05726a5241e4b690e89143013c68b40af815e40840898f60900708049e286712bf91d2608f8f608dcb1854a0646d78c2a54ea366c6172af91a0e1168ff28b73132c8cb45678c8a159a280cfb91fda0a4c7b0446399b659aa20fd22f25460a348cd4323a40e48f415d92ec85c70ec407f4219843265dc8fd4219843208b468a919a84333e541158fd280cf0864033823f0dad09d61b5880080cf086403b86e5059e019c322841f0b721d6413a830132c21c1c74b8a931b021fc436684630b82174c2e780b526dd09d603386453036086403b86e5059e107c2dc85710c4a15a43ac830704ea34346d398390a020b8c021885c85c72004191836b05c65c64488821f04425c440ce83dd001619bc799462580be3a1a2dcc2cf303614443b6870727621b2c3a483010cd6088210cc5b90c4a0a7c033864504321c1c02485128c4b16e40338645303601dc10c86250eb215c43418da28daf34fc03346839b423ae2312c50f00931ad4024940b06024f9a10cc0670c8a0bdc17d93c30a26189c10c45b980ce19142dc85691ae516e603b80670dca1a0c20f864509c21d642b886250602658477e8da30b7259accc0462580ee0c1c13a86d71a1913863228d72883f07d4322974b0ed21d4c288850f0c4a13843838301083e61f45e78a92883f1a9c20f468380ee1b9403382fb05fa0b54341876d0ad22dc436bcdc309e203fa341c6450ed235ca305ca9f0a42152429f8f851042396a07fccfd01fe4a8411591b28a432a9c41288211c59122e7f48f6102223dca1acd345240d0c8e34192f521f20b2496a40a79dfe122a033c90700ee019c3a98759014e261c11f82f127ee0c8c97481ff25d6421c87b812f25b90c8e268835906463844245d2df095a3f9a191c4d10915029e483807700ce1d4c3ac8323045209341258301060a658405392e903fe4bac9039087253e013c34882930f7a492c91e88a12d16148487b40a7860a0c0412687530eb2029a245c3591dfe3842053c0a710050c8e483807700ce1d4c3ac905b050e0a7c1818323008228ec97492eb247a481c245860b25dd122e35e86f30d221edc3f09361123a24849ec891709161b5c87b849d28dd28ee51d93f706b128ee681874114762a7a1acd3a706b24b8251dca3b0a82209471d4359a74e0d62401ca93153e1d0471c4323a7ee13441918d0d0e82200c97481ff25d648f484392dd0d2a12ac9d38819815211c2401ce9b25be4b8484292051fce1a44015881886470c8c401505b859a241a74dceff2d9d0c8e26883231c223bfc74d92e89dff12942538fea9d3707fc11a92069b17) (q (ReplayFast.packedGroup 6 0xc040da8bc90f8a535c09e845f020622a4bc181e10dc22e14c5d8af882eb0fbc57082dd085a155431f865f0bae221c18382290ace07841ca82dd169a26144c08b3d15f22d7431b843316d666040ba817904c239147e08fbf0f0e1e3c39387248acf0b741f780cb0aaa101c22f81e11152503c453942311a21f345a68b3d0a4658945c79783170915560f08ba0885b18fc32f85d7110e0674c9083ef186230943e6950f03690ea6c9083a912920c141818887085a30cc0eb8cc4885b10b428587cd03ae5d1c65b450b83ae330a216d35507de2fac6188bb917be10b45e4845e885b1f3445388a92846503c2169625183e159c60b43a985fa25221b4d1f51f6d09d64de8afc81af18fc3b59921000e1d843ab88271022193c1f788ad04ea067457088870cbe101c2dd8369060a0c0c07181b5127604f4abc83b701ae142c1d483ab08be1ccc45499251ac90ea65e68be307521cca285c6050a1630d206bc3ef01ae5234a83895f1162117c1d483ab1789035e30280d70a170eac39940d7984e2f2c1d480d686d318fc32f85bf324253b4443963715c2032c1f783690f021f1c0f08c0f185223643c48637128e253c46888eb02ae162c544846b0aaa142ca538c2091b3101c61487890c9a4e4c600843317e91f1e2038b0115f20eac3c4845f272622a45b0940f086619345b74781974a078461a4369b24253b4443963715c2101c3d183692a0e256447c89d886d364844438ae1080e53b4b1b836903c2309c1d080d78f460fbc06b436987de2be4a468aff0756117c45588f9097656ca13ac8ad0ed6648400387670ec21d5c4138275060a0c0408297e528222364bbf81db03c22bd444397832ad22ec4ad084850e1a4c4a13ac8ad0ed664840038767104e20441f787c70f024e44443805306d22ef464e83a904ea01cc1db8fda8f03195c0828307282237dc544807f18921e0458d47c7b2420fbc3d18a1d272253ecc6988870bae0da41d482750f8e2504458845f08322eac6378ccf18d12876c9081052822236450e81db0f033d143c048ad8ed66484003882710220b7417d82fd15c2236457a88ad03b607845de48adb2420fbc50e81db03c2221ca769637176a2ebc31b86d511592bd60f0978a95c318fc9a685c30cbd2366c9083ef110e236255bcb1903ae2bfa555c6372ed9032631f95030cbd001e00382fb060a1dac3ab882707de648431f80c9110e034432f85c32716252446c811f022607840ed910b17662eac3948bbc819318fc3b59921000e0bec1828757104e0fbc44380d10cbe170c9c5894911b207840ed8bb317562adc5de40078ed61d9c41380c90c7e648409483ef110e53b432f85c32716252446c8007143b07840ed8ba6929325244dec1e103b62ee24a4cafd03ae2c5a003c3ef0f02001c46c811703c2076c7bb86d5175d2366a2f884d95f2075c58d8ccf16311e061d4830708060edc2258fdb1faa1b546c340d181a214c22a8cf771ede08bc7b6436980a630e46238c49137a310213ac0530daa2ebc64e8c9b199e3252068c52f0b7e184c32f40c98ed61d9c3b08757104e032413a942f025223649e184d12af2648442680d107520edc2a840d187de64844268369164e18fc32f85bf0b8614c49c5878101a2443485c8589220d2136426806d00e2302a426cb7900e62bf2068c6d5150621340368f4501a23012426d45f199e2dea3c0c4ad2735154695c92c321da4b0446e92b084eb03243b587670ec21d5c426855111b209d418345e595ea2b9a13ac63f324253b432f85bf0a6252543c085e5022a2bdc28c8f9f2662475c1678274909b1dac426812911b353b446c490ba93e33da46cc63f3242197c2e1938b11b2076c7a248d9965a2cac93f8b02909b03243b587670eae08ec2a8830711b212b44268f9f21920b5c08a94ed16f62de493f9789161923660648551060e1dac3b381f905ae53b411d91bd21865e2408981c1162e1b54586484d8192154418382b5047608d43b58657095a53b442690bd05ae5e24c90939a909b013408a851916f62de42a7927f109a2362470d27f1621203631b87890bba25223c0d323239607e414682cf24a517968629111045a0a3486882cf21b915463b5812884eb0a3492e40db910e2be2064c2ab05420c0c17b82870ed61d9c3b087570cae032406d925d231608ec13a40db81b602ac2f28551239e4c945a5909e8aa301342a8904d214e00bc11d8679895a3b6442d4551815600ac8b8884b106a23842a8933123ae1a6c27b86f30e2515462568b4b0aa213dc8ee40dba226442c81590c90152046c5a540c98ed61d9c3b087570cae032433c804d10f221f49df80db022a043484e9047213608ec3aa40db90f221fc42880ab058229fc06d85173242075ca6746798ed61d9c3b08757104e195c33c8781101a406c813823b095a2c7c59787290141203601580a9017e211c42593bf106a23844069111218a1a6c27b96fa901b216c25690c709ee15423c0d025218644240548b4a8cf31d9c3b086790236406c813902904761a4435d8ae08cf31dac08c90248193032433c87810a32203481d9061047612b4050480d805645c442588e10a9e153425684f724b51e068c292531216417a33cd0df21ba436c80e84f717d1179608a810d213d09d693090e120ca495c4b5918a8193032482f811520390326086811b21b5) (ReplayFast.packedGroup 6 0x2b1471f43178d0e0c5a293c5cb0a4d21be11a886e97e70fc493c4a33845a28ca5f4c0fd011e55ca5e2c7dd2b59019e40880669643174c598880890e719144394acd81e22b342e897669557077cb8f4a9d83ce2df24f8c1e7163527468348299231d24be0f2892e92ab2d3c07e8b90927f1104a7a408d82be04ec0468a9c926307945dd492f83ce2bfa48fcc2d03c22e723f8d6891ef2174c3f848f388824dca46cc0070fc922b63ac86e48f3f51545ec46618b7624ecc6b93988aab0ecc13ad34b0e65001e003855528f609d2285d5a7129109d600395a70cc2252433080072b4e09d41d980072b4e195c28588ad0751142e00395a70a16236213ac661000e09d428583ef0cd662c41af81050f2e569c32b88d907521e2c410807f223a4de40f0879e91b355d4ac0466184ea0d7c31f80072b4e567c33085c32716645ca8548ada69620843cb807f1a4a4b4244cc82100fd21660f08bae8fe711b431a87f28cc3110caa089310cc1215e8018f6b09f24052426c22f1f691f1e0eb8b0e8e8f076c5d842758e8e001c13a87c68fe7123c4aa4747800e51ec1f7800704ea1d1c5d18ba12b4e2bf4aa594008e8f09d400387c7000e59f43a380072b4e09d4285865707de51ec42685e48e8f001ca3d80072b3e170c0ce81cd080e17cc285863f0bda35a413a83ef15f21e5c52c84bb26421d1c479846d291a2a223e3d47b14b1127e0ab947711c6234408783a684eb001cad3849f03c2142c08580070b2209d460b863f2b3e06742f685f31ad21e5c6128c0b08da549c990449f893e078431f850b000e1644b3e8cc90f8e32a444c8c348f8f001c31f967d199258dc2c8850b07de216431f80072cfa33242c8850b0f8d127e085800703c259f424f8949186630946698c3113562fca24fc591000e658c2b0850b000e59f4a7787c732c614d4201849f11b232a224fc0072cfa142c24f94ef2c6e1f223e3c3a1186a1e8c3f9479f95f222b4590475b8fa22aaa3a3cb7b16f252345be472790422eea2c8c5911866208461a45919036205c61843818f1218dc66b83812ca9158e40d8e308aab001cb3e450b800e57b224fc6370aa910b621a838882b318fc98640c9978a30c2003d79b02b2209c064863f000e01a44088bf9085a15e4443865f0bae127c65d80531cd5127e31b849f198a07a45de8141123e215ca38449f80a6075c619442d97f2056441380c90f8e49fc4a44159904e032461a815903ae331c0bd8c1a82b3209c0648c3528a203244138e75186a0eac60d856329da623c6698e611c6a39b46ef96210c920504a898159093d03262c880c902f5099ebee844a81930fbc408859104ce03242bc99210a161f34443842d29f6175c31f83ef034606d409e81d729e23092216c42d17711c964e88c168193164406480068c07076c6574591af3616420c6c163075a06322c8cc1b04ce2522216d54b196d099e13399210b2215e42164591b24217d431f80072fe63eb49ab84c30ada53fa216c267324217d460088110cae0fbca7695990ac21c943a3872684cf30041f7842d04ce204402983a10af253ec44385d71a4a56cc49a94232eea1e7c6464267902210b40298c01000e01a41f78403074215e4a7d88870bae3494ad989352846099c406950708320bf463442678af2221c692881129f6175cad9893f04ce24dc44587970b7e1e8c30289ef13e22eec65c892f02825e345f48c7f2a52164465387231372311c235850f0eb654e4301442d9802204421683a8984f106ca554c1b8c7e001ca768bf498035e6c5fcd4ed0c7e001c5fa80c98af204840644bf5833a2fd400d994897eb0674ca486d90016006402a8e4097d317ac3d194710f1a3bca083c637015a162c09e846b020d2f3601f961497972ef403f8c1a978b2eec03f8c18974f17d4aae44eb89d62aea555d59515552e36a84934c9673265c21d83ed165b1cfcb274b2797fa49fc5d64b2196d649fc5854af788365582570c89f16a9287659c998316091f0e0eb87c293b307845d649d183ae32924dec1d7163511ee23d944693035524b4e494183b63262285c50b18611f263e687a30f92276246ccbe318422c043c584db290122b63e885de913362cc600485987421e8c42c8639101a579c5fc4859901a0f023f9cc0d184e510c60c47c7977a1f0e0f08b1a8f3f2eb46678c868f1f2eec0f08b188f0f058c4e84747a4fe0e841f7874708062034643949307811d1e3e6880d078232ac3a38c568e4f49fc58787270f161e0631c94148e4f52241d0880d02c6534457c47258f461c9464d8ca70742510c65c94d12d3a05540b181a318fe2264646472583b601fc5c345558c720f02216d27f0f9a1e8ca7683ef0aaa221c2b685612b0210b4201872503c2524c5d64725a9262c2a216d27f2b025dfc21687470acf07845d94555874258dc3c587c3126e503c55587f3176910b693f83a128be2c14587878b0bd618e4b2343a995ea2ada1cdc1d716310e562ee878906d318dc72243618f3e57c20bac8592fd9035e1b48f5e800f001c3ab876b0ece1d8441388110c9e195cc90863f01ae0ea4a76819d15c2197c16e85bb02ea0c14181856301c606d449d9579076e0e545e4873307360d846a38d5b00e63f7a1cacbdf17921cca0bad92102ea2e8c0f08c3282eb0ea457082dd080e221c0ce94ed0c7e64841f7842d02ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1014627867d138227fc4a74a21833a228c20295f2943f035432b996118a6558c45180f11a5634d250ec9c501aa65845108a1f17c6317cc9c980f1aaa29846a54a19acb606f44e489c719d1285e0de8ce8940b2aec3e249c5942e18c406a81e503ce077c50c89c51409286650b86311432266c4cc8ba915d6334c2028c569433285c3188fad02c6119450c89c701162c1250cca170c62190c66984051de528166268bd1140628147428b32938b035430286330f9a1fb44ab940f143227145ef4a1981aa18cc50b86312fe61dfc7b34a1781aa285c50c8a1d19a607946b08bd0943b286450e971f01a928663028a19143a316c06a8bdb8bb218bc3e44b37a91a116469d4a198c0a286450b8cd301aa26ac0f38b329433285c0d194f3080e2d2466986050f9a26aca64956301e20354cb08a031a2634a4c9c85ad1a4d285e06a865732c22cdc5ed8bdd2ac6316450b8a1919a22cf4302980f327203c4695cd411ae133460f380d498b32cdcbba8957281e19343024bdd966e287406a85d932c2316cbba895911f217aa5edc605166e103c06a83f5291a65e259dc0d503ca079c5754b379a7203542ec862f0f92181250ec1df01a917ae3d18cd0843b10c410e9418881365846268d6d18b5041e322810681ab102406a85eb143a2cf42bc992132bd28760ed85ea94270ff495445eb81aa316c6a1840888ff543cb2040d58bd6284c1d58b3701aa34f40eb81a3081228742f5863f0c0a001ccb08c5f19a606dc23f8d3081ab2cdc5098409143a17ac31f8605000e075c3268c5f129e067447580d5036d2cde50983ab0812181450e8ccf08a234ea509ca130812285631f80072cd5284e2048605143a1e242f59961166e284c2fa9599142a2a2469e8157297a27da50ac605143a18dc2ee87c8942717ac204860517c62f4c20783f517b517ae20488270bd5234e00395448bd71024302800732c259f47908797290e4c0a204c8d31ace1024b8d8c58881334dc2048b3b033a234c5ee8a13142a65840b58d2b0f4e17ac62b95f30c625e346a745eb82d634ac4698bdd074a351409e99610bd618c444786048bd70fbc0b58d2b142628542048b3b11a62f742f599611dee03a420394e1272535160ce88d317ba6584a6c8d4f1a6e05ac69594250f4e5e343184d378c0a4d3420388d317ba354c6b594cb28f234ac44f8d3691a7102459d8a13142a3cdc0ce9939301e558cb4e8d4f1a8a032c07886311ab20e9c46986e10bb662d46b34f3798b265840298d669ac326ac30244099ac23d34085840932162f74a658d2b1e6e34dccb083f1071a117c45388ab112623e46b3996126b235b4a9697f50c61102679b8d37081234ac6b094cb1e9b3cdc69b8d6b081e65846b3895faeea0e844af88b12f953cde6b08f3717ba228c6b581a329e6101cc8d8d2b32c20e3430283fd15a93cde085990a9ac3076c62c4d5fa33a0d1c9554d578e8220a25edc605291a28763188bdb1439315e7c49658943b18c42f69599110e315c32b99610af2287262bc0072ff63cdc0f08ba917b718ec5ed4a11800e5fea318c6050c62284462b46318c62357c6a1c63f17b7001ca164a11a4fe3582507c0070cc118c631881e517b518c655e8f4d18ae558c0658a11141e6584c07993901e2350c1e08631284e355a7a6cd611e6f6584029456f8c7e001c2b74f338972131c2ea4eff8466453a77ec1e703be259a779c14d2c813b66809822d243d3b1666983209d73463415d91789d373b847a6823b1d2107e60fc921528963e6273ad041236a13dc8d84e61846a40e272dcf6b20a208ec8554e45ae3a3b8271fd7131d6538ee71d901b0536431a71dc297052a40a271cc70707be358a70bc84507a538460588707271218aa6fbd37f0bf5167e9bf859e9217242c5974d6f97724e8c5da4c018ce20a1219dd13718020cec192911e819f033c6b74df39f8e0cb47c94d538bd6354a6f7c7d13201354e1d28d52885310a4a8d4ddf83e259dc12a495b92b62da26edd2031f6a08dc8bd41dd83ba34926e6d1912589372e6f78df29b9362d47218e629b8b28f4362835c9b4f5ffc53544778ad211da6d0c22b1f45361e8ed92c7046e404a6b4d357308d26de2df85d1032118c6318862f078126964d089a5136e0e444dd4d65acfa2ed21fcc7d107f107760ee84ba8bbf59dc93a43f987f2177a6adc06725f1056e3e9815a9a8f599c8f9415b8f52056a68ed287077e492268bc0672501343e1fc95aa99ef047408b902c8dff177437f4be580fe2f92619c7a3102657c25e5cbcb1865331e110821f0cf650d2662ccbf1c9601fc7374cbbab7e310a4eec7a313b9233e584807f16a9124624888ce98bb0c7c51e4c49ab2e545261cc0171d8930d6b1d88fc834b173ca2b415d8866565a040c08102be19540d2813b03960c74078867b0ef20572614d3b10c5505962b2980b0ba205946e54c1b98ba0fa2330c43b0cc1305e84087bb21692cb6c1992a88cc3265c59693368b7b16f433047f1b1f21fc257ac10b15e9243e117890e8337129c0cd47f38a6e1fca406c81310190e56409839498030ce468746cb805645c2312c6912dad0b9e17386ca85cb0b943124bf98486376a031c5cd00c51a2e00381b2884b1a2c21241ad803e06b22d8c3f10b6105762c2815c8fbb08d489044ff8c0213fa0c9c7dd0325269e14989a68b97) (q (ReplayFast.packedGroup 6 0x79c4f7898908ce53d46698b4913f6101c52e8a3f15720e343d48eee881b0ee40ae84050806079c18189888627190c666415d88060574323815d0bbe04f42ab84030cae07c40fb967715b6519c51e882908fa29741d998c1029a2b1a0aec5df027a05742ab84030046007c0ef87bf033a0c4c0a681e7081a29b44b985d91aba27ecaf986e114d224f4533440d8806155c0ae85df03be1efc18986770d1205343cd81e729ea101c0b8819d027a008c00f87d132022be44fd95f3095e2ab41e086f70b5a2b2c23e8ac30722294a189c4030aae05742ef81df0f7e0674189840c8f7f274c33a87d1027a0534c8089de82bb155c20181a32d6218543e5815d03be07940db89ef132a04f41fe8cef28fe277a0aec4030aae11a40d186570d1207c433b81f702ba51fc3cd882928cd057620181e703ca565c21b815d0aae1efc0d18023003e26744d0896113f657cc4d8895313591efeb5887cb0c2a11a40d180230022007c00c8ae307fa07940db89c3027a053467786c88f3f07942014781afe62be239cd22105764cea37bc99d2fe628c2343c163071119d60f289948aeb057c0a685752f765342130c26107e64912323c1df13dd181e0f289a08aaf100c411882515b512c653e847d1489119e0fa81f707da2b8a201c1f503ee100c2338ad3096227941f6847d14e2295c44f8ace89632b4c93f8ace88fb1ec40f981f7088205ac1c444678806001caf081f103ee59dc2068a3d0766578423e81d708cd11f6af08677299626540f0896708fa1bdc74644698fb25ac2214c7630565103634486770f36245c93a4403880610342148d4308d212c4bc38994896327ac6a989ee88d3100c0eb84692b4e51ec25844698ed611a2258c1db12c111a6c908467937649fc4df44659036257a214c4031a8627cc0eb89c32b4e20440298ade881b100c00381f503ee101c1f1842914fa2fcc2068a5f323227ca214c40303ea07dc003840707c6106420d8415081e28944e997811489100e56b842915ae100c56983fd102e1f3422f88a728461fd456744298836105420789e514ae334c538442591de5a34895433b867639ea201c3a1159d0fde1fe8780842f4b3419391e0832b10041fb8a788293004c113801500be3902078d3bb31ae281413e40938f5210a2047c01303ea574a012c295230d008620180d480375f0406a40138036004c2328fad22ee242400984651f5a052400dc5570036004c04784651f5a5d3c8bb85c33016024a00dc01322ee5762009c08f00261584cb18013011e15843ab90308027004c3df8195011e119c07984250961004eaec81950026085c3cf80f10e71004e10b8557032a023c009927f13b6079ca2289788027065410b85e30c0e576404784690cea40c49ed95870a6a191c47e94230d0e004c00d87891579006eaec81950c0e178c81885350c8e240447c88ff281e27dcc03801b14c229bc1cc8a54803729941cc8a4a80270654aec8013004a008400d86c911aa298454c46878832541a33ac217032a023c3918d570e8249fc33a878911aa27843f494c9113519d62ab81952bb21a1c33a8793011e119499087e7265e1fa42ae97308fcf1194aec86870cea1e4c99084f521691e7e0f3898c81e3023c00980250042006c07880532f41085e0ca8217011e1ce407897488c0f18bc3198ac8832b155caec8ac115a2065434386750f262a8c30387e70f3e023c232932109e611b4997855d151d1f9eaec86870cea1e4c99e879f90521dac5174557811e119423485570a1b1914286409381261e7c029897e8f3f5cdc4f6409395a2024c4f445e18bc259ca318c4a51ff1181e3b1874f2061156622d806685670acc68880d48a3b1474631841b1af5147620b8419191d1026206840b18e1035606a840903ce2cf406a81e7081214744e28b41167653d42208b330876156459a460587e2157e3c693928a3b03540ef851c8ab30e44302451d81aa10240f38b048813102428e80d503be260450c451d81aa2aac20489c501aa0794b2d8be313362664202843b1df1102606a86050c66658431885d90f2207940ef83fd143a15642048ba9033a532c5e8851d027a53645eb855f080a2f4cb208d710c2614e43cf455f81aa658421d89972c9e1c8c06580f117b230d4c1d451d871a03540ef81e5175217642d8834f17a60c2459c44098ab218c4302879101aa07940ef8a1d07fa18cccb085f7012214744e489c70c0e068c20494d90c8a04f40a5961d27ea25343f3870b27ba0c14a4c83b12ab1102606a86330c621e4428e81df0bb265846298409027a052cb0e855f0dc224f462a440981aa077c31987910a3a02442fb81e5143a1764cb0818b1f6206d40b18613100a191c48088f90811201606a85392b7a3152303c0d503be181431986310f22156428e9961080a313c3e897f9320114762fb80d503ca077c50e815f1146532c40294ad0a3a603c09e838b140e16c450145598c6218143c880d503ca077c50e865732c215645048c5117aa282cab188a3327203c46958d328ab318c4302879101aa07940ef8a1d07fa6584530855917522f5c0ce94d92be604f4202961d11ce265c56688e30c0e1c8c5ec88d12edd1566cb086050c621e4406a8a6103ca077c50e8633143e191451089ff03465364c62813d0ab2587462a86e111fe5a8a4ffc64501aa077c302879132c2) (ReplayFast.packedGroup 6 0x1fa600993828fcf004ca3947cb802655aa3dfc01328251e7e0098cd88ebf004c9bb46f780264e12364c013270d1a36009868c8d13004c00887970b3a5552080c1010ebe0a344e8467f8366619477645cd8aa649148348295231d11f6408807e889b401c23e82970536411a1efcd8707be08e411d8fe287bf52748d54277996a01fc731403da53e4a9494e919b1fa600f48fd4273a17e43c41a390e8804f0d746e28a3d0b9a0acc1ef867d311a18fc1398027269620a454992a923560d1c968402786ba052c01342739b8a0d741598a3d26861f6c2e983d91ced089e15982cf044d06ae7e682b282c30a5c14d903e804f37141ae8a3d026a63241ae8a3d268604d46e281ab002600440b0802702be1a0433d86730ba617340d687db0d0219cc1398720835b004c32281ac84e7004c624924704e6428c16e87610e9e632c22641ab802600446e2835d147a4d0c3ed81a3026a058401381ab0c7e0acc139808f04ee0d7451e93430cf605841138dc505660f640be87db0ba639dc06a867f060e04a43b5833c8cff09743b3833d952612c20d5c5cd0b9218ac05b82b280bb004c2e685c900ba06ac9ca80268673357c19e83392381183e3078f268ceb19647658f23066a3c0a32cc6591d8e3b6a32cc32706823c3a323cf271dc20c9c78a460f9dc20d047ac4607800e37222a7c54d207a413c195903e8a9b153483f833520d51536193834120d9128e0098b8c8917479c14590b488b742ac8ed828b24bd0716b2788c5038a4d7222bd22722fe0ccc89942bd857a48dc193922a857b0d0419a922684d7042c181830501aa0af481f845722fe1ccc3ae874f0ec6468c8d391a104d642fc0908f93095a1c248b697ed207e0354147919b234602a47668ecb0946467c202848b03460f3c2814457a07e0af418180d508ae469414d919b079a101215ed19d207e183c15e90bf0606035417e8ecd1d961c1c22b998104d246940d186710d021c1414d8abb23360f44807879b04a90af622d91a1233a0c1418182bd04d5116e8ce876b0c0d0af615e864688af1d8c3b096c1234246ac85f881104d6115c8d386470592467429a854d0eda5c5c22d919a8a9b09ac22b91a70c8e0b1c8b680cb0a6a3464094426b860603548bf826b058215348d3426b8a9e469c28c826a8a9f0c0c06a854d8e9e1cca135c675235619648bf80ab0216469c33f875d23464d7c496885111be09ac2a6854f1f2613b424e84a5304a467a33fc3030e66035233ac30301aa1d84399464781960c0c06a82fd0a6a1c1c22b91a70a5e146432391ab0ec2469426e8d890e1a3652323c457234e146417e83030e0e14d4065852f102251ec32c8d9088af0c0c06a82fd0e9e1d5cb4491a5207e46ac14d845723360f348ce42bd857a45fc16182c922da0b9c8d3460f8606035439987610c0f115c8d545ad805e08b4681413bac920f2c09d45579bb6155c1188da08aaf3f8c11691aa8aa7154c14495c08aa746ec1479050896312c48dd905105364782258c4b10aa64bfa258c297052a42c223ed1cd052a4272233c46708fa49cc19b92ca88fb119c1a183292525119e8b2913d0656452a216d8b51c851036307861d0369100ea12879687db46348ef8293209d0da605a86710d0237c21b0d19523a20cac8d043138b9624920aed239259a0a4c8404023aa7a143a00fc28b235500660098f8928565f8a008c4030aae05741f7840d06260da423380110bbe0e8409e927f029a27cc4ef8361085900462ef83a1027a0fbc0fa80230022007c0fb8019029a11f425883ed19a61b244478a5e88fb177c3e8889f2eae294c23e8aca896312c4c608a6c88cf100c20683690bbe195c0fa81f708ce07944e194cb07da2692233c1df0ce90da61b4840303be27aa1b4c403081a05741f7855703ea07dc2d683ed06d20e342339169082a2b52233c369071a07dc0fa85ad07da10340ae83ef0aae53d42038ad515bd0da60fb81f50b5a0fb4189813d081a05741f785570806007c00c860708ce646c2ec879106d25e92303c40319a6181a2d6c313027a10340ae83ef0aae100c53a87d119de119c0f289ba88cf05345614313881a155c20186570d1207d4011801f03ee07940f384670c8e532c1f689a502be0c4cbdd85ad0cfe260c53a8ac3152227ec6b8853d156916b620181e503ee07d4233864707da103432b85ad299626940af97bb0d120c4c0f385570046007c4b784b114a629244fd8d710a7a293a33fc40303ca07dc0fa84670c8e0fb42068657299626940af97bb1bbe0e2c0f38023003e0e443d3897331f627ec5314467acee057420181df0b5a079420683ef0aae3bf44f589f3132a4d443c597f313be19fc37b842d066605ec0f981f723ee07d491584672f7a1ffc4e582bb252d10b60118011003e07cc0fb8019318233bc4e787d102c610b44e946f793d61e2c0bd81f503e207cc23397bd0ffe272c75c91e28cff07c40fb98868c8f100c2d6819d03ce079420685570d12008c008801f0032270c4c78313295a53643648a9715521e4453045ad880610342ef81e50d1216b43218ccd137516b6201840d0bbe1f343f7815d07de155c32b868903e219dc0fb879b158620a42d645df8c66178c3e445ad8f2233bc477929888cf07d40fb81a31a5910363cf89bf02ba103453c83ef0aae100c34486850046007c33f867703be))) (q (ReplayFast.packedGroup 6 0x77c04183f7000e0fbc549882927d61e5c3038a67074239bc7388e63083626b4988832907964a62533c7970c0e4b42532c8550201020e041800703be376493f8dd693fb077c4fe4a63829a33324fec00702b526964108dd687ef001c0ef81d7185a49fc6154109a7e61ab4390408383be001c084802102b604240df8007010649fc181934e8107042400380830602342a1c9d58f2aa1020e0df81090042020c1c9881105ee08a41858353000e367c22299691a8d0e4e003839300a639ba1e3c38d07de26921c9c393032e1f441e34393800e0424010815b9c0a49fc7014083821200841c681bf0022001c1f789fd02b6077c70288171356076c0eb8dfd16d22fecbf980830efe0fdc1c949fd800e077c739927f1ce11fce912917b066a47e2084c1df0211104e04881288213298c20281a324fe06fc00381091ce226ac2fc969d1cc504265318405034649fc1c6841306a606fc00385f9269e5a7430387970fe604243228a67060a0f2c1e683b114d248dc4c791a88fe7068cb4e879708724aac17c83b08213298c93f80071c921c340df934f080a068c2fc969d0f2e181c73189f30ca60e34209835307de3674bf3881114ce29b472c80d914ca3ab4537810903624d444fe88070a421c8c3f941098c56358c2e485c70b8a0422537c4050a52632c2e085d314dd299653290f094df02ccb6d8a65032129b600887410aca632c55085cf26a2246c076987894d3281c4e88a3903f1298e531800705fa5ec2533c6070f2e4aac532c3050761298e0038a6303b62e74739838d1cde014c40881d7185a299c18280071b3e0d4c68583b12dfe2992533c007080a194c6cf83531b02632c2e083051a160ec4c2f8a65947e07ecb434a63b1a6001c7374a5f8c6e3a2252eca390a25257e20289ec900b05442bf880512a601844af4863afea2be2384c77f2fe607721c4c77f2fe634921c1c16307060e241d682e68b3f10ec3fd8c288ae31a4443141938326285a274c699287909d650381b483f35edc28941c993a2143a074c0671e69038e34a84ab0fb902e68379037066e42d200cc00726962a4c0ae40138022004c321819d036a00640e4816b0b863e24402969d0046059432a83030b3e0bf405c8a4709d21554ab8872081732aec05c83cf13dd008e0ce8f89002219542b8864529b2008c40280e309c602e455d83d73069008e00888fd033a53643e2857109da3e24003810b05fa0c0c1828a0704ea008c510875d0e9e10146508cd3075e087c074803f008e07e2074c01111fa101466983af19420674a6c8a070f8a13b40038655021603a40a98953079e1614090850303f307e422d8a5707424b3c840920324723f8cc44870883f3134468691031ba607e4a1d84a51eca3e5c1458fba94af116c1ef8a5519b63dac7d1828b1f892956928909905164722011c275033a53641818305140e0bf400886450ae2001c26e80230e0e03a4080840508762a4a13ac303060a0bf43b084dd0e0e10140ce94d9140e004447e8cd3075e09d21c9c00707250a1e1fe89ac83570a1c0d54661850e1982078c28701e1294e143943e8cff0a1c33f4313850e0c4a527c2871c21292e143949694930a1c71c4a45850e37da507c287141d167e143859e81ab62dc06a4a3f850e54c2518c287183516f614385bc8fe30a1c3f842e7850e0b9a401c287100528be1438d72944b0a1cb8646e7850e1b9a166c28705991ece14387b294430a1ca1449f993f2035250fc2871e8d28761438d4c94330a1cc494a17850e59120d3c287034d2836143998085d30a1c1744a0b850e2832077c28701dd2826143985691830a1c4604a07850e55e22e5c2870b9524961438924940b0a1c90d4a03850e548a4ffc28727f927ee1438a7693e70a1cc3649ef850e635a4f6d8f101a927ae14397ea8e0f0a1c3834837850e20da277c4ef01a927a6c5680d493cb0a1c9cb49e1850e61924efc2873079276e1438ea293a70a1cb44473f850e1cfa4e8c2872cfd21561438854939f0a1ca7b4509850e1422134c28704d1272e14393c293930a1c9dd49c7850e4eaa32dc2870cb5081e1438206938b0a1c9c449c3850e4d1a156c2ad01a90abe15780d485570aac06a42a5854a035214fc29f01a90a8e15180d485430a8406a4201850e0802101c28704050c1e143830684fb0a1c13e47198e320352181c30301a90c0618080d485ef0bdc06a471f8e3e035217ac2f501a91c86143872085070a1c1414281850e0a0238ec71d01a924ee143893a880b0a1c20242ff85fe0352179c2f301a909c613880d4937f019c95449bb82e6454a4d8c067248926b631b879108361f34c6149a5b2463b524d0c5dd0c09267629d951b0b6a3bea4cdd0af214a1edc8584999a5461eec9794995a096254a15ec2bd22fa4634195917e931f0a2c2a6498d84625b9a4c0c06725fd004e0098ef892ff004c50b421d802608724bcc01318ad25ce009944092df004cb38408180260202046c013011911ee009847a92cf004c67e495f8026394a4a9c0131c81074e00981d2927b004c5ba491780265dca484c0131da51f5e00987d691ff004caac48fd802664e2477c0132a11239e009980e91ab004c66f48c5802661f2045c01301151cf6009873c8107004c04141678026059a44dc0132fbd201600997e28267004c09947f580265962074c01301d1) (q (ReplayFast.packedGroup 6 0x159c181959b007a2bfc57e8d4328b1159eacd856f303a00f42b68b0115fe2bf41ff956d2c5a221c09e839515f100f66a1803c87d341c494f811b1fa50b5e3b082b2807b00f4af6856d0c7a53543a59782807b15b416b992105f600f216bc56d05ae648457a4273821609cc9ea42d793f20b5c2b69921007a57b40038abf07d249fc085810507fe159c29f90f703921d840378c13049a07fa1f4c2d724fe15b4c9094ed10b10b5e2b6800705ae53b44a042d787fa364c085810521ee14fc30142738d8232c20e4d37d17ce2eaa01ec56d2b3217cc2f6803d27c2072410ec71f0a1d00f61db8bc30ada0bdc01e95990ade17cc04f85ed05a62f243cb800707f609cc9538fd3253e045425d403d8ada2f0c00382f71a8616440d195990be615bc2f685c30b8216fc31e84ed076e00440dd82b30e361d743a7821d2a9e00f416b81350da21b2201ec3b7056a027c5e483e902a60b5c02383fb007916462b7800717860bdcacc85f315d22f4404f85ed0c7a15b43e789c90ec228243ae91890c16164439e86e3095a046c8444591a28a29640368590939314444e48d1097a356645e185ed0b82001c3a188272b86576c40383b50faa1e5c7754bc38ade0c1c4fc4b33894a12b47dd82891f2d27e6003867d13f107264e581c8883f107c599917f052e48d2599c2890522469252fcaf914be62145b74ae987fe0fccb184087813e4a747e992a7010e450a55fc7070c7a15b42888a212b3217cc2f687ce943b0a5c827475180aa023a37fc7510cc516e69b68c3929091066003863f297e1062277c4ef1b4910662b084190a5b16e429544198c9e15843a28419016218fc29689e90dd914b6383893b0b8a287220cc7450ac21064383852d0a5e16fc31f87570cb919662b080d0883310642df856129f510662b0852d0c26106432f44ef98e201fc54444198ac214c43918745271a350c1af86570bda17d420c830315b21bfc4a444198ac214c432c88110bea17b429686130e461d149d8938d1a860d7c32b830309de04f420c87c31795106632b8419157e076c57a81e11add2afe4a485e503ae0eac55f46598ac2196429646ff8756075c6388c6f0dfe31a256ccbab17d616445f24abf95f22c6c37f8b188e8b15843a282d301a125eea8f81ba8e7b30f40eb8bc289bf137c38d873c8dc72ba40eb8b028cb3184cafc45b98b7e53ea055c6f5015625ea2bdcf0d06523b022a6c8690501063e2dd818e85c35a743cb42bd84a2287a0bac3a115f9051e1c5854d006a3a2c5e882af15b20c9c1a082550cb20a8415e86f301522f4c873814702ea3f3c11b96eb0ea905d61808055024200fc1938341308e5bd40be8183093a05d48fb822b1562640c59992890dc631120a3c3270682001c008810b035e06c408e8119251a3f3c01f805517aa1efc0a3817d03060b8494b8abf02ea5bd42dc857a957f08a41238abf057647da5eac3270682025cca4825b048e15ee24e8b33156247da0a3c10b0de6057c08e8119251a3f3c0c18147045208ac0ba91f6828f00fcc8196bf251213b467084c3028e25bc2bd4bd3855e2b64087839d015200d434d8ad497a30c9c1a0838b0a9a0a6422e9292967b2cf41a083271e212cf676e832b1d9115362a68b3c88bb1d8422e8b1c976b3c9419a8ecc931f263c15e40c3823a030a5d4d0eb021e41da56dc00715b62a4c41481dd26212e36c38810509ce561c36c4b7582d624aa5a1cc1d182a14dc6044b4186ea331a59ed03d0656413a1f2c4a5006e1a5427a83e496771e7cc654b39866a3d7259ac4ab094a3f62599c32706824a42582c5970f2d105e00384168a8f0f0457c85470a763952579d4650f2d2bae0418b0295c7001c3298a9310523b0a56fc5430a72324a29ec1e515be300c29e8c1095bf150c29c8c0495b71474207840b010631c256bd1db22c60d2c99c4ad5add64d02569d18f226a0d2c9344a5b94b65924762831e95a30d946634acf8be21e5a564cac931c5181e3038acd83ce12ea565ce7d1e262b2676f83351ead2b1e7c98f8306963f82561ce7d0ce923fe0a587bf189623fa560c77930c52ae678a8ee1066a3d6255acab5224a47441a191a0956b2ad48ae834122912ad619f834b25792ab60038a92955700443cf8b42954700fcb9d809c884b10948cc8aa325312a8655091d1232a0cdc8924aa195424a34199915c95530cd495e4aa386964502550c335069644ea54cd87903692a3e3cf958a94fb001c0418c42882f2bec20b83f916d129e609a8021064129de0038083194529d60038083162907760ee860694e30b4c16898da94df2bcc0f38c0894db3df47c84a69976a079465a4a37a4664b04149907893fb2d740f38dd6935b0e341d08c7c911b06140da488ba45a0cd49344351a16e42fc19990e48107077c041835124fe076c1818417800e2e721fbc0071b3d0d461a883030107020c1dc840486a3001c1a843839022576a1a8c1bf269d0d361f794608107001c0ef89ad146e0fdc0ef89fd073226b40d180210106001c1f78a691a1207ec1a88e710cd610d488088110706367418484171daa22341a6435193fa00840ef8007135a29a468481fb1cde0fdc1cc81a307de106c40b845f2fce22a4386888b1c92536c1a843998efe5fcc303438387321ec41c18d2c94d3001c0ef808329ca014a4d6c9fd07ee020c1d6949913fa) (ReplayFast.packedGroup 6 0x184431188cd0c3e18442bf84d327c2144c5308275031e171c2e483850afe134c9f08a03071e3c6474f8e811d763c7427c84ab0282300a1c7cb35071e2eb45d58e9c975b0ca41aa8eb6975715fc26993e11e1239fc78584f90956300a59ac57f09a64f8459a8bab02820ca45f78f08975715fc26993e11d7a3afc73c84f9095636d259ac57f09a64f847528e9302822fba13aced104960aac308862304e92ba65748f2d05263a8256cca390555134e269857f2aca28e430f861101a9206656c8f2910323a8256cc5c70b920e1459a8bab0fc62f0c56c8e9d175a3a625e1cf091dce2eb61df83551b612eae7a08ad91d5d2cd674f8ad91e312cb62e385c9070a3d0478c8f091dce3cf43f183550f76377257acf291e623c5c7958ea11dca13e43dd823319f52ba6148828f1d552b6601b84f9134e29ca55fcea10fc63aba40cc69909f2206252fce931d5e0cdc74e44d38c4618442698b950371134e52f80450b8a16ec269824f31fd297e2e285bb14be134c5018a618556243252fc6230c2223365ca81ba8e7b1cf414788cc94bb297c8c1829514b9297e40a828f14b91a16342872094bb205482e828920851eb676f8ee10c551c6e38d87ad052a25964b28a4923ce1ef48ec4a498f761ee48ed4a4386ba04d451e472580ce4c0a2a9c5530e4a463c14a89b090c33e6c1448fbe900321846ec4025804a2004521823905122332521ca43051e1cf411e8f5a9487233411e8f8e819f033c63580d319591fa6b24896f0fd11cf639e90708d8346fc849829525ad071638381a7118627140e2427384e61b0458c4a11a5460a4c8384a09a46a0a6c82c49f989565b2c018995093bb12b459a92ae92a718fc4a988d293b31c1c1718a5c939b4d7446188ee92e71914af98953acd6068413e494180ae025a492d2a30466482a482d2f31fda08f49514903a13a0a3c92a48e9836657cc01f875e8adf19142b742038d5e011410148dd91ba418414d925a91bb0a4414790a4905748cc950828f20f1206e0b09552804b20ac012828f103523368bf9059052a48ba464d0ad25f60a548ee48c5a3be42bc14a92fc910f3cb475582951dad20766cb8cb301a631c240dc2892091204e38389cd0dcd1eb63d690a920f21ee485547ad982e1edcc1747a38f5a1e8a3e7ca5330511f3637e86af0e411ebe83d907d203e41d47af88dd20ed1eb625892850f7a05860b0907b052a46923d1c4b1250a5a543de954c8f1f0a4483d473da0b20a2481f47258aa641a238dcb2d30664a843db92a68dcf1c1c4f793bd04f9009601290608dc7656c2b081048d1738ec3d7465194a60c7a31ecbbf0402003ca2742e385c6288231dc9e10365180e11d8ede8bdb207448145eb9a4a298223dc4e50afe17bcc1186510f5a11ec462936285df0a2c177442d8b0e10b22edc81b0bd5172e1f08a4881c700c4071435784660d5a189c313055d119620784648b63204c4ee45918b960aba218c6431de50f9e49282ae862b10c4acb86f707ce2f1418a868c8adf1d7c0dc41f783ee1ddc346408191ce1f2c804815f269a25cc1b181b30796020210dc21b1a7d15b63a186e68acf0e342d844fb88da232447184fb0bb513f606494ee874f23a446688e311a211b431a84fd021a0e9a285c6af0d521db21e4c50b10360f22285c28704ce03246a195a715e90a1e064947b2802032414381d7019200f4143947b1a862c3cc348b16850f51ec6a195a7007a195c2f2426784ce205c064947b1a86569c01e86570a1617942b38287162d159e0eb8b0729162c3a285c2670192350cad3803d0cae0f240ed87ef03c22b64a458bb087930324a3d8d430a15099e064947b1a86569c1338948850f205c0eb85e484cf205c064863f199251ec6a195a7007a195c3d182670bca0eac0eb8b0f161a3354a00426783b6001c064947b2b4e350c31f8cc9102e0bdc1ff82fb1e8a4f3a06ccd93171e2c5c06c8b4c819328546a1979b102200f41e485792722221c064841b081e4cfc5d68c8d190a321c3d183ab13e903261e48287102203242b3865710220a1c03f8579110e4e44bba89570dc2099c64d8cb92afe04f43454267af560a1a064c3c90af253ec2df803d110e001c9c8986b050e1fbc0648c8b1986326465b8e0f07ea4b4cadc844b01e632ba064c03d2f36204432b80c9000e1fbc143979b079215e49c88887007a61ac2b6863f07ea075c6128c0b2b7211b460f826725a515b60eb8bfc8acf195c03f97ab19190f26bcd82871022195c4a4807f0792103c4ec8af68793195c4088287129201fcbd5878e87370fc45b54287807a0e6c4088567120a350c14383c9194d0a1e00383c12ff20e541438ca48acf350c01e839b078220442b38ca717621f34ba34567807a0e6c1e088110cae106c39283a11a7603260eb80c88737352401e88111a86284431d8007073659acb84439b8e4a0e6c6538d5317610e6e39283a10cae106c0eb82df148603221cad3a3072a113c61940db80220674baa87c512a500f62b7981d007a29644fc856d0b22036c5d083ff0f9a0e6cb1688872b3204f457c85d729e10e6e06d856702e2252206dc5910ace00f44fc856d1a860e6c0eb8b19199e036a1cdc3ff07351646c0e803d14b227e42b3856d17462e941d583ff0b2258b4443813d15f21e2405695f127ea58644a68cd314bd1646c0e87c30acf)))) (q (q (ReplayFast.packedGroup 6 0x674a7982fd05f60994187c1e502e90b6e18698db061a110c16d430d85fa0bec1328aea85b70bec17e8265011a2cba15bd1e524ce0a2c8594265800e079c0f08a7d178e098ea7a82dd2ac508ce4f9880a842b1d0c4f9989d076107b6119823d1f19035e40880bb8e860acc16882150ad902ae8ba91d5046a3e72007c733146e02ec00780d7172a02ac82c829120e102ae149829b245d003e05d82650e6607b4007829323d208fc100866f2fda04bc86b400fa0a6416411f89ff140e08045df907f206619bc339800b001e0cdcabb82232fda41ac45a82db203e0c849ec907d077202aa0f6c0bb04ca00c423086910e6607b435e804f286e081cca98353061e416414886f3056e098c8389073138e0c34835430f8176099411a84ab084215c2132c73304ca0a4c14d923115b248ba132c73320ea416456c82911421081e43b88f7095615c205dc733246a41ec0f7828f01524a8c5ca8ad901ae4acc255802b08c21a5421392cb285e2154114823f229647fc027820710e202ec45b813f08e5081e02786bd03de654c459835304ca081c939830d861a0c3c4194427851e4a8c56c92b30d2a1dfc2138a0704022efc8a584670cde19cc005800f2aee0c8431e88b507720d4c9fc93d932a647fc11197ed05b643bc05592c8884f12ac23081ef045208fc8ff86bd08421b743c6878508e622d49fc866d04ca22ca210c4ab122a246445b883f2d9602f445043eb8496096435b438f8ce659921c3c1c902e90cee19d933d0f764cd219dc7bd0f724cca192c33b226d099e0eb817595fa099c580817515fe25843a183250cae49fc573844303b21f9c4cb8aef29522be2192caff15fa208457d803d1a861792133c26715fd05d657f81751602099e0cb826715f505d657e956d15da0c9421d8afd15fe20841fe81750f16532c57783b308224a6c0038afb0bc64e4a192d56d033a2bfc578889f27fe2bba0ecd4cb0fc9065e1c38657011a08143f7819703b253d4218991b080e2be459b882916d609d63cb8d0e83b3077c2ef8b16832f077c31981d916121fb44ab940f032e3d9a0ecc08d08622be432b85df135627f20e1c3971a7503e602b875e81eb058c23d97d2811b09d404681e501f1023607a827500220fbc10281a30106070c58c991b02be53d4ab18b5f2f32101c1e583cf01961ea41c68b4f08be229c45788d12846513429187f917221c8caa395a30f7e02345bd85e110e62e1a0e1c08301ea09d42ef81c332362c5a0e1c27507de065c31994150bbe2d720cbc77f0f221e0207ac27507de0814325832508b21f4c07a8427032e22745af863303b22bbc1098947129e217ca11944d2a0a1fdc2db85af0b661c8c0e1969f118e032c28c853509b214bc5ab40f5864a03d41c783eb15dd0e3e19280f51612116413a94f5080e2d7c6d38b5c81eb11641f78205112e529444e89570c02503c07a8ae71632084e1f782132ca903d61028459112e03d407cc38f15fd03d622c8205294a2574a2683ef113a1804210832504ea00443f7815f29ea558c22382b501fa03e407a87bf2f7611bc5c796a316f111be06582751b4e25542fe8b7a864b0c9422cc27516d6177c5b64325864a0fae0f28274864b0c943f780071052101415782750c6608141c7816307d62be43cb84bb0bb227046b8933d129e14d4475858b08d613cc22c934d080e369c2878b8488b309d40038af71b4e4d3a1f5c38f04ea001c1f7991127d61c249a7838b29990e3e13a83878bbe2bf2192c275064a2be42ec8ba1070b5ea42ed4325864a644413a81e515fd0c960418b1884eb09d4202832515f2001c5ce8a751356334c5ad4325800e2e741928afb070e29d46698b5b082a0e121c3c40504e90e166a98b9a864b0534a328a7484eb001c0108b6908ca2e6a102c7ef14b1064610281df0321084e4e08862840b25a44c28213132208144b188a3299625d44b8889f1315084e4c281910bbe262a102c1e5032326144be81911a8625a20c8d27f1315063e2bf85853099054e13a818f02a615fc26993e10afe187c30885130782064431085c70eb21dac3b48807040a0c946c7857f04250c967a884f91e85084e1e48e6d104239aa102c57f1d3e3ac4754989f0f7a398c1e48e6a83231b4c7528eab09e63a9a0c7c18f1e35054e78d8153031f278415641538afe16140a9890d0322063c13a857f09a64f842c185850b8e17241558b8b1ca20c7c0168387052608fc7528e9313fe16247574191831e15fc26993e1032251a46d941918afe16140a9c04502a63b4413a85c90b762e540c8418f84ea063c78f8f0d040a0aac2bd832b10aa3d3a102c18f1e5a09d422c8f1e831f187c308857f09a64f8428982750c4618840c7823f279a00b410283eb15d2084cac28385071e3ca478483251e310e3e11f9585279a00b413a803709f20e3c78b8f0706563cc21c2c57f09a64f841c24213a79a00b411f890d040b0aac503942f0526297a0c7c2050426063a1c2cea51d423a7455f83bf1285084e02282750afe16142e485bb042508160c7861f0c2215fc26993e10a2609345038275172a09341c295850afe134c9f086230c420a7c01683eb103211bc2368205071e3a7455f83bf1be90816ac2857f09a64f841028af4871f02a49e4884310964f6441a826d09d20efc3f18f0e870b56142bf84d327c23ca41028b2c831f) (q (ReplayFast.packedGroup 6 0x18fc66491891a8600f41e48a890a8a303c0eb8c9c822f0ed49a58458804b021c10a82f705ae569c17e82fb0c7e332404f82b30ec61d740ba811708b200941d58b2a822f0f24ad382fd02ea350c17d82792bb626f2043c2f7042a021c3b081610ec61d3c17e82fb022e0fec033909123764c0497893d321fd0586169855300ce03ec16e8a5c822f19f42974087842a0bf417b82b303ea0b5416882d309a603ec258876b089a021c297853108f6184c31384e709321efc0dd4087842a14d4270821505660b5416882d3059e021c17b868b05fa3bc410a82b305aa0b4416982cf010e0bdc34584d305fa070408b8b110a722c5207dc45300cd035e2a0853901f5021e29a821505fa0bdc17d8263033a0744a7185d3010e562c1f983b52696136205dc763042a02ec17b4087810e350c06b408785ee0bec1008283083e021c3b083af26960582043c08707d2035a043c201010e2a4c10a84b105ed021e2e885c3083e0a0c100808705fa0bdc17d875d0ec61ab4c52809f15260ed49a583df1fc66224b9544498c8a272220fc283042a0bec1d7934b105226fa100c2fb05ee0854043820101ad0fa69a682dd27150a0e13180d684031abc1318a9310520ed49a58a712fc1035e04382010d5e0bec17b80d70ce2085431e8bbf140e003414194df27d108061008087042a0bdc1f486ab06790fa604382fb042a19cc1d8835994863172100c35907d2085417b820108de1162100c35907d2080401e80d7010e1a3c10a82fd05ee0bec16a82d3059e1d1420f87610eba1aac237871b089213f4289844f23420a5483b451387fe397227ec3ff1741113e01e853b0a7e2a2427e8e1288930b3c10a929f01fe144a20fc81b089a134c345844f083e10ac82a9041045613a2215c111053213dc83191b6883f232490591b50a3208ac215435987d2080401e8087042a0bdc17d89cb0d5e1acc354841f0eae112416982cf0e8a0d6426c85b320fe290483b901f20f641f43f185191c7916ce14d92b3258243bc47292ba89b34a7c83892a52546241c8fd435984020d62224c3590b65107e100996287d3080417d8279b2420ed2100c2010ed609e2141c283089109e617d95a7075d08062b9876b0ed21d8c04386730cde085417e82f705f61ed41f4864f056a003c16982cf1036272c0a985b70082026c04f85f500ad035e17b82d12bd6035c10082790ed21dac00783e9ab4e4d2a13cc087042a0bdc13c86a906b2107a13cc27906b364849a54279801e0bda100c2d12bd6035c17b821505f620a454984432fc1035e043821505ee1d843b186af08de658c5498359137d021e10082790ed60fa4043821505ee12c406b85c884f3085417b85e103ea0b5416884d904f21794141879f016a5d7c73b45e58bc20b5426c82790402085417d88690762371213cc1f504f22a3a100c2f705f6080226cc087324220a4043979f05f60bdc10a83e90bc20b440fa87d704020cf2224c44909b117861f482fb05ee08542edc201056515065c888e1171d0fce1f983ff16da37ec2a08e048b93569c54943e985f60ec43b18761010e5e7c10a846f05ee1d841fd89be810f0bec9a583b5010d0d6691c82892355021e2e487630e9e1d841f4821505fa0bdc17d80870bb60b4c1ac86fd0e4200f4ae48a93257e420496790f3022214641ff8b908bb7116441589cb144a134410189dd07fe33d4606806d16f5080e7af828f1f6d021e4df803d1aa21c843e786fd08b2272c512820309a2021a2e4c3e9042a0bdc17d82b50b660b4c167881b139628942dbc5bb0b6e47ec95097611fa629ec94e45bba0f647fc87792c11fba4acc08680e28b6f0a6c7af905320f250dc83a43e9842a0bf417b82fb0ece1d743a987690b6607d416882d30fae206c4e58a250f5e16dc14d92a907d229622dbd2cd25763f7408d8a588b6716cc504828f0f1d16ce508922e8b5f079c2c4c1e5032d161611d822f1f5d15ee16982b28adb076c0f38c428a47019c8d8876b23750b2e35d85410a920b2c3974513842a0ad416a82d3059e4a9487491fb00a2348492586f125421d7495144e9a0aa423461f908a89b33204b4c44d38d82134c14d82972085134e37491ac88f70acc53887e4867b20a419e446f85f6110a22cc73d2ab5110e1ce83a1071a339a21cc007269d10de8ed917b046a3e8a186c0b905264cf494a833722cd0b6e9169135066e49a2132c2650b82526c1db426587621a1c1db421585ee0bec13281fb073a0c3420282db0e86085421c936b207e469c3b5876123421ccc8d282d3059e42fc4b6916c8863023458d430d85f60bdc186821505b70b6c17e843103ca079c0468263160110c621881e7011910c604189f0861b0bdc17d89d1140609941ce8083001e0b4416982cf1182593c4ff8a1f1b9a34943218a4a85b7001c17e82db0fca0b6c0038083061a330417b874308625fcc7d686b10f2a101421c880e8863001c04182db061a330417b8cbd05f60854132839d03f632d43c68a3f0f2e46a2213c821197d0c3616d8265073a0bf418680830346001c65f87e507de32f4406969d2f5d0c3620282f685b70bdc00382fd033a0b6c21381e1087a0c342028011000e10dc5a48bf10fce308c4d58c2c884f001c0468b9e85b70b6c17b430d84c630ba16dc4050e86265a132c00705fa0bec16d826516510b6e16d82dd061a) (ReplayFast.packedGroup 6 0x32fc1f79665196a16a44fa870b0e1a11ac0fc8a7681cb0e84041800707de4e4cbf385dd0bce1c3465a8c9701ca29da066c007010632f465f8417055e0084644889f18f603342188cb50bba18dcc42814f069903360038083197a32fc44f8c7b082e004465180cd011609da066c007010632f41d08ca313ee253447c87c1129e23ac4a388d10c721f444f389e307de15f42ee834d0702162c0ab813f028616d43d287a108d61a5464b85f726c632b49b295f50a76136c0cc80cd021e146c41986f109fd0c361818007010632f41d088291022101498a8007080a068cb4e8cb5197a32fc1f78c7b08de16a406bc70d1945024600388290122035c0aad4990809035e181809102aa001c414876710225264319841701060044003840508720e840f3808b16165ebca0e84bd1ae2253c29a88eb305a11ac252821d161a643c2fb936301ad02460aa800701062044048830d269e079c584839116150c3604197b90346008420b8083135a0c34003969d269e19144d687a72f5e539cb0b430d8c66020c00383ef2692178c3d381e72c8e643a048c083135a055420b800710521d9c1f7881102f600840d1969d08da11bc26c830d194a17acc1880911931136631985e30f4e5634a369643126e1c3437083c1305a630409e935112725ef46488c67094a1044bd6446f8f2e105c1f7847b060a281c1d8907f235207ec14c88cb0b523102236c4170ece204463e8c7908de11b463b446fb01a60c463a8091929e17dc04888eb08dd11b623d8305140e0ec41358c3a82ab105c04187671022330c2368cb909b231fc3d3958d126a224cbda894b2d3a0554c6344d9800e20a404188110ece11b42188cb888db020c661841708da31fcbda8cc3082e0fbc26c813d2fe223b41828891188e54a418144d99986602423d8c9b301a329a236c0832b1a630449b813d2f6a1b8426c8939305a329c2368c9a89b31914a6c862703461014157851103f214d4235881f2d6911ee32294d90c4e068cc2c446fac3a60b409e846b2c9910c6008808a87d310c408d906d206a0ccc827414f929e04f4475951703f1022e0b1857f029a190c7d693eb0be2022c54d814f075a062c02d93f086ef06742ba8aba86c3092c503429d853a220c22f432d84ae0b72186c083196d076653e80832e45059e00381d91526194c0b384d906061da42a78a9f023a0d840a3832c83b3059c18682af0ece00440038647163a1a949bd820f31aa563c3cb8fad201e165c15083030fca201405984e3271605ac9a592cd247243cc84097cd021e2e1c5c28ae107d1059e18680210ece1b1445c98630ef60ddc30781d9004222e4bf981b1035e39f4c31877b0c562b043628011000e0c0c3f28b75039602cc0b3830122510dde3b3800709ce2a4a0ecc2a103b1078e0088bcd030623fa0ecc30d004222e43b3860f1cfa618c56081d904b62f340be847a83b30084186986306061d9c3bd8ac10d8a001c0f1880903b20ddc23741e380420c34c3182af060622e43b3860f0ef639f456081350d8a06c40d7854103c6150c1bb856f03965e0429385d508de16542988301179111be180846e8adf0ddc003844b0fca0bcc2374543800e1834c3a87e483c71b1400388bb06f209249a6846f03c51506010830d060622e436287670aae22ec1bc8025269a2b6a298d2d1235648e484097cd0d3e0bba289c13507965e5440444ef86062362273c753312d138618e87792aa10c36010876709c23dd400384e704aa020c18684ef0ece00443ea889b26ce0c7400b95db330e5b9467944ef8ece13847ba800701060c3401084e704aa135c18e8779317d139e3b384e1155a3dd2270c767000e1a9426c851522e5136635287672b1e2944c5f44bd8106001c1f7934f2f6a1d6c58543ed800e07641d941f98c8a07e2146c3ed051a0a2c14c926288f712f4894446fa6ea06248949862882f020c1c4431795f2079420b40618166018418b44598ebe06d20f4c08303d1113e8278111219510fe1a0833f206a044485d443194da3df47e7834b1f01109e29381ca86ef0ddc495441f805601d21f4c0c527ca58aa1d7c0370d3213e49eb4337a56a451c19b926e85fb0bf43ef4343967a2ed47824331a1e20cd4872432d955249c2194cab3063a0952186ce37104a109a183c5f900a65c8c62142fd85fa41b4194907e85fb0d0c19b906a85b70c3416d42fb89561af421086dc851b419c14690ae85ef020c21842dd80e60c1a0c9c3cd07a20f540c9426b80e60c1c0fd826a85ab101cc68856a850f14641638d8885071474205840f09dd09e652e881484c7098c7ca8fa106623e42131c2631f9e0d1c7e44263865a0cd47f84201891649a20e8d8e10add03ae07587e480bb0174098947880bb1f6421d947900ba636a043cd8b017a150c594407385f60bdc0438215059901b61e4890b00e62df40368c0e837706744844117829a1e5a05eccf1087e33aa05dcd4302ea0a1c4de40739216527c0398174810f021c31f802505a202f4c4d88270b8202ec32e40bd810e5e1c04382fd1a8602f40ba83c9137902f604380250e8a0b4c168863f05fa350c01e821505ee0bec1e48a89017a045c29d8cb303ae308208bc161022e3324541809f293e3d847b184531ed505863b587610899045e34587632049009610a82f705ae0bec04382b30ec6569c08b95db004a))) (q (ReplayFast.packedGroup 6 0x446c86a80a90d3613dc387879884a30164589408d972a00143b4810f0152004c046825123a64cb401a888484a31bcc27b81fb23ca1a6c2d583d283f70b0443c85192f3a19a20ecc2af016e004c932933b22324ca416088790a320444440808d114a19a2002c303000a2e5405b801301071d740804005860607640858b95016e004c145810108b60484093874f219a474c15b82c128fa14644968851010600120ecc251172a02dc00992651e02463c15781fb04ca0c4c23d83050046045c0ec4265816e004c8c7926915a60d04ca7923884a32e5405b80130e1604041814233811a2e8c3c583068327094426740b7816e0a820c7c03515a905560418d24825f1e5c52883b71a360ec47d68163096e506a05bc12f0dfa10141e883d7016e0f9c56286450ec601cc0c98a2105c600543448ae2825f101405b8215025e20dc006854c825f10141ea83d70e0e04bc009800715261e5c3218abb1c7e0e02097c6531bf102de0aa82a5016e191403989d8816f05541528233016e04bcb558a3e825f055415287cd07a208cc05b84672fee28e41e68013000e4f3417e837f26960cdc27c80e5078226d454997c2816f08cc0aa82a50f9a28644e181b1016e063c1528a3907ae0f441e68013000e2e549e6826906fe4d2c0978a9300e6194c0c9412fa58e4adc96690f3210204bc7f140b780220f340aa8045139a0a944e1823307ae004c003841702a62e549e682692abe26dca97958315261efc7ac80b684670554152836102aa0a9415e83d1079a4f34125826482ab004c11981550cd62ab2119c01304660f4421281b119a60be420b91e71eae0bea17cc23307a2004c2128cd303622ae458e8007076e07b42fc87e50f163d5c17c89a284670f341e88013163a0ecc2129491159206c420b82fb23cd055611980210026001c54998ab02a908ce01083b107660f5c1e883cd0026001c12b94f5082e2a4c18280730ca608cca978a9f0e0e1d642e3900f07d22a82237c4450ad649b43628f48862f004c18b4333802641bc8288333206d11b6009835b02323f441998f8a887300bc33c427993be09e21fbc5c12b110fbe2df85c5062108161028ba4833f06cc0cf81b886730ce48d692d906824a6a1e3c7630ec235421c8cccb12060a6c148905e871b47147cc4331866242fa0a7c14f26350e0601080131dc23b7c4d1810086b7414408c8fa286873ed408c8b4a862f11142b59158861b2bac0f38a7c86173e94199913104763dfa05bc0b7201d0c1e0468ba485f7004c55c80212f9e0a2c445807313450b6e7d191c920a2476c39b811909565b2c68f96c481c3004c4e88a0705b5037e06f80e11fed07fe06f81ff01c34c14255930881bf037c7fa84ad260d037e2538630800b037c00280e084270154542420d82f205d20f6c007010605ea0ccc007010629a43c8817b926232fa0abd3a5027250920aac3d1068605ea0a1c22d24390246b8286ca8027050c009809109dd050e3b3809100e61d840a1815502ae004c0038811179209ac183417b87ae0f4438382550cea403a0abc8031792003a0aac14301220eda0a8cfbb05263d920a7d24f0526425a0a1c0130122050a0a4c69505f5050e003813f860a1f92072ca77010607945d840138122004c07283b28213535c3e28aae816702cc08e811f16723d6a072c007299620a2009c007002620a2066cdd3047207b2059c11d023e3da202ec5030211004e048801329964d2a009c13f0caa00440ce86430026532ca3281510a3e01743628149269a073c25187e90b8617440598abb080a0abc0488767000e20443b583010dca611c26a80cd0a7a2d0c0f0888901c9033683b814301990526008813f28ca190c0a8805d080a0abca6586c50a3e004c0ce857f0caa02443b380071022101c3fd87fd0ffe167c55d876b06020aac072814920ee2ea408c98471fb105260a4811d0a9d0396003817503ca0394afb8b5b078e2ca20a4c1510afe195400893ed041e165c0a4850f100a2504059937109a21ebc2dd811d09ee14f45c1413f827e10ec048876719a6593c4cb934b0e96008439f800e827f1e5c0488811033a05ec9ff934b0c0e41fc09f876b023a4af20a1c119041904fe18b8174819b001c444817525060794afb40918022001c1f788111052194c04894f502be558c49f93b728f2101c3fd80cb080a0ddc066813f0bc6053c0aa83910286079c57c816511fa239c72b83c13286389a0aac3a129ea101c1f781551baa18cca0e895103ce22c457c8ed5060a338a0aad4f5080e0fbc31781e706062d7c9e88212829f53d4203814f1b5a079c5a888fd11ce36acc068da8829f178c0a18e010f164e4a0a1c5e30abd04fe008813f1c1237fc0f38b6b11fa239c6e5413fa9ea101c00383ef027e050c18189fc82870e34185991d114e22a4449940f06b627046cd83011a0d04fea7a8407002239a46ee838d03ce117c5d088af02ca23f4a268e5d3076393a066d4f5080e0e6406640e5800e0fdc6ce8d79113e35da066c007019a375c7018e631cde6474a359884819b001c1f783a108be229c45488ab1126503c47c952d019a37446d798851bb1033600387a71ada4d6c6fe4091800e20a404187671022105c0488cbf197a0e841868a75019a10140aa8c7b01ca104463597bd0b821eac09f813d029a223c65a413f800e020c65e87a70742) (q (ReplayFast.packedGroup 6 0xb600982af259a46ac34d8ee3016e48e484080a9000a3f8c0ab81190d4a0f7c0c740238032101401680b70026008c91c83410556463a011c02d000a004c0118fe306820aac7d14023855e00b43bf8019000a004c01182ab1eaa2c742ab86c506a60394ac9908081cb02a40158119017e211c9df80e524422d9c8bd40e5823200ac05f8847107a20c402796e1083e199c0bc818f2355008e155802d0efe00640098f55163a1b141ba991900450386122941681034144b8191e0805b00b400f82aa805b007c1818023005a1dfc002801300ba0ecc1f6836304660d6c19a97cf02323f4202ec77f2fe62b341cc402da69a53d40b583b2804704fc016401f880a006605b80110026008407080190202008c3558109003e017409f89b519a60ecc0ae81850101017600f8013016e006407080210202008c3558109002200b466983b3030a05341cc8081159900b6003813a803f008400c80e1002602dc08080230d560424339801f163a4d0c669841703d1008e01080190026038407281090046007c58e8341079611548e14023802200b400980e1016e0084080874f16761c84072810900ba04fc669802302b904fe3c5841703d900b60708013016e008400c8e45020206c40d186f90df64fcc3d6802d05163ac202ec02101c203940848013016e0404003872100ba0b74011813b882e17e202ec021003203840728109016e004c080875d08b61a4c3a782b70ec601740d88005000e0c14122934f19a6296c56482fb251e1fcc8c786411f450176010801901c203940848013016e391408081b10346001400885830d021dbc3ed89b914a601743ae874f09da295422d8b3b056e118434a86bb027e0ec41148305048a45ac09d815d8f160ecc18381e7073104fe010801301c202dc00c810114a613b43ae85831c8a06c40d187db00ba001400f8a5706822922072c0210032004c05b80e11c8a04040d881a3000a16441898ac509da1d7422d94490cf61dd43bb81ad00ba2f0452a869501ca007c52b8327074a0b6a072c019022e2c1407287968277336c47886f51f8903963b98011000e201409f83b68033038400c8021016e004c89a912b051640da070c0190042001405b80131472280c07091351f16456c8b18695206e0a4c054916703361d8c8af40e18042280c51c8005016e004c28488550562281c1b0867302ba08a411f80e101ca020c05cc1190171039600280131ed642ac84c90b520ae0cac103995320de0d4c9a140e1a02a4c7499a90b124420cec0a4401983761e5c09e8021016e004c00c80e5032604ec0cc8425060a03820c9c1b5037604f40c9802100260b740ec824b26964b445668a6683b306d409e819300260ecc7ba41b599a603920ccc1a3036a334c322865081cb00640dd813d03260084072819902110396003813f13a100660dd813d0326008405b8013020228e400c81f903da06640724019804204f40c980b7002626d466983b30031039699e870d01c906ee321813d2619064e01081a3016e004c0c987970afe190c7d68a630f66168c3ba8ec300ba04020c9c0b70026064c20b9269004200140c48109216a0a4c99e86af172d064e00280130caa53d4c8d83cb079e0ddc0c487970762092c21240f9815200ac2c0962a803f02dc009815d210248e44f0801e81732b6405b801305560a4c9288a0324be62bc45e8841095608a411f88a123d9020e00280b700263f141499014804b3dac72d822d0e2a415a002cb95000a00940099081016e41441a0833f064e42d481b906f026a4f2cb34810100410096ca780050026095c0128193149a4fdc33990b501720edc0c38a5b0b4a0552012c005329e004c81b9051069642d412b8060800b0014ca7800504ae0094030c011076e1e5c0c3857f2cca190c9ab9425081a1dcc07c4005972a004c0308083000a3b8c01f80250602045c0d7c011000e1f94c238994811b01549cf4061804a04e43bb808314f2100a012c083055e2e5401280050026018412b994f07620edc56b842506c60d94a7a97f30026001c18681dd269e4cf48f392250daa2ac2030c083055e00145ca80110026001c3078f75163a00fc046818302fa00840d7814d1596618c3628ac10cf61dec0f180570baa403cc3c976900c2138c24d8a8b0396643c0ee811d265d023609a803f0022001c3f29615035e008432198630d8a2b045ba8bf50ef606ec0464109816e004c100408380262e5405b81011c8a001416e82570106164435593ed03ee3b8c0098b95016e0014041810127da004435584050dee39142c88313035a1914562876300e6001c01f81af022e137c49e87e511de1dcc5fa8109011b109ca0d408380262e5405b800505ba091c12b81010e9e0adc3b18073004a116c00382650516122c37a917b12ca474c34982bb169a0b2c6ce4025972a02dc00980830ea6096c002802500aa023402184c90135023605b82af172a1da403980250e2a096c002801315160234932918f24ce47b492886990de25becc81892104564ecc91c8a7308ea2e4c24e858732ce2b4a046c013055e2a2c287808d03b204745a341d9855e004c128873901521bcc0ec4251a63e0aec90941d98d3200dc9fd408da6524cb498b9219057624ca012c0b7172a009405b8b95000a004c3b481d904a20a84046926724b225b48f642a1816e004c87190cd221e) (ReplayFast.packedGroup 6 0x7c0108ac3055e002410a8167010602e461c97f312be191439d8759043a60d4a959769011a1224ab1867306420954066c1831536110c23740b98ca6191401082af0022004c2fb856901aa08743b686e50e0211e425c8b210f3e1752041c017003e0abc012802d0012059c32980211586191400880130106027c2b480d5043a1db4380847929d6131c3cf8056810700b400b82af004a00245e48005000e2a7c5b88167042a004c04087e5010602e42b4876d0dca135cb7f40b9800e00145b88a9f00e21482041c01f01062b1a012c005000e2a4c016801f000a001c05c802504aa153c10a830d0fca105c54f934f0232043c1d183311fc265fc082805503fa5bd2012c0b9002e008406680e1004a1f549d04025802e008405c80cd0026576c3d8801f005a0014003989710121d045a081050ea61d645b88a9f01020394012805d269e33dc1d18ba881cb0014003801f153e00b45b888d9156a105c227843f258a08bc90040e18026576c05c801f000a001c30a81b1312e23643a0875900ba041455a8cf7153d033600984e10c2a033205cc017004200b400f8005000e01cc54f80b90106095205cc19d01710336329801100260c7418d86730cf61a043bd88d52c5d02e65ba801100263cfc0e5831d063619cc33d868111aa6412041c02d000e005c0028b71073a368c010801f1e7e1b140f3854f021e0cc4b7e91ef1002082c4d2401f802e0c0c00f4081819a020200fc009003e005c0418acf003d020e0098021022e40243cb838f298e4fac1c9401f803e00b600b8300803f005c0b382af000a001c5e4801f00124fb43cb8b7100e611dc04f87e50102020c110401f800a001c549802d0d624e0400b8bc902ce00140088013000e01cc3eb93ed0f2e2dc428a8da30b26166405c8221010235a400f40b988821f92016c0171792059c0028007005a2a4c9f68b7101021f9404180730441020e0028383280623ca040cdd301023e9c7c9408184762512016c797013e17bc2d08025807e06ba011cfdd1fae13e47af401f816e115c1a882b9225900660028013000e2a4c335934a802f005c00c8405000a02dc0098007152619ac2aa4019880a02dc00b873300320c1405b840503465a7402e8797051900660028013000e2a4c3358442802f0014003874f002e2a4c35580130ca6164455540178e9e1d8c00b8305080a0014009800715262a7c33598cb26d61eac1e5845d0a9e006408e91a0803302dc19493ef131d005e0028013000e1d3c00489f3312e2dc4221826a80132ab4002c0b70026008c004802d002e42d4532801f000a002400980171ed6008c85a820f213200c408b8019117241bc01690b10226047c304902f055641441938025210225dcc51886d215623dc25586250eb242ca00fc2ab002e00240098023216a083c84c8117003222e4837802d21623ac475980051ed64144193908100e62c14c5190ab095616b482b82450621005e0168009004602dc009801f0102040400b8083041e49a48f380a90d36046407c818f045208dc11692d1244a0ec4070836b25320f149884083802e00ac0098009016e00b40408101003e04f401180b924d24c840548083023212a451540b9802e00240408013016e00b408080191172045c05c925123924a2c054832702324adc5a598a3263102e600b8013016e00b40408101003e13e405c8a73117a212c08c80c48173004c00480b7005a02040808117003222e400b802b003e04f425584a90106463c916925f064e628c91c408389f202a437993c9075e211c42193b327b211d41a6962a802f004c00480b7005a0204080801f004600640028fc51d223a3c80c8fa3015222e410780350d363f448018857002e11c419382ef056a12747f182291a362c148098311045e0d0a040c02d0102020c15540818556007c00480b9140d007e01680090046004c99e801f10aa0aaa00fc005002600b480a80b724ca02a400f80090232008c99e810123c2083c116931d0d42063a016c0191ff9007e0048023003202dc0098f53267a488445c8119252a007ca17810123c20c9c5a592cd025e4cd200fc013048a08fc10b4009803e0aac0044017855e001405b80131f8a405442b99288013007c15780090046001405b8013002e00b49349019216a109499e80a902321a6c0c78229045a0ec41b29224805b001c016808115e61f92040c01f2bca006400280130f2e190c2d194650be20ccc23682f70316526c1798b20805b007c00282ff005a2b3ca4d402d803e00b40044017803e002400280131f4644ac1ad8173002e05d4016c2ff076d005e009801f055e02dc8c7800506b641448958033015202fc42193d901020ad401191e700321e5c32185a328ca17c418b818d2935002600c8405055e006400280b700260aac7ba8ee32796005c00491351f1644ac8b3903700560464084400980260aac77180191eea4f2c0958017005a001405b833f231e41447d181ef015200cc0bb80e5219a043402686cb108e20f40048075032208a42ab83df05ea5bba072c02d05560014009833f1f46414405b918f1dc63dd409d83df01ca004c1558ee300323dd49e58137027200140c481cd09dd03960098ee300323dd4c7a8353055e0bb4072413b8d4a055a016c02300264b4400f82ab0059042634d80a9031e02fc2ab83df10862c4c9ec82b52e01))))) (q (q (q (ReplayFast.packedGroup 6 0x4bcc18187670ed227fc4e5898121164bac97e92e10cae13d434e88da81b3001418280e101b2127407192e101ea4bcc25692eb01f715e407cc76b130103d605b80cd01e34e74072c76701a9038e002810b01c6129c97980cd25d503860028031005e038206cc005009e0c140858079108223dc06c92f301c63ad4070d2e127ee46d206cc0050ece02f206ac0051aa22602066c0050af21d944c040c9a5e6038c51c92e0817b51ec4c040b7800a02dc18182b300e61c1c26e40b9800a348a05bca45060502d63a78761100d02ce00283b31425023600283fd0f224bba044c00501f5021e04380bd1646152467c405b80b609ca041c0050961018600284ad0a6a0a8c8208e75236a046c9e3854b11be248a02ec031105a5acc092405b90420362016c005056601cc3838025005a20443ab876b104e64846a180bb00ba1a2c29780c9103900b6002802d004a0b7403982b30c7e016c3b482590cba172c00f405b800a0acc03980251a86017434584b1250a016c46287b70111017638380b10e7e1b8a02dc005004a018426980830c7e33246a195a7056601cc74b80130e0e032c02e832d0db225ec38d81ab00b614cc06c4083800a114c258405d800a00946a18061005a12c40398e970566020c02e808988320362041c0050c7e0a648dc8f951d9e1f84086893b13aa0812030c005005a009415983db11a5017600292850962423c3db8a1d133500b6002802500e60acc4e989ef005a350c493402d800a01cc159827f0ce200944f5868b096207d426987d714b2350c28e840f08322072012c005056601cc01284d3005a274c13e89eb13de02d419e95b705a900b600282b3004a00b41f08007026a0cf4bca8e76805b0014aee833c804b0014003813d056601cc38382dd03ea3a5c01289c504fa0a041ec83db0ce2007c12c832d250a2aec19e8525086a25cc0dc934f0fca5ebc250862d0bba06143df80890f1a163c3708937005a1564258402d800a098c40881611ada02cc2568b52804b001400382dd00e63a5c1598025005a01744e7801e80bb02d41d680f0805b0014012949906790096002801d080e01cc1598025005a09fc1ee800500e60acc13f82dd003e09141968259071602c434580b5001a001c09e870703ea3a5c19e852528b62aec03083eb122e0172030c00508d60acc058868b016a0b740398973037261ac9a787e52f5e18b443d85dd0b1a09cc476855907fe52c202ec00500e61c1c55d827f027a07d4346879f16761b44408876b02c2124c24b8aa504e603642a3888f07fe02bca44402d800a0acc039801d004a007c33887050e0609ec2238445000a0acc05a80730e0e3a5c55d87f10ed611240069407000a0b7412c9285048a0acc058868b003a003411481f50ed60584a4283f309d2239421592e0804b0f64630827e80430014443829705363a5200fc0051479006600281b6802f24bc48f40138c2e188c0d186e6801f00142ac40098012499414d906880130a3c14890b0800f06cc002c005000e2a4c00b82ab080a004c33580190012005c155801f001e0c1451f4019802e092c1d8400f802e0aac50180b70032003a00fc009002e0aac18289d08013005c1558b950022004c00382dd049600244f9801f0d5e1d3c3eb8807080a10ec429401f8012005c15582dd04962e540098007080a007c3ac8ca110a6632a00fc0090ca6005c15589f3080a068c039801314061db439a8741004219ac16e824b047e08a456c8b95000a02dc007850f26965fcc01286130a52235c0aa801f029e63647bd902d21a6052488a4025802e054c5ca900f0311008600b8ad9055620dc3cb800d0a1e13aa00bc009002e00140098007004200b43d8838306020c0c1db8a9f127e105c012994f00c25794c4b88090eb21d041b18aa1020a33da012c017004200b40098007000a01743a9984306c61da43298301025e0e0c1db8083127e105c1818a9f1b4602cc012921705764caa02ec021002e001c0028301076e2dc4016893f082e0e0c041805d011a10c43cb408da022050c8ec408382c61ec4329801307de089430d86150c52223202ec013002e0084016866b000e001418083b7127e105c5b883030706368c05b8011010608d4117805d1f425f94082879712be03d2041c017004200b4003800506020edc49f841716e2020c11d8fb3022e1e5c18586430b45020e00b8021005a0c041db893f082e00448bc808b0f2d017611a822f0aa20ae47c7402d86020ec2010c017002610140d1866b07660b842028013002e19ac1d989f300ba10ec20b8021100e02dc3a7828c8043005c00984050cd60ecc1d880210059017600b8013080a19ac1d983b113e60084404802d8b82174cc8f4025816e419c08c8fc28043005c00280b70026001c4f984050cd626d428983b10766105c08b8181051a0c143b18a9f0166428408c900a803f001400382731046033c53a4017802e0c0c00b802d004a0abc0048021000a004c003821502ce2dc40468081003e331c5a08f87308622b4404401f811a020c0028007003e002454f86530a9e046402e8fe1028e3e82046c01f01065fcc00b80b7055e0094016800902ce0854010895f1586004400980b9187202343b680cd12ce5a9c36b40cd802e007c0b38021158600b4157866f0ce61adc240849b0642048c12a9563019902360168017004a) (q (ReplayFast.packedGroup 6 0x14114803900ca3cb479782dd053e4904054803b00c70b64bf6821b2df900ee00280390452019416e829f24820154020809b09864b8426592f3093a482c4928799149a2e4c43e92fd0076454a01cc00500ca46d4031807b007202847f68055056602c416980a302050286002823b045a02ea01cc00500f6018c05082b301aa00e400280e18ed6038206ac0050d7e1aec05d4039800a01ec01c876925e503466a181048073001401c8fed236a216c43688f70d2e018c15980b1014201ec03280d10ed6158401e85730db64bfc08184ab085e002c97094ff25f9034600280f900f5028e002876b01450286002857b00c500e6002806300720282051c561130100e600291b500c62e4c8a9803900ca0cb403d80a3093a132c97986970d762b92051c00504ae0194278407b800a018c8da872300ca4bac03d8fed00aa028c06a8b9304ae0344196915325e600e434b86bb297621b447b86db093a129404d804325c103560028229236a01947968f2f01a24bcc117920b05b25fb4b7e82a90d9e0dac1b2816d030e0acc04f82e5092263f2068c0050566001402a806505a63a1c3b389810ab61df205dd2f30e2a482a051c00500c601ec7f680a1a546001402a91b52a420cfc8a9803f026a023c159407b800a4bac03191b500d20284051871500f6482c951821903d61a3c350869f25c24bf4a90833f0eee454c45c93430b3a575a051c00525d64bcc34b8be080f700149758063236a1c8c38a920b00f64904051876701aa260420c8a4680f708b4017807b02e2628a051c00500ca02c4169995b0ece350c4c040a1800a4bac031872300ca028405d80b105a61c1ccad908b0236028c0348065071608340028ba70ece260205dc005236a018c38a920b045a00bc032924100f605e4051d2a304b20b7203dc2bb2dce21d441f86f5009e01ec03a853f0145028600291b525d6018c391806525e61a5c35d823b095a1b6c48a8919116e20fc16e80a1248219049058245254605e4aff40a1800a4bcc0328f2d1e5e02c41698269141a1c1c3388681005a656c0d48a4f0f36161c2cc847325c101e641380ba80c7001487d91b50566018c3b48005056646d40328f2d1e5e4bcc03c8229047208ec11792a31fda482c16796f32de21dac367898102da15cc0724079800a01e497092f30d7646d434b908b01423fb425589928143001497986bb236a422c01a82b300ca3cb479780a1048e0b3cb78876b01a2260495185730ac249dc072c187013d0346002869700ca0b743b594bb25fe21b43de9500814300148da92f3211600d4032920b2daa21c443b886711ee52ec196876b000a4a8c8da92f30d2e1e8c77f4079800a4bcc03280a100f23fb4261825709e101e600291b500ca08ec03c883910764fe443396d510b6482c12282dc80f3001484591b504760f0c4dd8005236a08ec845810d009a00d403c849d296a00148da908b021a0294032802d1695028600291b525e6422c01a82b3254608e40508fed021a0134068920b059e0cfc8a980f100f2127407294b525f903c600291b525460acc7968f2f1076219c42d975d2a424e0445c83e10a0a068c4f240e5800a0d0495140d1800a04348da92a3058e0cfc43791532eba030624e94b48143001495191b509860cfcbae94b522a5018e00281f521f6422c052872300ca4bac088851900c63fb405092f307ca4b8402180c1254608e4068920b048e03762dc8b248183001402180651e5a3cbc12b817f0b722c94117807324163cec263885c814300140318fed21f6422c97581110a3200d40528d192416014416380dd109e211405092e109ea0302050c0e52d51018e00290fb25d614648458111014a1c8c07a92f30142018c24e80f101ab00143b3803d1301028600290fb21164bac088806525c2143c54a84f526da2dfa031c00525d63cb479780a1045208dc11692a324160b3c36397152dde1d9c031837300160354262985c8143001487d85190e460194068920b0492028207ac6970d7608ec256899281c7013416181c1038e22ca070c9531301036602882c718e5034602882c71a01033606c92e0817b0014bfc40b78d4a07da032c005060a033403280730606088c33780b71416176a05bc005019a0c1403280732dca4bec05b80e116264bcc97092eb021643ec28c83e52115019600280fb000a03447f680b725c24bac25380cd00be43ec0328305021601cc18180bd10221d9c3ab92f309a24bec48d851907ca33b46be823b047a0b2414e40bd800a02f206cd3e32aca0fdca0d40b7800a033405b80e101b24bcc353807316261d9c00580d5280d038600280fa81b30014066830501b243ec18189cb14160aca06cc00501a23fb497584ad211600ac06683050216013418189cb236a0acc11d869705ce01e43f592fa81a3001406681f3060a02dc085805900e60c0c09089871626049c111908b21f64bec97992eb0cde146450282b30cb60f9497087f5280d033600280b7241603647f680cd25c25984979830500e60c0c0908127139643ec97591b5056608bc38380d10eae4bec2978519058e3372068c005024e260406a8770819b001490580d91fda03349798121024e422c87d88e525d50336002920b000a033497580d91fda02dc039876702421d4c845898121f64bec27a80d1050d03660028305021603641168235236a) (ReplayFast.packedGroup 6 0x1d9c3b48753260243fc978896d212100c6002800300e600c401c807b04120094033808700aa02443b380ff056601d403e8a848123001410491bb30fe08bc5c992f922ae0d2c981941f3211021e00282091b861d9c34191ba80f7001403387570ea646ec1178d5a80730014012800300ce00e41788757242100e6002803100e60094001806700721d9c15980b100ea01ec0028dc301fe61c403ed535076100c60028073004a000c033807d05ba00c401c876b000a00041598075009601eeb7e95350481012e002916f241a481c05090548073001490896fd00be661c54282b28063001403e800300ce1fbc0008039006214d43b587690a464c047f98d5b0de21d54211886510da13b447a88f700f61e0c2b84031800a00e403e80250006019c00080910ece02ec043804b0062148c7ca91b3095a027a018c0a3000a1a6c37882091466108c1a984ed00621d244884091800a46ec980809125e102ee00291b725da4bd45e78fee810f001401c807d00e6000c3f7800105663a1c28b8061010e219447a80a300f64bb45e792f480f71bc403d40a3800a3fbc7f48f6101431bc4cb24087800a1a6c5b396c31ec1018600285231f2a46dc03091b28073001403e80250006019c00080550072148c8dd91b70a6a021c3b3849d2366027e73a88fa8073001402a807d00e600940018067000200e43b59301056642443788e872d7e1574a508043024500e6002805500fa01cc3f7800100724bb437886bf0566421c7438b670a2e219447a872a8073001402a807d00e6009400182b301623a1c542808709ca00e2043c09b2a56021a048c6f132ca424203ec00500e60094001806700021d043ab87530eb20bc48dd80831ab64bc49088bcf1fe6015474382b280f71afc39540758fb24012035c1e5165101a61a4836506b9019600297fa80c7001498090ff242201460288d148073265c1424025800a000c03382b300e60c0438384b10eae1dac012852f0a56283405881a532b50096002830100e60acc01281050cc22832012c00500060c04012807305661c1c1148653007209fc4f7836904f900e6002868b0006019c25881610ed61d5c012807305661c1c32980010fb252640098abb2c4653041408015044e13a4697842a806300149a583b520e247ec7e992a1253e08d408d84f71645000e6a195e11292001441380030c7e6254af08d4306be00f4018817507564aa401c8b19161e2c44586853725e2018c03980051616041458390ff08164b6c222836b24220b1c4cf4063abc2209c020d8a7016500e6af082668063076c31f98952bc2350c42c88271a86000caf0863f312a0d7c32980051e6a01cc01881051fe643fc03781c88063001436c809f0602093449d82b2800757846a1894910420ea2000c00500ca000497d80311a86000c413835f0e864bfc08280408007000c01883c900ca00e202dcd43162d010602d90fa80770f2401cd7871a861f0c0ba4031800a260400280010eae4bea001c00500024bec3ac80052116047497540018006000401c8065047e0b72001c0052416000403282dd000a000401c800300623fb412780c8800700140188fed000628ea018c001007201940194001800a000c975908b023a0014018803900ca3cb4797803b1fda0104000920b04862fe442e97ed0bee0b6410d985e8003001401c803b1fda0004032829f049a01ec920403b800a01a401d920b000a00e414f8063248100ee00280312116000c00080390e46019414f823f0e2a0b64bf69241163e5bf436782bf06e24b5c0b5803b08821ca4597403b800a000c97592f3000200e439180651e5e2c941f2879d019900c6002908b00064bac00080390e46019487d80a50a32044406c920b00623fb40268a7f00d500c60f8804104860372001c00500720194018829f00063fb4019c24d05b9000e002803900624f34905804f053e000403282dd0496093c95192f302f200cc15a82d305a2263487d92d710ea044c071883f000601d2019c00501c20a7a018c005248200140198fed0076001401880390e2200cc7f681f100ca01f490582dd211606cc01580a9017e210c9ec887921f6017c099876b11a6260203ec00100ca01ee15d8073163d018e0028001144602a48454031800a00e40198fed00020194125824f047e4a8c243920b02f2013c15d821110ea20fc031817500ea01f4bc78031093a4f849704063800a00ee08c908a8067001401c824d2116019416e8041000206ccac292fd006643ec0918b93099626644654033800a02a401c8879021e21fc42480628003001401c8065045200cc87d803b05ba422c14f80a5248221e443f884900024bac0878063817e031401b84ed2d6e4b82000c87910fe21240528519022202fc0008a7e8077001401c803b00c601ae14f924080c7001401990fb00763fb4048908a807708a403282dc8067001401c80331fda00ec3548715241608c49518253000d00ee00280331fda00e4845802b045201949798905046a482c16c93cd2fda186456892410cde4b5c93e83e3245207bc37a80a930ce0afc5a2826f144e454c035812d10f900ce0028229007201947968f2f00c600148458039007608a403282dd053e490405492eb0082015404d920b0f3221fc4248033124a4bcc26492e1006e13d40614033800a2e4c8a98033023a02fa01dc0052116))) (q (ReplayFast.packedGroup 6 0x61c123c1e71619090e4eb8bdb192a07942d78187175d08ce0568231028208cc1218e2f048a101c20a99191b7509166a98c088487050411880ad0466177c11ec1e5181d08ce414991129ea101c119991b047a090c4108b3703f637b211ece231c5e379c1fa948c846753d42039911046636ec71181c3838638ba119d4f5080e6444119823d0487177c714423d8f4e0e5ca7a840710421e244478d3b28da04f429c956f195108ce6e08b371b710506056882104620504c88893f114608cc05c823d1b7236a46da82418a7235c211ec0b9322220841cb87a7113e379445f8de0847308e40f38b52847308dc0f38b62846f1e9c1cb84b3157908ce6f38dbb2946388a0a0c0ad0282532c6dd81e517d9050609d889f1bce07945fb413b936a1d5c4cb40ad846602b46a183ab192a0f2464e87892f0e58dc410823918ea08dc31b843502760ff40a08309069d08e631b88210f4e51c211bc3f9190502b6bc396371042301c5d787892c5a04f41ca80ad181e1b84a658937300e2fb2119d8911a860f2464e42318462386c1198d43192508ce1188e1b2f0e075c60242319c3e08c46f1882303be324c5438e1d046605fc6698e191b6e0e5c05e888e8463208c0ef8c931c3a178c118823383ce2dca118ca8702fe02e470c8e0d0c9a1e24bc9894d1c4223e4a6598071b6d071690f84ab242506a6bda8b9c834f1f14003401b87fe006a0c9d649034e071461b88c30352064a117c6770d0908b60ef841b112a068c0448e7100fe0104726422baf0e00f460c4039809e00e2113c011002a00343e28458844b05e4295421b8c2a18a406942198162656a10bd0b12232043480a40a782220a6c98e4005800a029a10ac005294108460028338841f0014214420d800a09e20cfc005033d082e00282cc837b00140de4209800a1402103c0050e49081600289be840300146ad41fb800a09d20fcc00506b107de0028dc283df00141ae4161800a05820f6c005072107ae002871a83d3001427441e3800a148a0eec00506790766002834881d7001407541d1800a154a0e6c00511d1072e002913e838f001434541c1800a17320ddc00509a506e60028314836f001430541b5800a50b20d9c00512a506c60028462835f001431d41ad800a0b5a0d5c0050cfd03a600280e8834b00144d8419b800a58220ccc005248d064e0028a3083230014234418f800a1132013c005004d063600282608317001423f4189800a345a0c3c00512fd05fe002897882f3001433e4067800a019a0bbc0050e9102be00280ae82e700149424167800a59aa0b1c0051dd10576002993482af0014c1c4155800a5d820a7c0051d2d05260029188828f0014aa74143800a1fd209fc00528cd04ee00295dc8273001418c4137800a449a09ac0050d9104ce0029088825f0014904412d800a4b62095c00525c904960029084822f001487a4113800a4a72088c00525cd0426002920481ff001487b40fb800a4b8a07cc0051fdd03d600292f481e3001498040e5800a46ea071c0052081038600291ae81bb001415940d9800a3e5206ac0051e71034e00281b8819b00147f540c9800a4bda062c0052541030e00292a6817f001484340bb800a3d82050c0051fd1027e00291fa813300147d44097800a43e2048c0052041021e00283e280fb0014922407b800a3dca03cc0051fa501de002909080eb0014978406b800a4842034c0051fe5018e00290fe80c3001496d4059800a5a644ed84d280130014004904480a3001497492530512472a020c0052be500ee008800503a100e611a89f880635e1c018881100f100c6bc381751a8600c401d97872cfa05d46a1894907562adc4108041007a18fc6648d4312922be455b87891042400432b803930521dd43b9863f0e9900e6002930326420fd401c8c84807759f401d403980722d9201dd78702ea350c01e87c715f215f401d800306be18fc664978702ea350c01e86570c6a013458b8b11161a2c64410864909b6123c29b84fb07ea026458598a7119d0136bc38266807322644a4403187921f0a012c0030fde000401280310072016400287670eae1dac16e804d0a4643048db81fb0a3201848c0404d800a0b74031804d1fde3dcc7f486f10d76146439589291c2e3d82026c00505ba08ec42d886d11ee013487e90f7095a1892026c00504760b74026806900a24bb2034c04d05ba216c43288f504761bc435d872d0e56034c035891c80c7001434d90f925ea4ba4378908907a613dc2d54059800a000c03b4051822a10e201cc073004a014400280390062000c3f7800122de433c002806724221d9c3ab876b2412483490386bb0de2146439589291c2e4152028c6532de25bcc3d8866f0cf61b3c0288e770c2a188402c8f3b02da2a6c1bc801f14361e4a02cc00500b2018c03a94c100d101d62f8994a80c700fc0c1809680a3001402c837d06d60dd4192801f2dea506c3c940398072001410480310006019c3f7800100a246ec87f80630eb24bc44b5909080a3001410480310fde00043ab876b00ea014487e92ed12d613a2028c0050de2014487b9965204101d600290c100a246da01cc0050006019c01c80750eae00140018067007201d401880010ed601ec1178523218246dc4b6904080f7001487c92f525d225b48444075800a0e7c8dd4039800a00c400180670002) (q (ReplayFast.packedGroup 6 0x22240a484bb025a2cc42228af9074205945a887a7111e16a4c7d89f5027a13ccab78b6482cb178c44f87d11bde35c40c5813d0c8a5eecc098b54811705440f2817503be0e8403980110062052403394cb011606a45858389160e1e5c535840b018625441d688b11daa2c0a0a8c15102ea07940188b9d24fe04ec58a4153835249fc58a415183465a7457c85dd2f0e2a7c45184bb035249fc1fe8073160e5264a448411272505261f883fd16d904ae0f281119a862d6a05ac5f30035016e500801a804b009402d804d004b4d3c5cd81e5004a05d405a8ba311460e6a05acb9b032e2e82012cba1016a2dac3e88024816b2e6c2c4813b174500965cd85891746019c05a898303ca05d4c88815f01722be45c285d9004a0004c27871d0e32253c3cf944d2d6a60ec1918b8f0bee530c0fe4025973607940ba80b9170a16245d1991100ce1c2c012956515f21e5c25d8d7109e604aa05acb9b17422a7c27e8589174604445b581e50fa205d49a794f52ac664449db82e915f22d342ec818d0ffa1fec05a80010e1a2e14322818a82232e6c5d08589174604440ba88a3269d04460f28b9a80bf07cc005801500be074a083c36f076903b6a76801a81bf106406f80ed01b901b6bc3806c81bf18fc083807302920444bc38d432bf2037ca0887571719037e0a481111a8601ccbf297872a6600f49f1801b1a86041c2b0835f0cae059c06f414986060524088810701da158418281211396504432f801b0b7e0504a9282688293041c16e824d282215840768107022200f416e824d02a6193c00d93e31502050600281ed11ba129425681511ffd04462b086590eae198a083c5610dfe158432f85bf0449037e002844b020e037a076c56101da658a083c453050503ce10c852e81db1d2c2b081790a5902b604d80550b71010632280ad0c4e0102056c0890e3e1442044c08900e6010430e86cd0a6a28e400980ac811301cc0768041007a1c5c3b081ab0c3a188c3148617142e07040ce81a30112112c10640ed808203b408381f10c4e03cc26e8024820f03b40fa81f1008200f43b081c100ce03ce0d1819481db010431480ed0d5a1c5c3cf80b481db01cc02086290c3a188c30b86cd0ed61d64405881301ba1ad44b340ab82e607dc05582970b0902ae0fb817301560a6c7308f5a81cf174472340bd80ce066a056c20f02910256268801a811b025400d405380ce044200dc01b011a014c05e8bf680a7014c6a18107011a02b40f280e71816227c5f640e7837e532c02940bd8386014a056c0531a86041c04680f280a7014c64d808d00a62ebc0df80ad06be039a046c053037e5784083808d193602f40f38186817b06fcaf0810700a6023464c801b19060fd43e880bd2ead02360df95e1020e014c00d9911127e02346f58de902823bd411c408d837e6444af0800f020e014c076816501723bd4118808d1c4a09047094165837e03b449f99112bc2041c0f38b79046e2d4a076d4f5080e06fc49f99112bc2003c0838e691c62389c3028dbe80a705940df988b03b600c200dc01b02fe0644029835f3116283c01881db04a1014e02989e901cd014e029801b0cae5e1c01e8c0b181a208416f401b81da041c029801b049103b6083805302fe03b2029c17f046610ec6a180531c6508ce6a194f502fe070c607801b1815070e6a180e6837f05fc0df8191020d06fe0bf8a9d02fe2a5c0ef8c9d000e1f2c11e4191af0e303c0eb8d431939061e58689d7030e32520bfc17f038628540df417f838606fc083817f0321070e40b8562837f1fbc1e4810702fe20a45488e311bd207942d78c0b030e07ec712419183be070c64c417f820e079c0bf85af16f505fe08381df02fe090c25780b902be602c118808d1b0a17b470a417f820e077c0f289a914de2ebc0bf8c0717b63032079c1e5181903b60ef8c9c80a7006c029810701da079c2d78b7c81db006c029810703ce2dea073c1e5020d006e09d819102ca003c0838c9b011a5f443a08c7500363194bde85cf01e6091a00dc1e7161a104404681a30bc607945d78187048a325407380ed0f121efc00d939282cb077c08340538466003c0df816504aa041c0078233037e059402982438486326a0dfc1070466003c1188253037e023471a80b919a6534c70a85e30bda60ec6ba8a29120205fc47c8d6d1afd09560298c9c84a7003c0298251815a326a119c107046609260ef8c98848b159448d852f0932184c54c42339c66041c0e1c1e703ca334c5bc8c0b1b7a02e42578b590f52384c6c1993b0461041e0e18107192d070e1198de7027608cc6f381c319a636ea0e1ce2f082a38b471781c3048a38aa0e1ce2b0466379c7168107192e646cc8894f51b76228c71184070385041e0838e2a846738b41198c9724fe38aa119ce2d046636ec44f8e2a846708cca658e2e846738ac546823316ee094464b817f04910946c698e2a846738ac119825103b6325a128d9110493388cb078384846707846044107a4fe38b2056cc99011b20840568233192e18cc2f18249192a1e240468c75072e1e9cc038fcb126e14d456f86e1020d023611980ad192e092464a87890bc620840468c830c9a35c44a7853515be23ac083c107192102361248797046602b464b8c95048632740d1848d0082023456f8c90849308cc0568c97049207945d7424993ae) (ReplayFast.packedGroup 6 0x14eab19433000e06749358138809f1d8c09487630eba0c1409081b51f1202e4003938b2ac6190c04e85c30ba21332025c303005e0484a19819d000e00fc09c402f87f6000a016c22f060500ae61384090a3900960e28fb4800700ac0128003005a000401787690ed605cc04180670ae6006c2558039824a0a64070402f805600b40128003000a1d9c04180a700cd00b6001802c8057000c015802d8ec61d74002402b8006280c002802b004a00b42bc8573002e0b7400d8071049601bc075804b02aa031401c8112805b000c50180050eb21dac000802b004a019c017809900a6080403b806b01e21084312402b847e082a012c025036e06bc1044025804a1d7401280030ec60012012c003004a1d9c3b58004804b02ec000829901b201a40338025049e51ec16e402580d2019c0018005004a15e416e4025800201a403380bb053203649e682290059000e012800100f60b74114802b000602ec14c80d9047e00b6125806d00f1000e012807d009e00ac03d82dd0452005c01280a10e0e022400180df014e025c408802d0be615cc26a85e90ed900b6016800d008e056413e40a185a602ba027c07b009d00ae012802b00fb28e406e402b80ce01ec16e8229002e009400080730e0e00ac041876b0eae058403e8299012e028a03ec0e302360362015c229047e092c127802b00f9025e00b80770ece1dac3ab802b026602fc25680970036561c172407d8096081203dc07b00ce0c144e5808900e6009406e80830ece028403e80ab0055028618289cb004a01cc06e8707029e004c10d8aba80f7009403d407d8cb628bca03407b860a272c06e8073036501860238006809f046400b402580e61d8c3b080890eba26cc0129001009e55940e094ef00cd00963b1875d0ec2009403983c700ce080403b80d500ea01a4256811b0036005c1fb85ef060a039c26a405d8ad2006a015c76b00560182012c02500360174033820100d212b403a405da8f60182017c067040201a411a806a804b1274002802502160c0c182947b1396019c10080e500d200bc0354025804a0172016d3e32b4a53fc016404fae4a0034510404b8096013c030c177002d017600b806700d2047c03a404f809601b4033805d071601cc29a876b0ec61d64100806900d60004078804f0d7a1a4403d830104ba02643128b99122601f49fc96e106ae0d5403089cf0311026624e80bd01124f8a03dc0010d221af4033806905ba01ec0f191eb072e4ea203dc067053e06945168076809701b4033805d06060c14025876b0ec615dc041801b139602f2025c3050606042c036806700ba00144e5802b040201a4035807501ca12b4017c697005e1f72015c305060600144e5810b00e61d5c3b080dd02c205cc0a78013005609a400380d30ce2011c4d7402b8002012c348807b038e12b40f4802b0fb901b602e838b00e601b42bc8303060a51ec00289cb0ec25e1c31f94fb01ba16f42e580d680db01b40764097822a046c048407b813203e40508c3f00f501b6036805d0ed6001401e838b093a4f8c12e9787179101b600b80df007a01741c580732f0e18fc6a18cc9020a006c04b93e304ba0f24066800300da207403d40cd807a0f1c800409780e6041400b805d000a066c07587630eb2000407a80cd00de0e1c04b84ab022d03360668aa700f50176039875d0ed21d4c3b3805d0002037ca3d80a7013203e405086f11a42034403d40a78eba1d9ca3d80030ed2354401e8073014e0c0412786eb005a006cac8801700de037cbc38d43070e041407f84a7022d029ea77806c80bb1d7400087670ed2019c03a806900d6013c0848303060a01dc04189cb00ba029a084c76700ce1da403a811f002d03ee032879681af61549a5408b83ce07845e3404d809a075c0f280d702f50136045870d009a3052045c08b185903d607c80fb095603d2075c099021212ac097400589a2001400d408b83be05ea026c1df176100c62bb801a804b17cc3324017802e05c402680310fc9005e026801702ea0094095811102ea0094bc3808b009a005c5ad8b9f135603ac57c411182ea009408897870116013400b812d162a2d6c4ad8b9e825b05d4012804d002e04ae0cb81df16350096012812b009a005c93f812d02a22c2a096c08b009a005c93f993f161104ae012804d2f0e054a088d787153d03de156850e81170094096808b002e49fc02685af163501360a4804d002e296407b81e50b5e05d408880b917110446c888af902be0d4c01283972c32223c66a813d2f76006a07bc04d002e03dc20a8111322205d46a98024822326ac57c40f79a862e7a026c19d002e013407b94cb02fe195c0f288230b5e05d45b7969d15f220a40fd40f781ee04ac0ba40f7802e5e1c5ad85af02922d82026c01719a601340f285af02ea228c5b0404d99a6044200bc017163201340d44017802e26240b28187169e05245d29787173a02e45c385ed1722551cab180f70f7e001a0c3cb49002f350c00b416582ca05d4bc38b9d0352644457c85d916da05245d28385004905fe096802482cb05c401880168293022c012412d80622e7493f8b15033a334ca65843d16d22e7c398977507ea52344ac8af911f264442d88174811700c409694cb0116054a096c03102a2052403394af061e019403988890bc62be40968b6d0c0a2d7a096c0730f2e)))) (q (q (ReplayFast.packedGroup 6 0x8e04f8079017a008c7ee401b80f202d47ee801b00470a6c7af401b800e00dc7db829f00361ac42ce80348037006c435945d006e3edc14f8f5f016a3f747eb84750b0e008c01ad3a50141008e00d80b5004621b441a8fdd0d4a3f6c04793c70eb23f7a00dc0371f6e0a7c7c98f5f006a02d47ee869b00f20d145b38f830452028445c827100363f7c37880531fae008c389892112464ecc4248475018e161c05293a51ee219bc35294030101014e358859d2749006eb008229006e3edc7418e81010e1d64040808f32b20dec0608b05003500de05a825f01ba02d40298fd7004600da029c05300f24e047c1832f30063f1a029d80309da00dc7eb80790d6607c412f8fc7077e0cbc0588f830b3a586c0d1867b026900de05a8fdd00f20a447af80a9006e269c9e484751086161c9ec946900a609b205ac0b5055a027c05ec2ad05d61d8c02740b7852a3d7a05ad6690141023e7ec8fdb1fae129404a4045808a0252043c6c30e063e4c03c8347014202dc7f04053877e3f1a028c3471f2501160298050804f06740e780bd0162021c05a934d02d205ac09894f5011e03f40d88193008a5804b60802706020ed205ec08703ea350c00780b5269a05a40b581310ba20ee4c6d808f01fa03140a1892b008a02f4b1180c98ed604fa062c0fd31f9021e6a1800f010e02d49a6801126e223bc02281ac810f4d340b5819d028e24ac04380b0816b067405a81ce810f021c0b140b580e64d340b4813129ea067405a801c817f06b40e040b5815a003409c4087816a021a05ed3b1017902d668e83bd077648b2031c137019245841a291d880b3228c058405799a602c2015c0b50c7e350c02d83c90cba32cc23e802a808f011c0cf404d8042249c02c4033809a00cc04a401b80c6015c00d40bd8dda14aa043c0870161016e31f882700ce016a058c0b10177078400e40438086025a058c0bb01725e1c05840bb97fe02e40588d43164d02e60f3801c8163380c00e80bb1c0a02c46d780b9001e0ff493f878b19124edcc8894b7105e37f2058c0b1299602e600e80b9017707845fd40b982b63224c888dfd29ea101c7038e03166e3812058c15b191102be3e9899c8137042c04d40ad8216040a055c10b0d45029e08581048063042c16e40178062005a051c41d134102866f98078813f080c001409d801e32ea04dc49d0135026624e8482812f1274242401b89aa006a048c55d003501f6260801a80f7130c00d4077896a006a034c4bf0035018e24a801a807f003c13b4001801e000400b803f02ee1dac034811900ed00fe0008017060201cc003800f007e01ec07480d500ee0474087807500c61d8c3ac8055308e048c00881cd0f7e05f40c184c301623cec10a815d1b1901ee180807300021dac3ab807b00fa06b203dc76b02f21d846978757000e00fc1808073000207c404b8091002e033c082807a812f561c0564091800e00fca05866f2de64fdc10d81790caa067455d86df29ea072c41484410886027c0aa8ce480fb001c01f821b02f201f432a819d15761b7c06d81450ea101f600b80f30426033c03dc091023a03fa036c64302cd012e025900c80d710dc76c823b1099019e2b9801a80b342547fd910480a73ef425284ad1f750146929924d094e3efa027c07301121c1c286404d80060144268801b1f7a0a241c6404ba64e12ac98b4039a66a4054255931c8067000c0198039094e471c144924c8073218400140339666000a016c127006500ae06f88271cbd008616a802a803f33e4abf8d04803b000400b4013876224fc1db40098bee006a000c305060600243b087670ed6004c00081ad143e012a000c001060601cc1828802800300243b5807306061d843b38013003a04840b9818f0bf600b40d9801f000200e402684a50826006a00fc3fb060500760b9818f0006134400d84ad094a014a009c0090ec201cc18183051396022406e814f0e0e007413486710e0a004c0038abb0941007618180090ec20c144e5801f003a11440dd401f80121dac03983030ec20c144e580dd029e022401680030002010c3838013043606cc55d804d0826121200ec0090ec20c0c18289cb01ba053c044876b005a01cc0108813003a19c4358828104fe00341ec81d9003e166c24284130252041c799836d02dd00764e5814f01ba008440986170c2a1c1c4d78abb001a011c13e828107b2588c0ec401584420dac1ba801e801300b40398303060a002400a844b005601cc02c874f0eba1d8c106850b009d00561818305002a007410580dc80a73d9414d8ffe803b00540398303001251ec182880303b90056004947b1526014c37e83030ec601cc51080670e421aac529801d002a09a418282a70eba0024a3d802d027e273c1f0831f00d6104c0948007170208440f5822d1c1631b2035c6fd0e4201ac32181a680d74e64ab8822680cf1914044951c80a70c141b3830328f6002454981d0809f272c51281ff01290026a3d807306060c1402789fb07f60022027c44307620fec10240098006019c0048a350381012e2688141003500b61818305000e281c016804f036a190c0038303060a03740fa80ef04d21f2c66986812c460ed40fc402d800e02e401687cb0095013e0278f89060a01cc9c5816b043e174cab1821b000e350c18180530ed61da45518759100e281c04180ab1a19) (q (ReplayFast.packedGroup 5 0x96012803380065e1c6a180df0cae003c5d9803b18210036bc38d4301be195c007800d006602ec5d9803b80fe307a019c003001a350c06f801d03b6327a006c0032f0e350c00e800d002a0f2403397871a86007405d8bb9177a209c5dd849f1ac900960ea801c801f005400797871a8602ec3938bb8802b076c00e40058f160ff49f68829040d000e0208073003a00c4001804f000a0934001804f007a003c05f4005800a007401e800f011200c400a8003012a00cc0228141047e1d3c3b0804b004a405c2a482bb2b69001600e803d001e0224018801500060014200804f007600cc0228095047e05043a787610096009480b85490576367a002c089002a000c002803b803a00c4042803a803306740138018802b00f400780030eba1d9c00a8041009e0402020c0030082087200ac003003a093c0188014808f04ec0584039837202c2016d499016100a6c8d80b08047570c0584021a8f202c200bc1a30161002e21980b08007000c005871f02ad000e3b1803d0ed6003c041803d001e022402e87690ed61d8c016800300720a6c8558f6b0956426200ac04901ed002e0108067001500360f087468017008c00b800b0602022cc88856c8017002c0118017060215b2005c02100fa012400586730d62003400a800f019100560319863004e10cc9a1400d8042002c35886710ec601cc0118017001e01ec024800d041e0c043b598fd002a0f6401394f5076e07ba00ac00f027d00360ce866f06021d643b5804d042e0034111801500bd00360069057216640bc163890e801b2ac4b5d922280170084048805d0ec601cc0118017001e01f403d8049280e002c00680290eb20c043b580ad008e0134a5d886d11ee3ad402886970db61aec99d40518d221b6c31286b90446488a026d0cd1f4604348284023809a003c010807d00ee01ec034804900e61dac1148022809b003c010807d00f601243b5806a806f076c5db402387be3a6c0118f4b0c063a3a00bc021002d008e0b6985e80430074010876300e6008c01b8049009a037201bc02300e61d8c010804901ba01443218052804700840368061012d008601b85070a0a1da4039875906021dac01080d30c52068c0ce8926804301244f684ed001e034c06e8629034606740d0802300420a1405581cb261e4ab48e1909526161bbc56e40538ce206641424051858a06f404c4047a156445c0869012806f18fcbc38037008d013604b8099001a3002023c047000d00de3b5967c806b10ec0584023814e013200dc023006a3d7c1568fdd053e3edc379801b1fc201e43f180a9075e01247eb403580363f840288078804701e401180b71f25) (ReplayFast.packedGroup 4 0x34007801d00161e1c00983c11caa36646e880931cce008444f8e648027000cab1814b002205145f4896f027a032c006800f0f1a004c6e38d8d0f4e35b40519877126a01642ff942328423932009c78d0bba0034007801d2c26587c2da87a711c64f046e7400b80060e2c09e94f5080e6444006800f0762004c01483f108ca117c7268e67115218d42ee95428003000c09e94f532220034007801d011a00c400083fd07e239947258e6f0742002c02c96032c25001600e81e700460074002877f2fe6076c00685a6800b008c001800d000a005465e8c7b1946003c66283fd00e631ac20893930bba005a002c01d03b601cc0068c6b01f6000c0068ca3001e00146608cc50c720ff465e83a101860eb4016809d283a102c59f40058006003400780051989005e032803e800b000c3f7800d197a0e8465183fd0c725eac002880d0f92408c207803f0bae005c01c814d071d008e00e800d017200da006c003001e007432b8d432f0e003401280bb07922f2c02d88270a7e01d4019802307ea00ac61840338006009400e800f2f0e00346a1865701760f245e5805b0a7e209c06f80a70392443a015c00f2f0e350c32b80bb177601fc1154025800600346a180df0cae003c00e8033004a327c1e4802b1966151403788271aa2403465580433009))) (q (ReplayFast.packedGroup 3 0x47f40028027000612cca328c22800700340008c2b17e21e9c8fe8005001e001c3218c2319ae24d40238002800f00640024003a8461fb4617400180060014006801d2ac664440008009000e04f40a58145030a060c009801112de0e84017801b00e20c046828cf919fe0e9c00f4001800a001cc889563001a00740a580130742002c0c080550002026c3cb98b501860fec18040138006558c0a58011028a2fa44b7813d29ea101cc88815f001a003c00e8e491cc639646ce80131bae532c01480af1ce1004e001800d1c9218d4007801d012639c4010842d0acd002e001955d0716558c0a58011028a2fa44b7991102be) (q (ReplayFast.packedGroup 1 0x30ac00294cb00ae11946174003801a0004616800d000247f4002800f0006001c01a88290165001e00680011856227c5f84003801a00046158bf10f4e) (ReplayFast.packedGroup 0 0xbb003a079c001800d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38826 : (runProg 6 (evenMask 217) (s38826,get4 s38826 0) p38826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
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
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h32 h70 h78 h88 h90 h96 h120 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s38826 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3250,Z6867,(R u1 Z3 1)⟩,⟨(R Z931 u90 90),(R Z4304 u124 124),Z7529,(R Z931 u90 90)⟩,⟨(R u26 Z1537 26),Z5011,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u45 Z2301 45),(R Z5741 u126 126),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z172,Z3525,(R Z7000 u70 70),Z172⟩,⟨Z1091,Z4589,Z7704,Z1091⟩,⟨Z1776,Z5257,Z1776,Z1776⟩,⟨(R u113 Z2515 113),Z5990,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z348,Z3760,Z7146,Z348⟩,⟨(R u120 (R u88 Z1240 88) 120),Z4750,Z7795,(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1970,(R Z5400 u124 124),Z1970,Z1970⟩,⟨(R u113 Z2719 113),Z6448,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z605,(R Z4037 u124 124),Z7414,Z605⟩,⟨Z1408,Z4877,Z1408,Z1408⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5554,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2947,Z6753,Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u32 Z3277 32),(R Z6892 u70 70),(R u65 Z30 65)⟩,⟨Z984,Z4368,Z7563,Z984⟩,⟨Z1585,Z5041,Z1585,Z1585⟩,⟨(R u109 Z2323 109),Z5801,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z193,Z3596,(R Z7025 u70 70),Z193⟩,⟨(R u88 Z1123 88),Z4630,Z7736,(R u88 Z1123 88)⟩,⟨Z1841,Z5286,Z1841,Z1841⟩,⟨(R u49 Z2532 49),(R Z6066 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3813,Z7192,(R u88 Z385 88)⟩,⟨(R Z1305 u90 90),Z4790,Z7832,(R Z1305 u90 90)⟩,⟨Z2021,(R Z5428 u124 124),Z2021,Z2021⟩,⟨(R Z2785 u126 126),Z6561,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4074,Z7447,(R u109 (R u78 Z653 78) 109)⟩,⟨(R u32 (R u26 Z1426 26) 32),(R (R Z4901 u124 124) u126 126),(R u32 (R u26 Z1426 26) 32),(R u32 (R u26 Z1426 26) 32)⟩,⟨Z2203,Z5580,Z2203,Z2203⟩,⟨(R u43 Z3002 43),Z6791,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3359,(R Z6937 u70 70),(R u65 Z64 65)⟩,⟨Z1017,(R Z4416 u126 126),Z7601,Z1017⟩,⟨Z1617,Z5202,Z1617,Z1617⟩,⟨(R u109 Z2360 109),Z5823,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z269 u14 14),Z3653,Z7073,(R Z269 u14 14)⟩,⟨Z1164,Z4676,Z7759,Z1164⟩,⟨Z1875,Z5306,Z1875,Z1875⟩,⟨(R u49 Z2591 49),Z6218,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u26 Z475 26),Z3864,Z7247,(R u26 Z475 26)⟩,⟨(R u26 Z1322 26),Z4812,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2058,Z5474,Z2058,Z2058⟩,⟨(R u120 Z2821 120),Z6646,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4116 u126 126),Z7466,(R u16 Z732 16)⟩,⟨Z1472,Z4940,Z1472,Z1472⟩,⟨(R u107 Z2229 107),Z5679,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3074,Z6815,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3462,(R Z6966 u70 70),(R u65 Z127 65)⟩,⟨Z1044,Z4512,Z7627,Z1044⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5223,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2484 u80 80),(R Z5852 u126 126),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z325,Z3696,Z7104,Z325⟩,⟨(R u88 Z1184 88),(R Z4728 u124 124),Z7778,(R u88 Z1184 88)⟩,⟨(R u109 Z1924 109),Z5356,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2654 u56 56),Z6348,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u107 Z547 107),Z3974,Z7285,(R u107 Z547 107)⟩,⟨Z1385,Z4848,Z1385,Z1385⟩,⟨(R u120 Z2083 120),(R Z5496 u124 124),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 (R u88 Z2881 88) 120),(R Z6722 u70 70),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R u32 (R u16 Z794 16) 32),Z4232,Z7485,(R u32 (R u16 Z794 16) 32)⟩,⟨Z1510,(R Z4964 u126 126),Z1510,Z1510⟩,⟨(R u43 Z2247 43),Z5717,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3169,Z6846,Z3169,Z3169⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3260,Z6871,(R u1 Z18 1)⟩,⟨Z936,Z4334,Z7534,Z936⟩,⟨(R u32 Z1573 32),Z5024,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u45 Z2310 45),(R (R Z5750 u124 124) u126 126),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z177,Z3563,(R Z7004 u70 70),Z177⟩,⟨Z1100,Z4596,Z7716,Z1100⟩,⟨Z1781,Z5263,Z1781,Z1781⟩,⟨(R u113 Z2519 113),Z6008,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z352,Z3764,Z7158,Z352⟩,⟨Z1254,Z4772,Z7803,Z1254⟩,⟨Z1986,(R Z5409 u124 124),Z1986,Z1986⟩,⟨Z2731,Z6506,Z2731,Z2731⟩⟩,⟨⟨(R Z612 u80 80),(R Z4042 u126 126),Z7419,(R Z612 u80 80)⟩,⟨Z1412,Z4882,Z1412,Z1412⟩,⟨Z2175,Z5559,Z2175,Z2175⟩,⟨Z2958,Z6762,Z2958,Z2958⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z3313 u96 96) u124 124) u126 126),(R Z6897 u70 70),Z35⟩,⟨Z989,Z4386,Z7584,Z989⟩,⟨Z1590,Z5046,Z1590,Z1590⟩,⟨(R u109 Z2327 109),Z5806,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3615,(R Z7029 u70 70),(R u1 Z200 1)⟩,⟨Z1130,Z4646,Z7740,Z1130⟩,⟨Z1852,Z5291,Z1852,Z1852⟩,⟨(R u113 Z2552 113),(R Z6082 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3820,Z7200,(R (R Z401 u70 70) u80 80)⟩,⟨(R u26 Z1310 26),Z4794,Z7839,(R u26 Z1310 26)⟩,⟨Z2038,Z5447,Z2038,Z2038⟩,⟨Z2807,Z6574,Z2807,Z2807⟩⟩,⟨⟨(R u109 Z660 109),Z4086,Z7451,(R u109 Z660 109)⟩,⟨(R u32 Z1431 32),Z4922,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u43 Z2210 43),Z5654,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u43 Z3018 43),Z6797,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3378,(R Z6941 u70 70),(R u65 Z71 65)⟩,⟨(R u88 Z1022 88),Z4478,Z7611,(R u88 Z1022 88)⟩,⟨(R Z1621 u96 96),Z5207,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5829 u124 124),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z273 u14 14),Z3671,Z7079,(R Z273 u14 14)⟩,⟨Z1168,(R Z4688 u126 126),Z7763,Z1168⟩,⟨Z1879,Z5315,Z1879,Z1879⟩,⟨(R u113 Z2613 113),Z6308,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3874,Z7251,(R u78 Z492 78)⟩,⟨(R u26 Z1326 26),Z4820,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2067,(R Z5479 u126 126),Z2067,Z2067⟩,⟨Z2839,Z6670,Z2839,Z2839⟩⟩,⟨⟨Z767,Z4196,Z7473,Z767⟩,⟨Z1490,(R Z4949 u124 124),Z1490,Z1490⟩,⟨(R u107 Z2234 107),(R Z5684 u124 124),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3078,Z6830,Z3078,Z3078⟩⟩⟩,⟨⟨⟨Z141,Z3491,(R Z6970 u70 70),Z141⟩,⟨Z1064,Z4526,Z7632,Z1064⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5229,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2495 49),(R (R Z5860 u124 124) u126 126),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z331,Z3712,Z7128,Z331⟩,⟨Z1188,Z4735,Z7782,Z1188⟩,⟨(R u109 Z1936 109),Z5368,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u120 Z2667 120),Z6398,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u107 Z556 107),Z3983,Z7292,(R u107 Z556 107)⟩,⟨Z1390,Z4854,Z1390,Z1390⟩,⟨(R u120 Z2087 120),(R Z5501 u126 126),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u120 (R u88 Z2885 88) 120),(R Z6729 u70 70),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R u16 (R Z799 u14 14) 16),Z4236,Z7491,(R u16 (R Z799 u14 14) 16)⟩,⟨Z1516,Z4974,Z1516,Z1516⟩,⟨(R u43 Z2251 43),(R Z5722 u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3181,Z6850,Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3264,Z6876,(R u65 Z22 65)⟩,⟨Z959,Z4348,Z7538,Z959⟩,⟨(R u32 Z1577 32),Z5029,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u109 Z2314 109),Z5791,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z185,Z3570,(R Z7008 u70 70),Z185⟩,⟨Z1104,(R Z4610 u124 124),Z7725,Z1104⟩,⟨(R u107 Z1815 107),Z5277,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2523 49),Z6028,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z357,Z3773,Z7163,Z357⟩,⟨Z1280,Z4777,Z7817,Z1280⟩,⟨(R Z1993 u70 70),(R Z5416 u124 124),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2756 u56 56),Z6528,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z616 u80 80),Z4047,Z7434,(R Z616 u80 80)⟩,⟨(R u26 Z1417 26),(R Z4887 u126 126),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨Z2179,Z5567,Z2179,Z2179⟩,⟨(R u26 Z2965 26),Z6782,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3322,(R Z6906 u70 70),(R u1 Z39 1)⟩,⟨Z997,Z4398,Z7590,Z997⟩,⟨Z1609,(R (R Z5054 u124 124) u126 126),Z1609,Z1609⟩,⟨(R u45 Z2331 45),(R (R Z5814 u124 124) u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3619,(R Z7033 u70 70),(R u65 Z232 65)⟩,⟨Z1139,Z4654,Z7749,Z1139⟩,⟨Z1859,(R Z5296 u126 126),Z1859,Z1859⟩,⟨(R u113 Z2556 113),(R Z6098 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3830,Z7210,(R u65 Z434 65)⟩,⟨(R u26 Z1314 26),Z4799,Z7843,(R u26 Z1314 26)⟩,⟨Z2047,Z5453,Z2047,Z2047⟩,⟨(R Z2811 u56 56),Z6594,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u78 Z716 78),Z4094,Z7455,(R u78 Z716 78)⟩,⟨(R (R (R Z1461 u90 90) u96 96) u124 124),Z4929,(R (R (R Z1461 u90 90) u96 96) u124 124),(R (R (R Z1461 u90 90) u96 96) u124 124)⟩,⟨(R u43 Z2214 43),(R Z5661 u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3044 107),Z6803,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3388,(R Z6945 u70 70),(R u1 Z100 1)⟩,⟨Z1029,Z4488,Z7617,Z1029⟩,⟨(R u32 (R u16 Z1628 16) 32),Z5213,(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5836 u124 124),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z309,Z3680,Z7090,Z309⟩,⟨(R u88 Z1176 88),(R Z4700 u124 124),Z7768,(R u88 Z1176 88)⟩,⟨Z1886,Z5320,Z1886,Z1886⟩,⟨Z2626,Z6316,Z2626,Z2626⟩⟩,⟨⟨(R u78 Z503 78),Z3879,Z7260,(R u78 Z503 78)⟩,⟨(R u26 Z1333 26),Z4838,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R Z2075 u56 56),(R Z5485 u124 124),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u120 Z2871 120),Z6698,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z775 u80 80),Z4208,Z7477,(R Z775 u80 80)⟩,⟨Z1497,Z4954,Z1497,Z1497⟩,⟨(R u107 Z2239 107),Z5693,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3115 45),Z6838,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨Z160,Z3500,(R Z6992 u70 70),Z160⟩,⟨Z1070,Z4534,Z7691,Z1070⟩,⟨Z1754,Z5234,Z1754,Z1754⟩,⟨(R u113 Z2507 113),(R Z5867 u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z335,Z3719,Z7135,Z335⟩,⟨Z1193,Z4740,Z7786,Z1193⟩,⟨Z1953,Z5385,Z1953,Z1953⟩,⟨(R u49 Z2682 49),Z6418,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z565,Z4003,Z7405,Z565⟩,⟨Z1394,Z4868,Z1394,Z1394⟩,⟨(R u120 Z2091 120),(R Z5508 u126 126),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u49 Z2902 49),Z6738,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4248 u126 126),Z7513,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 (R u26 Z1520 26) 32),Z4997,(R u32 (R u26 Z1520 26) 32),(R u32 (R u26 Z1520 26) 32)⟩,⟨(R u107 Z2272 107),Z5727,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3220,Z6854,Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3270,Z6883,(R u65 Z26 65)⟩,⟨Z970,(R Z4360 u124 124),Z7556,Z970⟩,⟨(R u32 Z1581 32),(R Z5034 u126 126),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u109 Z2319 109),Z5796,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z189,Z3579,(R Z7021 u70 70),Z189⟩,⟨Z1114,Z4620,Z7732,Z1114⟩,⟨(R u107 Z1828 107),(R Z5282 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),(R Z6046 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3799,Z7169,(R u16 Z364 16)⟩,⟨Z1299,(R Z4782 u126 126),Z7826,Z1299⟩,⟨Z2006,Z5423,Z2006,Z2006⟩,⟨(R u120 Z2764 120),Z6542,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u45 Z638 45),Z4062,Z7443,(R u45 Z638 45)⟩,⟨Z1422,Z4893,Z1422,Z1422⟩,⟨Z2198,Z5572,Z2198,Z2198⟩,⟨(R (R Z2996 u90 90) u124 124),Z6787,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3351,(R Z6932 u70 70),(R u1 Z43 1)⟩,⟨Z1004,Z4403,Z7596,Z1004⟩,⟨Z1613,Z5194,Z1613,Z1613⟩,⟨(R u45 Z2337 45),Z5818,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z244 u70 70),Z3635,Z7047,(R Z244 u70 70)⟩,⟨Z1160,(R Z4666 u126 126),Z7754,Z1160⟩,⟨Z1867,(R Z5301 u126 126),Z1867,Z1867⟩,⟨Z2575,Z6182,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z449 65),Z3860,Z7239,(R u65 Z449 65)⟩,⟨(R u26 Z1318 26),Z4805,Z7848,(R u26 Z1318 26)⟩,⟨Z2051,(R Z5461 u124 124),Z2051,Z2051⟩,⟨(R u120 Z2817 120),Z6600,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z4104,Z7459,(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1466,(R Z4934 u124 124),Z1466,Z1466⟩,⟨(R u43 Z2225 43),Z5674,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3065,Z6809,Z3065,Z3065⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3437,(R Z6961 u70 70),(R u65 Z117 65)⟩,⟨(R u88 Z1033 88),Z4496,Z7622,(R u88 Z1033 88)⟩,⟨(R u32 (R u16 Z1637 16) 32),Z5217,(R u32 (R u16 Z1637 16) 32),(R u32 (R u16 Z1637 16) 32)⟩,⟨(R u16 Z2455 16),(R Z5844 u124 124),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z320,Z3689,Z7098,Z320⟩,⟨(R u88 Z1180 88),Z4708,Z7774,(R u88 Z1180 88)⟩,⟨Z1890,(R Z5325 u126 126),Z1890,Z1890⟩,⟨(R Z2650 u56 56),Z6336,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u43 Z522 43),Z3883,Z7271,(R u43 Z522 43)⟩,⟨Z1371,Z4843,Z1371,Z1371⟩,⟨Z2079,Z5489,Z2079,Z2079⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6712,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R u16 Z784 16),Z4220,Z7481,(R u16 Z784 16)⟩,⟨Z1503,Z4959,Z1503,Z1503⟩,⟨(R u43 Z2243 43),(R Z5700 u126 126),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3147 109),Z6842,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z164,Z3517,(R Z6996 u70 70),Z164⟩,⟨Z1083,(R Z4546 u126 126),Z7697,Z1083⟩,⟨Z1769,Z5252,Z1769,Z1769⟩,⟨(R u113 Z2511 113),Z5962,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z343,Z3739,Z7140,Z343⟩,⟨(R u88 Z1233 88),Z4745,Z7790,(R u88 Z1233 88)⟩,⟨Z1962,Z5392,Z1962,Z1962⟩,⟨(R u113 Z2712 113),Z6434,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u16 Z582 16),Z4020,Z7409,(R u16 Z582 16)⟩,⟨Z1400,(R Z4873 u124 124),Z1400,Z1400⟩,⟨(R u120 Z2095 120),Z5537,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u113 Z2934 113),Z6745,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z883,Z4256,Z7521,Z883⟩,⟨(R u26 Z1526 26),Z5006,(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u45 Z2297 45),Z5733,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3236,Z6858,Z3236,Z3236⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3252,Z6868,(R u1 Z4 1)⟩,⟨Z932,Z4322,Z7530,Z932⟩,⟨(R u78 Z1553 78),Z5021,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2306 45),(R Z5744 u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z174,Z3531,(R Z7001 u70 70),Z174⟩,⟨Z1093,Z4590,Z7706,Z1093⟩,⟨Z1778,Z5259,Z1778,Z1778⟩,⟨(R u113 Z2516 113),Z5992,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z349,Z3761,Z7148,Z349⟩,⟨(R u120 (R u88 Z1243 88) 120),Z4768,Z7796,(R u120 (R u88 Z1243 88) 120)⟩,⟨Z1975,Z5402,Z1975,Z1975⟩,⟨(R u113 Z2720 113),Z6494,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z606,(R Z4038 u124 124),Z7415,Z606⟩,⟨Z1409,Z4878,Z1409,Z1409⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5556 u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2949,Z6754,Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z3280 32),(R Z6893 u70 70),(R u65 Z31 65)⟩,⟨Z985,Z4376,Z7565,Z985⟩,⟨Z1586,Z5042,Z1586,Z1586⟩,⟨(R u109 Z2324 109),Z5802,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z194,Z3609,(R Z7026 u70 70),Z194⟩,⟨(R u88 Z1125 88),Z4632,Z7737,(R u88 Z1125 88)⟩,⟨Z1847,Z5287,Z1847,Z1847⟩,⟨(R u113 Z2549 113),(R Z6068 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z386,Z3816,Z7193,Z386⟩,⟨Z1306,Z4791,Z7833,Z1306⟩,⟨Z2022,(R Z5429 u126 126),Z2022,Z2022⟩,⟨Z2787,Z6562,Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4076,Z7448,(R u109 (R u78 Z654 78) 109)⟩,⟨(R u26 Z1428 26),(R Z4902 u124 124),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2204,(R (R Z5584 u124 124) u126 126),Z2204,Z2204⟩,⟨(R u43 Z3005 43),Z6792,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3372,(R Z6938 u70 70),(R u65 Z65 65)⟩,⟨Z1018,Z4420,Z7602,Z1018⟩,⟨Z1618,Z5203,Z1618,Z1618⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5825 u124 124),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z270,Z3654,Z7076,Z270⟩,⟨Z1165,(R Z4682 u124 124),Z7760,Z1165⟩,⟨Z1876,(R (R Z5310 u124 124) u126 126),Z1876,Z1876⟩,⟨(R u113 Z2602 113),Z6232,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u26 Z479 26),Z3866,Z7248,(R u26 Z479 26)⟩,⟨(R u26 Z1323 26),Z4814,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2060,Z5475,Z2060,Z2060⟩,⟨(R u120 Z2822 120),Z6650,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z750,Z4118,Z7467,Z750⟩,⟨Z1473,Z4943,Z1473,Z1473⟩,⟨(R u107 Z2230 107),Z5680,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3075,Z6816,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3471,(R Z6967 u70 70),(R u65 Z128 65)⟩,⟨Z1045,Z4518,Z7628,Z1045⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5224,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2485 u80 80),(R Z5854 u124 124),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z328,Z3707,Z7106,Z328⟩,⟨Z1185,(R Z4730 u126 126),Z7779,Z1185⟩,⟨(R u109 Z1925 109),Z5357,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2660 120),Z6350,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u107 Z548 107),Z3975,Z7286,(R u107 Z548 107)⟩,⟨Z1387,Z4850,Z1387,Z1387⟩,⟨Z2084,(R Z5497 u126 126),Z2084,Z2084⟩,⟨(R u120 (R u88 Z2882 88) 120),(R Z6723 u70 70),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R u16 Z795 16),Z4233,Z7486,(R u16 Z795 16)⟩,⟨Z1513,Z4965,Z1513,Z1513⟩,⟨(R u43 Z2248 43),Z5718,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3176,Z6847,Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3261,Z6872,(R u65 Z19 65)⟩,⟨Z941,Z4336,Z7535,Z941⟩,⟨(R u32 Z1574 32),(R Z5026 u124 124),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u45 Z2311 45),(R Z5751 u124 124),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z178,Z3564,(R Z7005 u70 70),Z178⟩,⟨Z1101,Z4600,Z7717,Z1101⟩,⟨Z1782,(R Z5265 u124 124),Z1782,Z1782⟩,⟨(R u113 Z2520 113),Z6010,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z353,Z3765,Z7160,Z353⟩,⟨(R u26 Z1255 26),Z4773,Z7811,(R u26 Z1255 26)⟩,⟨Z1990,(R Z5410 u126 126),Z1990,Z1990⟩,⟨Z2734,Z6514,Z2734,Z2734⟩⟩,⟨⟨(R Z613 u80 80),(R Z4043 u126 126),Z7420,(R Z613 u80 80)⟩,⟨Z1413,Z4883,Z1413,Z1413⟩,⟨Z2176,Z5560,Z2176,Z2176⟩,⟨(R u26 Z2959 26),Z6763,(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3318,(R Z6898 u70 70),(R u1 Z36 1)⟩,⟨Z991,Z4388,Z7586,Z991⟩,⟨Z1591,(R Z5048 u124 124),Z1591,Z1591⟩,⟨(R u109 Z2328 109),(R Z5808 u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3616,(R Z7030 u70 70),(R u1 Z206 1)⟩,⟨(R u88 Z1132 88),Z4648,Z7746,(R u88 Z1132 88)⟩,⟨Z1853,Z5292,Z1853,Z1853⟩,⟨(R u113 Z2553 113),(R Z6086 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z406,Z3821,Z7201,Z406⟩,⟨(R u26 Z1311 26),(R Z4796 u124 124),Z7840,(R u26 Z1311 26)⟩,⟨Z2043,Z5449,Z2043,Z2043⟩,⟨(R Z2808 u56 56),Z6582,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u109 Z663 109),Z4088,Z7452,(R u109 Z663 109)⟩,⟨(R u32 Z1432 32),Z4923,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u43 Z2211 43),Z5655,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u107 Z3037 107),Z6800,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z88,Z3380,(R Z6942 u70 70),Z88⟩,⟨(R u88 Z1026 88),Z4480,Z7612,(R u88 Z1026 88)⟩,⟨(R Z1622 u96 96),Z5208,(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5830 u126 126),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z300,Z3672,Z7080,Z300⟩,⟨(R Z1172 u24 24),Z4690,Z7764,(R Z1172 u24 24)⟩,⟨Z1882,Z5316,Z1882,Z1882⟩,⟨(R u113 Z2614 113),Z6310,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3875,Z7253,(R u78 Z496 78)⟩,⟨(R u26 Z1327 26),Z4821,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R Z2072 u56 56),Z5480,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u120 Z2868 120),Z6686,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z772 u80 80),Z4198,Z7474,(R Z772 u80 80)⟩,⟨Z1493,(R Z4950 u126 126),Z1493,Z1493⟩,⟨(R u107 Z2235 107),(R Z5685 u126 126),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3105,Z6833,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z147,Z3495,(R Z6982 u70 70),Z147⟩,⟨Z1065,Z4528,Z7688,Z1065⟩,⟨Z1731,Z5230,Z1731,Z1731⟩,⟨(R u49 Z2499 49),(R Z5861 u124 124),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z332,Z3713,Z7131,Z332⟩,⟨Z1190,Z4736,Z7783,Z1190⟩,⟨Z1939,Z5382,Z1939,Z1939⟩,⟨(R u120 Z2673 120),Z6406,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u107 Z557 107),Z3984,Z7398,(R u107 Z557 107)⟩,⟨Z1391,(R Z4856 u124 124),Z1391,Z1391⟩,⟨Z2088,Z5502,Z2088,Z2088⟩,⟨(R u120 (R u88 Z2886 88) 120),(R Z6730 u70 70),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4242 u124 124),Z7492,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1517,(R Z4976 u124 124),Z1517,Z1517⟩,⟨(R u43 Z2252 43),(R Z5723 u126 126),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3182,Z6851,Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3265,Z6877,(R u65 Z23 65)⟩,⟨Z960,Z4350,Z7551,Z960⟩,⟨(R u32 Z1578 32),Z5030,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u109 Z2315 109),(R Z5793 u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z186,Z3572,(R Z7012 u70 70),Z186⟩,⟨Z1105,(R Z4612 u124 124),Z7728,Z1105⟩,⟨(R u107 Z1818 107),Z5278,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2524 49),(R Z6034 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3793,Z7164,(R u16 Z358 16)⟩,⟨Z1292,Z4778,Z7819,Z1292⟩,⟨(R Z1994 u70 70),Z5419,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2757 u56 56),Z6530,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z617 u80 80),Z4048,Z7435,(R Z617 u80 80)⟩,⟨(R u32 Z1418 32),Z4889,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2195,(R Z5569 u124 124),Z2195,Z2195⟩,⟨(R (R Z2993 u124 124) u126 126),Z6783,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3325,(R Z6907 u70 70),(R u1 Z40 1)⟩,⟨Z998,Z4400,Z7592,Z998⟩,⟨Z1610,(R Z5055 u124 124),Z1610,Z1610⟩,⟨(R u45 Z2332 45),(R Z5815 u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3620,(R Z7035 u70 70),(R u65 Z233 65)⟩,⟨(R Z1146 u70 70),Z4656,Z7750,(R Z1146 u70 70)⟩,⟨Z1862,Z5297,Z1862,Z1862⟩,⟨(R u113 Z2557 113),(R Z6100 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3854,Z7217,(R u65 Z437 65)⟩,⟨(R u26 Z1315 26),Z4801,Z7844,(R u26 Z1315 26)⟩,⟨Z2048,Z5455,Z2048,Z2048⟩,⟨(R Z2812 u56 56),Z6597,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z4096,Z7456,(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R (R (R Z1462 u90 90) u96 96) u124 124),Z4930,(R (R (R Z1462 u90 90) u96 96) u124 124),(R (R (R Z1462 u90 90) u96 96) u124 124)⟩,⟨(R u43 Z2217 43),Z5662,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u107 Z3045 107),Z6804,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3390,(R Z6949 u70 70),(R u1 Z104 1)⟩,⟨Z1030,Z4490,Z7618,Z1030⟩,⟨(R u32 Z1629 32),Z5214,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5837 u126 126),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z310,Z3682,Z7093,Z310⟩,⟨(R u88 Z1177 88),(R Z4702 u126 126),Z7769,(R u88 Z1177 88)⟩,⟨Z1887,Z5321,Z1887,Z1887⟩,⟨Z2628,Z6322,Z2628,Z2628⟩⟩,⟨⟨(R Z509 u90 90),Z3880,Z7261,(R Z509 u90 90)⟩,⟨Z1360,Z4840,Z1360,Z1360⟩,⟨Z2076,(R Z5486 u126 126),Z2076,Z2076⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6700,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z776,Z4210,Z7478,Z776⟩,⟨Z1498,Z4955,Z1498,Z1498⟩,⟨(R u107 Z2240 107),(R Z5695 u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3121 45),Z6839,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z161,Z3501,(R Z6993 u70 70),Z161⟩,⟨Z1076,Z4536,Z7693,Z1076⟩,⟨Z1755,Z5247,Z1755,Z1755⟩,⟨(R u113 Z2508 113),(R Z5868 u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z336,Z3722,Z7136,Z336⟩,⟨(R u88 Z1228 88),Z4742,Z7787,(R u88 Z1228 88)⟩,⟨Z1955,(R Z5387 u124 124),Z1955,Z1955⟩,⟨(R u49 Z2688 49),Z6422,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u16 Z576 16),Z4006,Z7406,(R u16 Z576 16)⟩,⟨Z1395,Z4869,Z1395,Z1395⟩,⟨(R u120 Z2092 120),Z5521,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u113 Z2921 113),Z6739,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4250,Z7514,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1521 32),(R Z4999 u124 124),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u107 Z2273 107),(R Z5729 u124 124),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3232,Z6855,Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u32 Z3271 32),(R Z6886 u70 70),(R u65 Z27 65)⟩,⟨Z971,(R Z4362 u126 126),Z7558,Z971⟩,⟨(R u32 Z1582 32),Z5035,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u109 Z2320 109),Z5797,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z190,Z3589,(R Z7022 u70 70),Z190⟩,⟨Z1115,Z4624,Z7733,Z1115⟩,⟨Z1833,(R Z5283 u126 126),Z1833,Z1833⟩,⟨(R u49 Z2529 49),(R Z6050 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z366,Z3800,Z7171,Z366⟩,⟨(R Z1301 u90 90),Z4783,Z7828,(R Z1301 u90 90)⟩,⟨Z2017,Z5424,Z2017,Z2017⟩,⟨(R u120 Z2772 120),Z6545,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z639 u14 14),Z4064,Z7444,(R Z639 u14 14)⟩,⟨Z1423,(R Z4895 u124 124),Z1423,Z1423⟩,⟨Z2199,(R Z5574 u124 124),Z2199,Z2199⟩,⟨(R (R Z2997 u90 90) u126 126),Z6788,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3352,(R Z6933 u70 70),(R u1 Z44 1)⟩,⟨Z1005,Z4404,Z7597,Z1005⟩,⟨Z1614,Z5196,Z1614,Z1614⟩,⟨(R u109 Z2356 109),(R Z5820 u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z251,Z3639,Z7051,Z251⟩,⟨Z1161,(R Z4668 u126 126),Z7755,Z1161⟩,⟨Z1870,Z5302,Z1870,Z1870⟩,⟨(R u49 Z2576 49),Z6194,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z455,Z3861,Z7242,Z455⟩,⟨(R u26 Z1319 26),Z4808,Z7850,(R u26 Z1319 26)⟩,⟨Z2053,(R Z5462 u126 126),Z2053,Z2053⟩,⟨(R u120 Z2818 120),Z6630,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4110 u124 124),Z7460,(R u78 (R Z722 u70 70) 78)⟩,⟨Z1467,(R Z4935 u126 126),Z1467,Z1467⟩,⟨(R u107 Z2226 107),Z5675,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3067,Z6811,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3439,(R Z6962 u70 70),(R u65 Z118 65)⟩,⟨(R u88 Z1034 88),(R Z4504 u124 124),Z7623,(R u88 Z1034 88)⟩,⟨(R u32 (R u16 Z1641 16) 32),(R Z5219 u124 124),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨Z2456,(R Z5845 u126 126),Z2456,Z2456⟩⟩,⟨⟨Z321,Z3690,Z7101,Z321⟩,⟨(R u88 Z1181 88),(R (R Z4722 u124 124) u126 126),Z7775,(R u88 Z1181 88)⟩,⟨(R u45 Z1892 45),Z5326,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2651 u56 56),Z6342,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u43 Z531 43),Z3884,Z7277,(R u43 Z531 43)⟩,⟨Z1381,Z4844,Z1381,Z1381⟩,⟨Z2080,(R Z5491 u124 124),Z2080,Z2080⟩,⟨(R u120 Z2877 120),(R Z6716 u70 70),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u32 (R u16 Z785 16) 32),Z4224,Z7482,(R u32 (R u16 Z785 16) 32)⟩,⟨Z1506,Z4960,Z1506,Z1506⟩,⟨(R u43 Z2244 43),Z5701,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3150 109),Z6843,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z165,Z3519,(R Z6997 u70 70),Z165⟩,⟨Z1088,(R Z4548 u126 126),Z7700,Z1088⟩,⟨Z1771,Z5253,Z1771,Z1771⟩,⟨(R u113 Z2512 113),Z5970,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z344,Z3756,Z7141,Z344⟩,⟨(R u120 (R u88 Z1234 88) 120),Z4746,Z7791,(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1964,(R Z5394 u124 124),Z1964,Z1964⟩,⟨(R u113 Z2713 113),Z6438,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z589,Z4029,Z7410,Z589⟩,⟨Z1401,(R Z4874 u126 126),Z1401,Z1401⟩,⟨Z2097,Z5541,Z2097,Z2097⟩,⟨(R u113 Z2937 113),Z6746,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u26 Z894 26),Z4294,Z7522,(R u26 Z894 26)⟩,⟨(R u32 (R u26 Z1530 26) 32),Z5007,(R u32 (R u26 Z1530 26) 32),(R u32 (R u26 Z1530 26) 32)⟩,⟨(R u45 Z2298 45),(R Z5736 u126 126),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3241,Z6862,Z3241,Z3241⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3255,Z6869,(R u1 Z8 1)⟩,⟨(R Z933 u90 90),Z4324,Z7532,(R Z933 u90 90)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),Z5022,(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u45 Z2307 45),(R Z5745 u126 126),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z175,Z3536,(R Z7002 u70 70),Z175⟩,⟨Z1094,Z4592,Z7708,Z1094⟩,⟨Z1779,Z5260,Z1779,Z1779⟩,⟨(R u113 Z2517 113),Z6002,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z350,Z3762,Z7151,Z350⟩,⟨(R u120 (R u88 Z1246 88) 120),Z4769,Z7797,(R u120 (R u88 Z1246 88) 120)⟩,⟨Z1980,Z5403,Z1980,Z1980⟩,⟨(R u113 Z2725 113),Z6496,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z607,(R Z4039 u124 124),Z7417,Z607⟩,⟨Z1410,(R Z4880 u124 124),Z1410,Z1410⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5557 u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u26 Z2950 26),Z6755,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z3283 32),(R Z6895 u70 70),(R u65 Z32 65)⟩,⟨Z986,Z4378,Z7566,Z986⟩,⟨Z1587,(R Z5044 u124 124),Z1587,Z1587⟩,⟨(R u109 Z2325 109),(R Z5804 u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3613,(R Z7027 u70 70),(R u1 Z195 1)⟩,⟨Z1126,(R Z4640 u124 124),Z7738,Z1126⟩,⟨Z1849,(R Z5289 u124 124),Z1849,Z1849⟩,⟨(R u113 Z2550 113),(R Z6074 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u88 Z389 88),Z3817,Z7196,(R u88 Z389 88)⟩,⟨(R u26 Z1308 26),Z4792,Z7834,(R u26 Z1308 26)⟩,⟨Z2032,Z5430,Z2032,Z2032⟩,⟨Z2802,Z6564,Z2802,Z2802⟩⟩,⟨⟨(R u109 Z657 109),Z4078,Z7449,(R u109 Z657 109)⟩,⟨(R u26 Z1429 26),(R Z4903 u126 126),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨Z2205,(R Z5585 u124 124),Z2205,Z2205⟩,⟨(R u43 Z3007 43),Z6795,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3373,(R Z6939 u70 70),(R u65 Z69 65)⟩,⟨(R u88 Z1020 88),Z4470,Z7604,(R u88 Z1020 88)⟩,⟨(R Z1619 u96 96),(R Z5205 u124 124),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5826 u126 126),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R Z271 u14 14),Z3656,Z7077,(R Z271 u14 14)⟩,⟨Z1166,(R Z4684 u124 124),Z7761,Z1166⟩,⟨Z1877,(R Z5311 u124 124),Z1877,Z1877⟩,⟨(R u113 Z2604 113),Z6298,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3868,Z7249,(R u78 Z486 78)⟩,⟨(R u26 Z1324 26),Z4815,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2062,Z5476,Z2062,Z2062⟩,⟨(R u120 Z2823 120),Z6654,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z761,Z4120,Z7468,Z761⟩,⟨Z1477,Z4946,Z1477,Z1477⟩,⟨(R u107 Z2232 107),Z5681,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3076,Z6817,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3488,(R Z6968 u70 70),(R u65 Z130 65)⟩,⟨Z1046,Z4520,Z7629,Z1046⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5226,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2486 u80 80),(R Z5855 u126 126),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z329,Z3708,Z7118,Z329⟩,⟨Z1186,(R Z4732 u126 126),Z7780,Z1186⟩,⟨(R u109 Z1930 109),Z5358,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2661 120),Z6366,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u107 Z551 107),Z3976,Z7288,(R u107 Z551 107)⟩,⟨Z1388,Z4851,Z1388,Z1388⟩,⟨(R u120 Z2085 120),Z5498,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u120 Z2883 120),(R Z6724 u70 70),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u32 (R u16 Z796 16) 32),Z4234,Z7487,(R u32 (R u16 Z796 16) 32)⟩,⟨Z1514,Z4971,Z1514,Z1514⟩,⟨(R u43 Z2249 43),Z5719,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3179,Z6848,Z3179,Z3179⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3262,Z6873,(R u65 Z20 65)⟩,⟨Z957,Z4344,Z7536,Z957⟩,⟨(R u32 Z1575 32),(R Z5027 u126 126),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u45 Z2312 45),Z5789,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z182,Z3566,(R Z7006 u70 70),Z182⟩,⟨Z1102,Z4602,Z7721,Z1102⟩,⟨Z1784,(R Z5266 u126 126),Z1784,Z1784⟩,⟨(R u113 Z2521 113),Z6014,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z354,Z3767,Z7161,Z354⟩,⟨(R u26 Z1257 26),Z4775,Z7813,(R u26 Z1257 26)⟩,⟨(R Z1991 u70 70),Z5411,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2754,Z6518,Z2754,Z2754⟩⟩,⟨⟨(R Z614 u80 80),(R Z4044 u126 126),Z7421,(R Z614 u80 80)⟩,⟨(R u32 (R u26 Z1414 26) 32),Z4884,(R u32 (R u26 Z1414 26) 32),(R u32 (R u26 Z1414 26) 32)⟩,⟨Z2177,Z5561,Z2177,Z2177⟩,⟨(R u26 Z2962 26),Z6779,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3319,(R Z6899 u70 70),(R u1 Z37 1)⟩,⟨Z992,Z4392,Z7587,Z992⟩,⟨Z1592,(R Z5049 u126 126),Z1592,Z1592⟩,⟨Z2329,(R Z5809 u126 126),Z2329,Z2329⟩⟩,⟨⟨(R u1 Z207 1),Z3617,(R Z7031 u70 70),(R u1 Z207 1)⟩,⟨(R u88 Z1134 88),Z4650,Z7747,(R u88 Z1134 88)⟩,⟨Z1856,Z5293,Z1856,Z1856⟩,⟨(R u113 Z2554 113),(R Z6088 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3824,Z7205,(R u1 Z414 1)⟩,⟨(R u26 Z1312 26),(R Z4797 u126 126),Z7841,(R u26 Z1312 26)⟩,⟨Z2044,(R Z5451 u124 124),Z2044,Z2044⟩,⟨(R Z2809 u56 56),Z6586,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u109 Z664 109),Z4090,Z7453,(R u109 Z664 109)⟩,⟨Z1447,Z4926,Z1447,Z1447⟩,⟨(R u43 Z2212 43),Z5657,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3041 107),Z6801,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3382,(R Z6943 u70 70),(R u1 Z89 1)⟩,⟨(R u88 Z1027 88),Z4484,Z7613,(R u88 Z1027 88)⟩,⟨(R Z1623 u96 96),Z5210,(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5831,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z307,Z3675,Z7081,Z307⟩,⟨(R Z1173 u24 24),Z4692,Z7765,(R Z1173 u24 24)⟩,⟨Z1884,Z5318,Z1884,Z1884⟩,⟨(R u113 Z2616 113),Z6312,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3876,Z7255,(R u78 Z498 78)⟩,⟨(R u26 Z1329 26),(R Z4823 u124 124),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨(R Z2073 u56 56),Z5481,(R Z2073 u56 56),(R Z2073 u56 56)⟩,⟨(R u120 Z2869 120),Z6688,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z773 u80 80),Z4200,Z7475,(R Z773 u80 80)⟩,⟨Z1494,Z4951,Z1494,Z1494⟩,⟨(R u107 Z2237 107),Z5686,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3108 45),Z6834,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨Z158,Z3496,(R Z6990 u70 70),Z158⟩,⟨Z1067,Z4530,Z7689,Z1067⟩,⟨Z1742,(R Z5232 u124 124),Z1742,Z1742⟩,⟨(R u49 Z2505 49),(R Z5862 u126 126),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z333,Z3715,Z7132,Z333⟩,⟨Z1191,Z4737,Z7784,Z1191⟩,⟨Z1943,Z5383,Z1943,Z1943⟩,⟨(R Z2678 u124 124),Z6410,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u107 Z558 107),Z3996,Z7401,(R u107 Z558 107)⟩,⟨Z1392,(R Z4857 u126 126),Z1392,Z1392⟩,⟨(R u120 Z2089 120),(R (R Z5506 u124 124) u126 126),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u120 Z2887 120),Z6733,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4244 u124 124),Z7500,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1518,Z4993,Z1518,Z1518⟩,⟨(R u107 Z2269 107),Z5724,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3184,Z6852,Z3184,Z3184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3267,Z6880,(R u65 Z24 65)⟩,⟨Z962,Z4352,Z7552,Z962⟩,⟨(R u32 Z1579 32),Z5031,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u109 Z2316 109),(R Z5794 u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z187,Z3574,(R Z7015 u70 70),Z187⟩,⟨Z1112,(R Z4616 u126 126),Z7729,Z1112⟩,⟨(R u107 Z1819 107),Z5279,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2525 49),(R Z6042 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z360,Z3794,Z7165,Z360⟩,⟨Z1293,Z4779,Z7821,Z1293⟩,⟨(R Z1995 u70 70),Z5420,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2759,Z6532,Z2759,Z2759⟩⟩,⟨⟨Z618,Z4054,Z7438,Z618⟩,⟨(R u32 Z1419 32),(R Z4891 u124 124),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2196,(R Z5570 u126 126),Z2196,Z2196⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z6784,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3328,(R Z6915 u70 70),(R u1 Z41 1)⟩,⟨Z999,Z4401,Z7593,Z999⟩,⟨Z1611,(R Z5056 u126 126),Z1611,Z1611⟩,⟨(R u45 Z2334 45),(R Z5816 u126 126),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3632,(R Z7036 u70 70),(R u65 Z237 65)⟩,⟨Z1148,(R Z4662 u124 124),Z7752,Z1148⟩,⟨Z1864,Z5298,Z1864,Z1864⟩,⟨(R u113 Z2558 113),Z6118,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3858,Z7226,(R u65 Z440 65)⟩,⟨(R u26 Z1316 26),Z4802,Z7845,(R u26 Z1316 26)⟩,⟨Z2049,Z5456,Z2049,Z2049⟩,⟨(R u120 Z2815 120),Z6598,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4100,Z7457,(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R (R Z1464 u96 96) u124 124),Z4931,(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u43 Z2222 43),Z5672,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3047 u124 124),Z6805,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3432,(R Z6950 u70 70),(R u65 Z115 65)⟩,⟨Z1031,Z4492,Z7619,Z1031⟩,⟨(R u32 (R u16 Z1631 16) 32),Z5215,(R u32 (R u16 Z1631 16) 32),(R u32 (R u16 Z1631 16) 32)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5838,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z315,Z3683,Z7094,Z315⟩,⟨(R u88 Z1178 88),(R Z4704 u126 126),Z7771,(R u88 Z1178 88)⟩,⟨Z1888,Z5322,Z1888,Z1888⟩,⟨Z2648,Z6326,Z2648,Z2648⟩⟩,⟨⟨Z512,Z3881,Z7263,Z512⟩,⟨Z1362,Z4841,Z1362,Z1362⟩,⟨Z2077,Z5487,Z2077,Z2077⟩,⟨(R u120 Z2874 120),Z6706,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u16 Z782 16),Z4212,Z7479,(R u16 Z782 16)⟩,⟨Z1500,Z4957,Z1500,Z1500⟩,⟨(R u107 Z2241 107),(R Z5696 u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3143 109),Z6840,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z162,Z3505,(R Z6994 u70 70),Z162⟩,⟨Z1077,(R Z4542 u124 124),Z7695,Z1077⟩,⟨Z1756,Z5249,Z1756,Z1756⟩,⟨(R u113 Z2509 113),(R (R Z5872 u124 124) u126 126),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z340,Z3733,Z7138,Z340⟩,⟨(R u88 Z1230 88),Z4743,Z7788,(R u88 Z1230 88)⟩,⟨Z1956,(R Z5388 u126 126),Z1956,Z1956⟩,⟨(R u49 Z2694 49),Z6426,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u16 Z577 16),Z4007,Z7407,(R u16 Z577 16)⟩,⟨Z1397,Z4870,Z1397,Z1397⟩,⟨Z2093,Z5523,Z2093,Z2093⟩,⟨(R u113 Z2924 113),Z6742,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4252,Z7517,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u32 Z1523 32),Z5001,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u107 Z2275 107),(R Z5730 u126 126),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3234,Z6856,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u32 Z3274 32),(R Z6888 u70 70),(R u65 Z28 65)⟩,⟨Z980,(R Z4364 u126 126),Z7559,Z980⟩,⟨Z1583,Z5037,Z1583,Z1583⟩,⟨(R u109 Z2321 109),(R Z5799 u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z191,Z3591,(R Z7023 u70 70),Z191⟩,⟨(R Z1121 u24 24),Z4626,Z7734,(R Z1121 u24 24)⟩,⟨Z1837,Z5284,Z1837,Z1837⟩,⟨(R u49 Z2530 49),(R Z6058 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3810,Z7172,(R u16 Z368 16)⟩,⟨(R Z1302 u90 90),Z4784,Z7829,(R Z1302 u90 90)⟩,⟨Z2018,Z5425,Z2018,Z2018⟩,⟨(R u120 Z2773 120),Z6550,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4066,Z7445,(R u109 (R u78 Z648 78) 109)⟩,⟨(R u32 (R u26 Z1424 26) 32),(R Z4896 u126 126),(R u32 (R u26 Z1424 26) 32),(R u32 (R u26 Z1424 26) 32)⟩,⟨Z2201,(R Z5578 u124 124),Z2201,Z2201⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z6789,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3353,(R Z6935 u70 70),(R u1 Z45 1)⟩,⟨Z1009,(R Z4412 u124 124),Z7599,Z1009⟩,⟨Z1615,Z5199,Z1615,Z1615⟩,⟨(R u109 Z2357 109),(R Z5821 u126 126),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z263,Z3641,Z7068,Z263⟩,⟨Z1162,Z4672,Z7757,Z1162⟩,⟨Z1873,(R Z5304 u124 124),Z1873,Z1873⟩,⟨(R u49 Z2579 49),Z6206,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z459,Z3862,Z7244,Z459⟩,⟨(R u26 Z1320 26),(R Z4810 u124 124),Z7851,(R u26 Z1320 26)⟩,⟨Z2054,Z5463,Z2054,Z2054⟩,⟨(R u120 Z2819 120),Z6634,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z4112 u124 124),Z7462,(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1468,Z4936,Z1468,Z1468⟩,⟨(R u107 Z2227 107),(R Z5677 u124 124),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3070,Z6812,Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3447,(R Z6963 u70 70),(R u65 Z125 65)⟩,⟨Z1039,(R Z4506 u126 126),Z7624,Z1039⟩,⟨(R u32 (R u16 Z1644 16) 32),(R Z5220 u126 126),(R u32 (R u16 Z1644 16) 32),(R u32 (R u16 Z1644 16) 32)⟩,⟨Z2482,(R (R Z5850 u124 124) u126 126),Z2482,Z2482⟩⟩,⟨⟨Z323,Z3691,Z7102,Z323⟩,⟨(R u88 Z1182 88),(R (R Z4724 u124 124) u126 126),Z7776,(R u88 Z1182 88)⟩,⟨Z1913,Z5333,Z1913,Z1913⟩,⟨Z2652,Z6344,Z2652,Z2652⟩⟩,⟨⟨(R u107 Z542 107),Z3885,Z7281,(R u107 Z542 107)⟩,⟨Z1382,(R Z4846 u124 124),Z1382,Z1382⟩,⟨(R u120 Z2081 120),(R Z5492 u126 126),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z6720 u70 70),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R u16 Z786 16),Z4228,Z7483,(R u16 Z786 16)⟩,⟨Z1507,Z4961,Z1507,Z1507⟩,⟨(R u43 Z2245 43),(R (R Z5705 u124 124) u126 126),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 Z3151 109),Z6844,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z166,Z3521,(R Z6998 u70 70),Z166⟩,⟨Z1089,Z4550,Z7701,Z1089⟩,⟨Z1772,(R Z5255 u124 124),Z1772,Z1772⟩,⟨(R u113 Z2513 113),Z5978,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z346,Z3758,Z7142,Z346⟩,⟨(R u120 (R u88 Z1237 88) 120),(R Z4748 u124 124),Z7792,(R u120 (R u88 Z1237 88) 120)⟩,⟨Z1965,(R Z5395 u126 126),Z1965,Z1965⟩,⟨(R u113 Z2714 113),Z6442,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z593,Z4031,Z7412,Z593⟩,⟨Z1403,Z4875,Z1403,Z1403⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5552,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2942,Z6749,Z2942,Z2942⟩⟩,⟨⟨Z906,Z4296,Z7526,Z906⟩,⟨(R u32 (R u26 Z1532 26) 32),(R Z5009 u124 124),(R u32 (R u26 Z1532 26) 32),(R u32 (R u26 Z1532 26) 32)⟩,⟨(R u45 Z2299 45),Z5738,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3244,Z6863,Z3244,Z3244⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3258,Z6870,(R u1 Z12 1)⟩,⟨(R Z934 u90 90),Z4326,Z7533,(R Z934 u90 90)⟩,⟨Z1572,Z5023,Z1572,Z1572⟩,⟨(R u45 Z2309 45),Z5746,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z176,Z3555,(R Z7003 u70 70),Z176⟩,⟨Z1095,Z4594,Z7711,Z1095⟩,⟨Z1780,Z5262,Z1780,Z1780⟩,⟨(R u113 Z2518 113),Z6006,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z351,Z3763,Z7152,Z351⟩,⟨(R (R u88 Z1248 88) u96 96),Z4770,Z7798,(R (R u88 Z1248 88) u96 96)⟩,⟨Z1981,(R Z5405 u124 124),Z1981,Z1981⟩,⟨(R u113 Z2726 113),Z6498,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z611,(R Z4040 u124 124),Z7418,Z611⟩,⟨Z1411,(R Z4881 u126 126),Z1411,Z1411⟩,⟨Z2155,Z5558,Z2155,Z2155⟩,⟨Z2952,Z6758,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u120 Z3298 120),(R Z6896 u70 70),(R u65 Z34 65)⟩,⟨Z988,Z4379,Z7578,Z988⟩,⟨Z1588,(R Z5045 u126 126),Z1588,Z1588⟩,⟨(R u109 Z2326 109),(R Z5805 u126 126),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z199 1),Z3614,(R Z7028 u70 70),(R u1 Z199 1)⟩,⟨Z1128,(R Z4644 u126 126),Z7739,Z1128⟩,⟨Z1850,(R Z5290 u126 126),Z1850,Z1850⟩,⟨(R u113 Z2551 113),(R Z6078 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u88 Z398 88),Z3818,Z7197,(R u88 Z398 88)⟩,⟨(R u26 Z1309 26),Z4793,Z7836,(R u26 Z1309 26)⟩,⟨Z2035,Z5446,Z2035,Z2035⟩,⟨Z2805,Z6568,Z2805,Z2805⟩⟩,⟨⟨(R u109 Z659 109),Z4080,Z7450,(R u109 Z659 109)⟩,⟨(R u32 Z1430 32),Z4921,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2206,(R Z5586 u126 126),Z2206,Z2206⟩,⟨(R u43 Z3009 43),Z6796,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3375,(R Z6940 u70 70),(R u65 Z70 65)⟩,⟨(R u88 Z1021 88),Z4472,Z7608,(R u88 Z1021 88)⟩,⟨(R Z1620 u96 96),(R Z5206 u126 126),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5827,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R Z272 u14 14),Z3668,Z7078,(R Z272 u14 14)⟩,⟨Z1167,(R Z4686 u126 126),Z7762,Z1167⟩,⟨Z1878,(R Z5312 u126 126),Z1878,Z1878⟩,⟨(R u113 Z2605 113),Z6306,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z489,Z3873,Z7250,Z489⟩,⟨(R u26 Z1325 26),Z4818,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2064,(R Z5478 u124 124),Z2064,Z2064⟩,⟨Z2833,Z6658,Z2833,Z2833⟩⟩,⟨⟨Z764,Z4194,Z7469,Z764⟩,⟨Z1489,Z4947,Z1489,Z1489⟩,⟨(R u107 Z2233 107),Z5682,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3077,Z6829,Z3077,Z3077⟩⟩⟩,⟨⟨⟨Z139,Z3489,(R Z6969 u70 70),Z139⟩,⟨Z1063,Z4522,Z7631,Z1063⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5227,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2490 49),Z5856,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z330,Z3710,Z7126,Z330⟩,⟨Z1187,Z4734,Z7781,Z1187⟩,⟨(R u109 Z1931 109),(R Z5360 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2666 120),Z6374,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u107 Z554 107),Z3982,Z7289,(R u107 Z554 107)⟩,⟨Z1389,Z4853,Z1389,Z1389⟩,⟨Z2086,(R Z5500 u124 124),Z2086,Z2086⟩,⟨(R u120 (R u88 Z2884 88) 120),(R Z6725 u70 70),(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨(R u32 (R u16 Z797 16) 32),Z4235,Z7488,(R u32 (R u16 Z797 16) 32)⟩,⟨Z1515,Z4972,Z1515,Z1515⟩,⟨(R u43 Z2250 43),Z5720,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3180,Z6849,Z3180,Z3180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3263,Z6875,(R u65 Z21 65)⟩,⟨Z958,Z4346,Z7537,Z958⟩,⟨(R u32 Z1576 32),Z5028,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u109 Z2313 109),Z5790,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z184,Z3569,(R Z7007 u70 70),Z184⟩,⟨Z1103,Z4604,Z7722,Z1103⟩,⟨(R u43 Z1789 43),Z5267,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2522,Z6026,Z2522,Z2522⟩⟩,⟨⟨(R u16 Z355 16),Z3769,Z7162,(R u16 Z355 16)⟩,⟨(R u26 Z1258 26),Z4776,Z7814,(R u26 Z1258 26)⟩,⟨(R Z1992 u70 70),(R (R Z5415 u124 124) u126 126),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2755 u56 56),Z6526,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z615,Z4046,Z7422,Z615⟩,⟨(R u26 Z1416 26),(R Z4886 u124 124),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2178,(R Z5564 u126 126),Z2178,Z2178⟩,⟨Z2963,Z6780,Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3321,(R Z6900 u70 70),(R u1 Z38 1)⟩,⟨Z993,Z4396,Z7588,Z993⟩,⟨Z1598,Z5050,Z1598,Z1598⟩,⟨(R u45 Z2330 45),Z5810,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3618,(R Z7032 u70 70),(R u65 Z231 65)⟩,⟨(R u88 Z1136 88),Z4652,Z7748,(R u88 Z1136 88)⟩,⟨Z1858,(R Z5295 u124 124),Z1858,Z1858⟩,⟨(R u113 Z2555 113),(R Z6094 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z417 1),Z3825,Z7206,(R u1 Z417 1)⟩,⟨(R u26 Z1313 26),Z4798,Z7842,(R u26 Z1313 26)⟩,⟨Z2046,(R Z5452 u126 126),Z2046,Z2046⟩,⟨(R Z2810 u56 56),Z6588,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u78 Z703 78),Z4092,Z7454,(R u78 Z703 78)⟩,⟨(R (R Z1460 u90 90) u96 96),Z4928,(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u43 Z2213 43),Z5658,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3042 107),Z6802,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3384,(R Z6944 u70 70),(R u1 Z91 1)⟩,⟨(R u88 Z1028 88),Z4486,Z7616,(R u88 Z1028 88)⟩,⟨(R u32 Z1626 32),Z5211,(R u32 Z1626 32),(R u32 Z1626 32)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5835 u124 124) u126 126),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z308,Z3677,Z7086,Z308⟩,⟨(R u88 Z1175 88),(R Z4698 u124 124),Z7767,(R u88 Z1175 88)⟩,⟨Z1885,Z5319,Z1885,Z1885⟩,⟨(R u113 Z2617 113),Z6314,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z500,Z3878,Z7256,Z500⟩,⟨(R u26 Z1330 26),(R Z4824 u126 126),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R Z2074 u56 56),Z5483,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6694,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R Z774 u80 80),Z4206,Z7476,(R Z774 u80 80)⟩,⟨Z1496,Z4952,Z1496,Z1496⟩,⟨(R u107 Z2238 107),Z5688,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3113 45),Z6837,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨Z159,Z3498,(R Z6991 u70 70),Z159⟩,⟨Z1068,Z4532,Z7690,Z1068⟩,⟨Z1746,(R Z5233 u126 126),Z1746,Z1746⟩,⟨(R u113 Z2506 113),(R (R Z5866 u124 124) u126 126),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z334,Z3716,Z7133,Z334⟩,⟨Z1192,Z4739,Z7785,Z1192⟩,⟨Z1949,Z5384,Z1949,Z1949⟩,⟨Z2681,Z6414,Z2681,Z2681⟩⟩,⟨⟨Z559,Z4002,Z7402,Z559⟩,⟨Z1393,Z4858,Z1393,Z1393⟩,⟨Z2090,(R Z5507 u124 124),Z2090,Z2090⟩,⟨Z2893,Z6734,Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4246 u126 126),Z7512,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1519,Z4994,Z1519,Z1519⟩,⟨(R u107 Z2270 107),Z5726,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3211,Z6853,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z3268 32),Z6882,(R u65 Z25 65)⟩,⟨Z967,(R Z4358 u124 124),Z7555,Z967⟩,⟨(R u32 Z1580 32),(R Z5033 u124 124),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u109 Z2317 109),Z5795,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z188,Z3575,(R Z7020 u70 70),Z188⟩,⟨Z1113,Z4618,Z7730,Z1113⟩,⟨(R u107 Z1827 107),Z5280,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2526 49),(R Z6044 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u16 Z362 16),Z3795,Z7166,(R u16 Z362 16)⟩,⟨Z1296,(R Z4781 u124 124),Z7822,Z1296⟩,⟨Z1996,Z5422,Z1996,Z1996⟩,⟨(R u120 Z2763 120),Z6534,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u45 Z634 45),Z4056,Z7442,(R u45 Z634 45)⟩,⟨(R u32 Z1420 32),(R Z4892 u126 126),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2197,Z5571,Z2197,Z2197⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z6786,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3339,(R Z6916 u70 70),(R u1 Z42 1)⟩,⟨Z1003,Z4402,Z7595,Z1003⟩,⟨Z1612,Z5193,Z1612,Z1612⟩,⟨(R u45 Z2335 45),Z5817,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3633,Z7043,(R u65 Z239 65)⟩,⟨Z1159,(R Z4664 u124 124),Z7753,Z1159⟩,⟨Z1866,(R Z5300 u124 124),Z1866,Z1866⟩,⟨Z2574,Z6178,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z446 65),Z3859,Z7238,(R u65 Z446 65)⟩,⟨(R u26 Z1317 26),Z4804,Z7847,(R u26 Z1317 26)⟩,⟨Z2050,Z5459,Z2050,Z2050⟩,⟨(R u120 Z2816 120),Z6599,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4102,Z7458,(R (R u78 Z720 78) u80 80)⟩,⟨(R (R (R Z1465 u90 90) u96 96) u124 124),Z4932,(R (R (R Z1465 u90 90) u96 96) u124 124),(R (R (R Z1465 u90 90) u96 96) u124 124)⟩,⟨(R u43 Z2224 43),Z5673,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3063,Z6808,Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3433,(R Z6958 u70 70),(R u65 Z116 65)⟩,⟨(R u88 Z1032 88),Z4494,Z7620,(R u88 Z1032 88)⟩,⟨(R u32 (R u16 Z1635 16) 32),Z5216,(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,⟨Z2435,(R Z5841 u126 126),Z2435,Z2435⟩⟩,⟨⟨Z318,Z3684,Z7097,Z318⟩,⟨(R u88 Z1179 88),Z4706,Z7772,(R u88 Z1179 88)⟩,⟨Z1889,(R Z5324 u124 124),Z1889,Z1889⟩,⟨(R Z2649 u56 56),Z6334,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u43 Z519 43),Z3882,Z7264,(R u43 Z519 43)⟩,⟨Z1365,Z4842,Z1365,Z1365⟩,⟨(R u120 Z2078 120),Z5488,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 (R u88 Z2875 88) 120),Z6710,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),Z4218,Z7480,(R u32 (R u16 Z783 16) 32)⟩,⟨Z1501,Z4958,Z1501,Z1501⟩,⟨Z2242,(R Z5699 u124 124),Z2242,Z2242⟩,⟨(R u109 Z3145 109),Z6841,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z163,Z3506,(R Z6995 u70 70),Z163⟩,⟨Z1082,(R Z4544 u124 124),Z7696,Z1082⟩,⟨Z1768,Z5250,Z1768,Z1768⟩,⟨(R u113 Z2510 113),(R Z5954 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z341,Z3735,Z7139,Z341⟩,⟨(R u120 (R u88 Z1231 88) 120),Z4744,Z7789,(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1959,Z5389,Z1959,Z1959⟩,⟨(R u49 Z2700 49),Z6430,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z579,Z4016,Z7408,Z579⟩,⟨Z1398,Z4871,Z1398,Z1398⟩,⟨(R u120 Z2094 120),Z5527,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u113 Z2928 113),Z6743,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4254,Z7520,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u26 Z1524 26),Z5003,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u107 Z2277 107),Z5731,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3235,Z6857,Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3276,(R Z6891 u70 70),(R u65 Z29 65)⟩,⟨Z983,Z4366,Z7560,Z983⟩,⟨Z1584,(R Z5039 u124 124),Z1584,Z1584⟩,⟨(R u109 Z2322 109),(R Z5800 u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z192,Z3593,(R Z7024 u70 70),Z192⟩,⟨(R u88 Z1122 88),Z4628,Z7735,(R u88 Z1122 88)⟩,⟨Z1840,Z5285,Z1840,Z1840⟩,⟨(R u49 Z2531 49),(R Z6062 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u16 Z371 16),Z3811,Z7191,(R u16 Z371 16)⟩,⟨(R Z1304 u90 90),Z4785,Z7831,(R Z1304 u90 90)⟩,⟨Z2020,Z5426,Z2020,Z2020⟩,⟨(R u120 Z2776 120),Z6554,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4068,Z7446,(R u109 (R u78 Z651 78) 109)⟩,⟨(R u32 (R u26 Z1425 26) 32),Z4897,(R u32 (R u26 Z1425 26) 32),(R u32 (R u26 Z1425 26) 32)⟩,⟨Z2202,(R Z5579 u126 126),Z2202,Z2202⟩,⟨Z2999,Z6790,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3357,(R Z6936 u70 70),(R u65 Z63 65)⟩,⟨(R u88 Z1016 88),(R Z4414 u126 126),Z7600,(R u88 Z1016 88)⟩,⟨Z1616,Z5201,Z1616,Z1616⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5822,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨(R Z268 u14 14),Z3652,Z7072,(R Z268 u14 14)⟩,⟨Z1163,Z4674,Z7758,Z1163⟩,⟨Z1874,(R Z5305 u126 126),Z1874,Z1874⟩,⟨(R u49 Z2588 49),Z6214,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u26 Z469 26),Z3863,Z7246,(R u26 Z469 26)⟩,⟨(R u26 Z1321 26),(R Z4811 u126 126),Z7852,(R u26 Z1321 26)⟩,⟨Z2056,Z5473,Z2056,Z2056⟩,⟨(R u120 Z2820 120),Z6638,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z724,(R Z4114 u126 126),Z7464,Z724⟩,⟨Z1471,Z4937,Z1471,Z1471⟩,⟨(R u107 Z2228 107),(R Z5678 u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3073,Z6813,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,(R Z6965 u70 70),(R u65 Z126 65)⟩,⟨Z1042,Z4510,Z7626,Z1042⟩,⟨(R u32 (R Z1647 u24 24) 32),Z5221,(R u32 (R Z1647 u24 24) 32),(R u32 (R Z1647 u24 24) 32)⟩,⟨(R Z2483 u80 80),(R Z5851 u124 124),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z324,Z3694,Z7103,Z324⟩,⟨(R u88 Z1183 88),(R Z4726 u124 124),Z7777,(R u88 Z1183 88)⟩,⟨(R u109 Z1918 109),(R Z5337 u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2653 u56 56),Z6346,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u107 Z545 107),Z3886,Z7282,(R u107 Z545 107)⟩,⟨Z1383,(R Z4847 u126 126),Z1383,Z1383⟩,⟨Z2082,Z5494,Z2082,Z2082⟩,⟨(R u120 Z2880 120),(R Z6721 u70 70),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u32 (R u16 Z787 16) 32),Z4230,Z7484,(R u32 (R u16 Z787 16) 32)⟩,⟨Z1509,(R Z4963 u124 124),Z1509,Z1509⟩,⟨(R u43 Z2246 43),(R Z5707 u126 126),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3153 u126 126),Z6845,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨Z167,Z3524,(R Z6999 u70 70),Z167⟩,⟨Z1090,Z4552,Z7703,Z1090⟩,⟨Z1775,(R Z5256 u126 126),Z1775,Z1775⟩,⟨(R u113 Z2514 113),Z5986,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z347,Z3759,Z7144,Z347⟩,⟨(R u88 Z1239 88),(R Z4749 u126 126),Z7793,(R u88 Z1239 88)⟩,⟨Z1967,Z5398,Z1967,Z1967⟩,⟨(R u113 Z2718 113),Z6446,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z599,Z4032,Z7413,Z599⟩,⟨Z1407,Z4876,Z1407,Z1407⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5553,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2946,Z6750,Z2946,Z2946⟩⟩,⟨⟨(R Z930 u90 90),(R Z4302 u124 124),Z7527,(R Z930 u90 90)⟩,⟨(R u32 Z1534 32),(R Z5010 u126 126),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u45 Z2300 45),(R Z5740 u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3246,Z6865,Z3246,Z3246⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38826 ok38826)
