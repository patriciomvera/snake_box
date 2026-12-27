import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s31698 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 57349) (lf 57349)) (node (lf 123705863905425) (lf 864791194616905758) (lf 123705863905425) (lf 123705863905425)) (node (lf 125908377182341) (lf 127557510103144) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257863) (lf 792727003643379754) (lf 15638257863) (lf 15638257863))) (node (node (lf 79791760605864921497911300) (lf 107215269789712) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447402149) (lf 16912957620) (lf 128104447402149) (lf 128104447402149)) (node (lf 1062970472097415308) (lf 130856849883192) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194343) (lf 8781695104366632828964) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956871) (lf 113262785462350) (lf 9731956871) (lf 9731956871)) (node (lf 1071961176328683662) (lf 1080973874617516104) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1827015) (lf 1062924286098341896) (lf 1827015) (lf 1827015)) (node (lf 16577880247) (lf 1071986461069115472) (lf 16577880247) (lf 16577880247))) (node (node (lf 954846693886673028) (lf 8855337954478412857360) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107986125593821334) (lf 950367282642059272) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 778271) (lf 8707664920497642422284) (lf 778271) (lf 778271)) (lf 3350935))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 1135017067863932958) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 122606553006116) (lf 1646665) (lf 1646665)) (node (lf 15638257833) (lf 1098975076840013872) (lf 15638257833) (lf 15638257833))) (node (node (lf 110512261177481) (lf 878301993499017246) (lf 110512261177481) (lf 110512261177481)) (node (lf 15772115115) (lf 1008919578309034062) (lf 15772115115) (lf 15772115115)) (node (lf 62127843434569) (lf 720652915320127496) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722695729) (lf 792726998274670634) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 44531361898505) (lf 1080976073842098252) (lf 44531361898505) (lf 44531361898505)) (node (lf 1080969475564830864) (lf 138552693751892) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 14564368537) (lf 8707502790911056789516) (lf 14564368537) (lf 14564368537)) (lf 16980598971)) (node (node (lf 12282159239) (lf 810740302104297496) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998078634) (lf 950350790235832332) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 942183) (lf 87970460139534) (lf 942183) (lf 942183)) (lf 3391773))) (node (node (node (lf 11074084997) (lf 3162479) (lf 11074084997) (lf 11074084997)) (node (lf 12282306727) (lf 8855256902879259574312) (lf 12282306727) (lf 12282306727)) (node (lf 1044945627757707400) (lf 116009885696042) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16846266603) (lf 1071986464424575084) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403045515) (lf 900827139132686376) (lf 10403045515) (lf 10403045515)) (node (lf 401421) (lf 927847088569040950) (lf 401421) (lf 401421)) (node (lf 101553901350691461298487312) (lf 792721504474628104) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16175145137) (lf 8707908131370195288106) (lf 16175145137) (lf 16175145137))) (node (node (lf 88520417976457) (lf 1134990678644949008) (lf 88520417976457) (lf 88520417976457)) (node (lf 8929043885775664726162) (lf 1135039060915388488) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827037) (lf 1071944681640542220) (lf 1827037) (lf 1827037)) (lf 14093884496544365527102)) (node (node (lf 1269787) (lf 105565599760408) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 1004392886386851854) (lf 12819325111) (lf 12819325111)) (node (lf 1990851) (lf 747685509006147604) (lf 1990851) (lf 1990851)) (lf 3309863))) (node (node (node (lf 11208302727) (lf 3342709) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128487) (lf 8855355982071061905448) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344237589254090412032012) (lf 950367285326413872) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057823949) (lf 7231916400593078714404) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 918813498284261508) (lf 954870335600754742) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040583345) (lf 123158188736608) (lf 16040583345) (lf 16040583345)) (node (lf 9003002018649834406036) (lf 747672310303211528) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664576181) (lf 8781713125362212110384) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013723795) (lf 8855256889685120040976) (lf 12013723795) (lf 12013723795)) (node (lf 65425170178103) (lf 1135039062526001248) (lf 65425170178103) (lf 65425170178103)) (node (lf 6510321749) (lf 6494019602851450667020) (lf 6510321749) (lf 6510321749)) (lf 2072801)) (node (node (lf 88521357615247) (lf 1135020365996212248) (lf 88521357615247) (lf 88521357615247)) (node (lf 1614019) (lf 1062965520469164052) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 747687708834709540) (lf 16443580645) (lf 16443580645)) (lf 3178809)))) (node (node (node (node (lf 155655) (lf 3457359) (lf 155655) (lf 155655)) (node (lf 1008911880453079192) (lf 9371765731446508404766) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8412670172895966150788) (lf 130856044986478) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 93469226434602) (lf 16577781927) (lf 16577781927))) (node (node (lf 110510650499207) (lf 107214464548888) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318121808009) (lf 116561118920788) (lf 97318121808009) (lf 97318121808009)) (node (lf 100949364644900102929465358) (lf 1071979319612260414) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718439) (lf 792724799251415078) (lf 17114718439) (lf 17114718439))) (node (node (lf 13892722831) (lf 131954281570416) (lf 13892722831) (lf 13892722831)) (node (lf 7583703057) (lf 954875284074168396) (lf 7583703057) (lf 7583703057)) (node (lf 1630359) (lf 882780299124572168) (lf 1630359) (lf 1630359)) (lf 2023669)) (node (node (lf 1237015) (lf 8855355968876922372112) (lf 1237015) (lf 1237015)) (node (lf 1405154423445192728) (lf 122604673957896) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1826975) (lf 8707718963693170966540) (lf 1826975) (lf 1826975)) (lf 3293449))) (node (node (node (lf 1089541) (lf 3473761) (lf 1089541) (lf 1089541)) (node (lf 125906229436549) (lf 8855446048566051340318) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120437257) (lf 1071979317867429924) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241449) (lf 129753110380600) (lf 15638241449) (lf 15638241449))) (node (node (lf 7379454313395251101828) (lf 900827138461597726) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 401451) (lf 138553498959968) (lf 401451) (lf 401451)) (node (lf 62127843434513) (lf 7231754255613330292744) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488510795824) (lf 9002803834970951778346) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 44533509398541) (lf 1008922877850550356) (lf 44533509398541) (lf 44533509398541)) (node (lf 11289920813158002606098) (lf 1144037463540351072) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1777865) (lf 666609716033650700) (lf 1777865) (lf 1777865)) (lf 16846315707)) (node (node (lf 10330573028832560988180) (lf 1134999475274973208) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9224227823600260169882) (lf 1004399483322499084) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892581) (lf 6272631653468280750094) (lf 1892581) (lf 1892581)) (lf 3440927))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (node (lf 127005875314855) (lf 900825489865244712) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 116009885892650) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 747687703466000420) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624500363) (lf 12483723427) (lf 13624500363) (lf 13624500363)) (node (lf 892965) (lf 138551351492662) (lf 892965) (lf 892965)) (node (lf 1728707) (lf 1071944681372106760) (lf 1728707) (lf 1728707)) (node (lf 16846332147) (lf 1044931877552980016) (lf 16846332147) (lf 16846332147))) (node (node (lf 6493974569610265067656) (lf 864783497095872528) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 134702322573477) (lf 1135023668020805708) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810587) (lf 6493992581253686394892) (lf 1810587) (lf 1810587)) (lf 17114783983)) (node (node (lf 12550660251) (lf 900825488791502872) (lf 12550660251) (lf 12550660251)) (node (lf 17114325179) (lf 116008006647822) (lf 17114325179) (lf 17114325179)) (node (lf 1876069) (lf 87970862989332) (lf 1876069) (lf 1876069)) (lf 3260715))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (node (lf 31339370061861) (lf 8855392010868080934952) (lf 31339370061861) (lf 31339370061861)) (node (lf 130305886871749) (lf 1044951123838697520) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135039063399416036) (lf 8781442902787499622436) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1171471) (lf 13087801530) (lf 1171471) (lf 1171471)) (node (lf 16040419495) (lf 138551888396360) (lf 16040419495) (lf 16040419495)) (node (lf 729111) (lf 7231889363602151653384) (lf 729111) (lf 729111)) (node (lf 16443547829) (lf 129749620490296) (lf 16443547829) (lf 16443547829))) (node (node (lf 5704425491) (lf 138550948528144) (lf 5704425491) (lf 5704425491)) (node (lf 93696104703966975552176150) (lf 950340894362599432) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 761941) (lf 765688907835981836) (lf 761941) (lf 761941)) (lf 1974497)) (node (node (lf 8191075032088930599054) (lf 1135039057694162968) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 46734412161093) (lf 122606687879206) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 855774099891798052) (lf 15906676933) (lf 15906676933)) (lf 3211583)))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 1204357) (lf 1204357)) (node (lf 303139) (lf 900825489194156062) (lf 303139) (lf 303139)) (node (lf 5302181895) (lf 1004393987374891044) (lf 5302181895) (lf 5302181895)) (node (lf 62129453998121) (lf 1098971778305130538) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 84122371432581) (lf 900827138058944536) (lf 84122371432581) (lf 84122371432581)) (node (lf 792726454291169416) (lf 139650863104126) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1071978770998050958) (lf 129757338239056) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1974385) (lf 1044926379994841126) (lf 1974385) (lf 1974385))) (node (node (lf 13892706439) (lf 139650862964862) (lf 13892706439) (lf 13892706439)) (node (lf 11879653521) (lf 1144026468424073292) (lf 11879653521) (lf 11879653521)) (node (lf 5973385289) (lf 1071931485487497224) (lf 5973385289) (lf 5973385289)) (lf 1908953)) (node (node (lf 10268893331) (lf 1135020365459341328) (lf 10268893331) (lf 10268893331)) (node (lf 105015911276715) (lf 1071972718918615048) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585320401457348696) (lf 1062926485121794060) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3326223))) (node (node (node (lf 4630585349) (lf 3162467) (lf 4630585349) (lf 4630585349)) (node (lf 8412526037914533249156) (lf 900818892795478056) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99135754527527676485877828) (lf 122606687027238) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789159081) (lf 1062953976402378814) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1138699) (lf 138549405138974) (lf 1138699) (lf 1138699)) (node (lf 2885984269) (lf 105565600006198) (lf 2885984269) (lf 2885984269)) (node (lf 62128917192781) (lf 6493893499862860808200) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194349) (lf 1062942977796014122) (lf 16175194349) (lf 16175194349))) (node (node (lf 10035389090457605750792) (lf 1144030866671910996) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 133602945179827) (lf 7600977402648716738632) (lf 133602945179827) (lf 133602945179827)) (node (lf 1007709) (lf 765699906978791436) (lf 1007709) (lf 1007709)) (lf 16980599021)) (node (node (lf 88520954912905) (lf 954862087250280472) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115691405495) (lf 950367282910494732) (lf 106115691405495) (lf 106115691405495)) (node (lf 1876131) (lf 8707628892800135020558) (lf 1876131) (lf 1876131)) (lf 3178789))) (node (node (node (lf 7231862348606289805445) (lf 3457393) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486322021408760414342) (lf 1008911880922333224) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13758980235) (lf 1062972119015325738) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 765702100364902436) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 139277) (lf 13087801524) (lf 139277) (lf 139277)) (node (lf 11879669927) (lf 9371873831031705026614) (lf 11879669927) (lf 11879669927)) (node (lf 64327135043605) (lf 738665109437841416) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 882802289357127728) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 792721505079378056) (lf 1134999474738102288) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 134152566751396) (lf 8855392031758801862734) (lf 134152566751396) (lf 134152566751396)) (node (lf 1728715) (lf 738667310071709708) (lf 1728715) (lf 1728715)) (lf 17114833121)) (node (node (lf 172045) (lf 1008911879848591384) (lf 172045) (lf 172045)) (node (lf 17114325151) (lf 1062965520066510862) (lf 17114325151) (lf 17114325151)) (node (lf 7047258149) (lf 8707601874500905631764) (lf 7047258149) (lf 7047258149)) (lf 3178801))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 57728185999397) (lf 9372026945722454507560) (lf 57728185999397) (lf 57728185999397)) (node (lf 121509793800333) (lf 1071972721602969648) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135039063399366860) (lf 8707718976887310499876) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 43431850270727) (lf 123158390063200) (lf 43431850270727) (lf 43431850270727)) (node (lf 16040583335) (lf 1080987068354396256) (lf 16040583335) (lf 16040583335)) (node (lf 1777875) (lf 792708304966385672) (lf 1777875) (lf 1777875)) (node (lf 9298262528114529304756) (lf 8560172060188781084734) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 99516071190675) (lf 927847086018904080) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802505322675) (lf 1004393985495842824) (lf 135802505322675) (lf 135802505322675)) (node (lf 16980386013) (lf 9002776796880513089548) (lf 16980386013) (lf 16980386013)) (lf 3162371)) (node (node (lf 8191210140077751713934) (lf 864783498035396638) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115943859833552900) (lf 122607358967856) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 1062939682751217700) (lf 15369543845) (lf 15369543845)) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 1351843) (lf 1008911880251244574) (lf 1351843) (lf 1351843)) (node (lf 15503843527) (lf 950356289404665892) (lf 15503843527) (lf 15503843527)) (node (lf 13282128667113555558440) (lf 96767761317936) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 110511187370117) (lf 138551552573464) (lf 110511187370117) (lf 110511187370117)) (node (lf 1044931881915941000) (lf 138551888347208) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 53331750412365) (lf 1071984269629177960) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913489) (lf 8707908129171172032550) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9346855575561) (lf 954873085252239432) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174686353) (lf 138552291098702) (lf 16174686353) (lf 16174686353)) (node (lf 5973286937) (lf 6051171644292049518604) (lf 5973286937) (lf 5973286937)) (lf 8523833451)) (node (node (lf 10671546515) (lf 1135039057157292048) (lf 10671546515) (lf 10671546515)) (node (lf 138001528610987) (lf 116009215295500) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101272225) (lf 8781713105571002810380) (lf 15101272225) (lf 15101272225)) (lf 3391763))) (node (node (node (lf 4630683653) (lf 3309929) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912192706764834) (lf 1144013272673927208) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 128106595147913) (lf 1071979318001647654) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 129753110380624) (lf 7449976939) (lf 7449976939))) (node (node (lf 9597722763) (lf 878301994170105896) (lf 9597722763) (lf 9597722763)) (node (lf 7315218445) (lf 138550948839478) (lf 7315218445) (lf 7315218445)) (node (lf 53331750363153) (lf 666607517010395144) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194289) (lf 8560172049193664806954) (lf 16175194289) (lf 16175194289))) (node (node (lf 97316511015053) (lf 138554572824688) (lf 97316511015053) (lf 97316511015053)) (node (lf 102816619585683) (lf 8855365006862502707272) (lf 102816619585683) (lf 102816619585683)) (node (lf 679963) (lf 882793497290637324) (lf 679963) (lf 679963)) (lf 1139548161054703836)) (node (node (lf 972865490711134356) (lf 864791194214252568) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 106115691372703) (lf 1062972117002059788) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892515) (lf 882783597659455502) (lf 1892515) (lf 1892515)) (lf 3162407))) (node (node (node (lf 2617368583) (lf 3195253) (lf 2617368583) (lf 2617368583)) (node (lf 22542605918217) (lf 8265042157312772997160) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162629) (lf 950357389721616432) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091627) (lf 8707628904894762926116) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112709673787531) (lf 107214867447862) (lf 112709673787531) (lf 112709673787531)) (node (lf 12819243175) (lf 109964049203272) (lf 12819243175) (lf 12819243175)) (node (lf 134705007206549) (lf 8707601867903835865096) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549875) (lf 1062946276331094064) (lf 16980549875) (lf 16980549875))) (node (node (lf 10134659219) (lf 1008905282241953808) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 1144052857642664014) (lf 1499191) (lf 1499191)) (node (lf 1663131) (lf 6272640659568023879692) (lf 1663131) (lf 1663131)) (lf 2089153)) (node (node (lf 10551960982613777399830) (lf 7822320290746845429784) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575585) (lf 950352989795991572) (lf 12953575585) (lf 12953575585)) (node (lf 7852564549) (lf 81369229623316) (lf 7852564549) (lf 7852564549)) (lf 3277107))) (node (node (node (lf 40134926016521) (lf 98966986424336) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727649128457) (lf 138550680387638) (lf 57727649128457) (lf 57727649128457)) (node (lf 990904631520952460) (lf 116011630624824) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13503584177088541573198) (lf 1044925280483409956) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 87420906365067) (lf 139651064479870) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071961176731369638) (lf 918844288031883336) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1777815) (lf 8707655911099364409352) (lf 1777815) (lf 1777815)) (node (lf 2089207) (lf 1071964470836330564) (lf 2089207) (lf 2089207))) (node (node (lf 117108257235077) (lf 138551351181328) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802505322663) (lf 1004399483054063624) (lf 135802505322663) (lf 135802505322663)) (node (lf 1135030266232471756) (lf 8560081960708442816524) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3252619)) (node (node (lf 106113677910161) (lf 105565197156382) (lf 106113677910161) (lf 106113677910161)) (node (lf 125908377215173) (lf 116011631378500) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986864231) (lf 91270203179046) (lf 7986864231) (lf 7986864231)) (lf 3342661))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 155653) (lf 155653)) (node (lf 123708011454617) (lf 7600878300367170224158) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670172896167502018) (lf 127558315409512) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257831) (lf 801734202898137130) (lf 15638257831) (lf 15638257831))) (node (node (lf 79791760605869319544422404) (lf 1008913528579162128) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318121824393) (lf 109964049154120) (lf 97318121824393) (lf 97318121824393)) (node (lf 61028331806735) (lf 122608297836606) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175194319) (lf 8781713118765142343716) (lf 16175194319) (lf 16175194319))) (node (node (lf 113809185431687) (lf 116561118781524) (lf 113809185431687) (lf 113809185431687)) (node (lf 1450033) (lf 138551888445512) (lf 1450033) (lf 1450033)) (node (lf 2023647) (lf 7231979435594699227144) (lf 2023647) (lf 2023647)) (node (lf 17114783975) (lf 1099008059235991632) (lf 17114783975) (lf 17114783975))) (node (node (lf 954862087250813074) (lf 1135017066924408848) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1107989974220062870) (lf 74772361379848) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1843423) (lf 76971183112204) (lf 1843423) (lf 1843423)) (lf 3449251))) (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (node (lf 10773348921001831055364) (lf 1135019266887221278) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57729259987013) (lf 1044957720103157796) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608430249) (lf 1062947379332612146) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 110512261243017) (lf 107214867251230) (lf 110512261243017) (lf 110512261243017)) (node (lf 15771984011) (lf 138552291000398) (lf 15771984011) (lf 15771984011)) (node (lf 44535523123217) (lf 6051162634893771505672) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129722499121) (lf 8560081977201117233194) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44533509398543) (lf 138552156905548) (lf 44533509398543) (lf 44533509398543)) (node (lf 1466419) (lf 1144030866470584404) (lf 1466419) (lf 1466419)) (node (lf 15101272265) (lf 720657313635139596) (lf 15101272265) (lf 15101272265)) (lf 17114816755)) (node (node (lf 1253401) (lf 864783497632743448) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078618) (lf 950352989259120652) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 942187) (lf 87970460336142) (lf 942187) (lf 942187)) (lf 3440925))) (node (node (node (lf 13221568645) (lf 3211631) (lf 13221568645) (lf 13221568645)) (node (lf 11342766215) (lf 1135007172930224168) (lf 11342766215) (lf 11342766215)) (node (lf 8560262138234951729288) (lf 950363986388828202) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 6272640672762163413028) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 927833893154439208) (lf 11476787339) (lf 11476787339)) (node (lf 892977) (lf 954868686333313078) (lf 892977) (lf 892977)) (node (lf 696403) (lf 87970057486344) (lf 696403) (lf 696403)) (node (lf 1085498367919587504) (lf 8781713122063677227050) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 97316510998665) (lf 864777999537651728) (lf 97316510998665) (lf 97316510998665)) (node (lf 8929061900174174208146) (lf 1144052857240010824) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1810643) (lf 1098966279404814348) (lf 1810643) (lf 1810643)) (lf 14093884494345342271550)) (node (node (lf 253979) (lf 900822190256619544) (lf 253979) (lf 253979)) (node (lf 105015911309471) (lf 950352989393338382) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990819) (lf 765699907515662356) (lf 1990819) (lf 1990819)) (lf 3326247))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174537) (lf 1135019267558309928) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827885064449117683724) (lf 1004410480854859824) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104396091597) (lf 792723699739787300) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112159850864778) (lf 138551552819254) (lf 112159850864778) (lf 112159850864778)) (node (lf 16040468623) (lf 131954281758832) (lf 16040468623) (lf 16040468623)) (node (lf 9002984002601856041108) (lf 8560036922513145774088) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980549845) (lf 9003074054247129382960) (lf 16980549845) (lf 16980549845))) (node (node (lf 12013756563) (lf 1135007171319611408) (lf 12013756563) (lf 12013756563)) (node (lf 31339772698647) (lf 1144052859924365424) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321741) (lf 765688906225369100) (lf 6510321741) (lf 6510321741)) (lf 2072769)) (node (node (lf 105014166282395) (lf 8855392002071987912728) (lf 105014166282395) (lf 105014166282395)) (node (lf 1630403) (lf 1098994317488193556) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 765702107344224292) (lf 15638241477) (lf 15638241477)) (lf 3227961)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539279) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008911880453079184) (lf 105565599809566) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1630279) (lf 130856850292846) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1044928582776586282) (lf 15503777959) (lf 15503777959))) (node (node (lf 92919001325703) (lf 878301993096364056) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104984289445) (lf 123158188687456) (lf 128104984289445) (lf 128104984289445)) (node (lf 100949364644900102929432590) (lf 116011630723140) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 8560081975002093977638) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671480971) (lf 131954483134576) (lf 10671480971) (lf 10671480971)) (node (lf 62125695639569) (lf 1008918479602712652) (lf 62125695639569) (lf 62125695639569)) (node (lf 2023575) (lf 8707745983091911983112) (lf 2023575) (lf 2023575)) (lf 2023657)) (node (node (lf 2080579607) (lf 1135019265947697168) (lf 2080579607) (lf 2080579607)) (node (lf 171527639580712) (lf 1044951121154342920) (lf 171527639580712) (lf 171527639580712)) (node (lf 1843297) (lf 882782498147827724) (lf 1843297) (lf 1843297)) (lf 3326217))) (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 810740302977712260) (lf 1135039058096816158) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 57730333745221) (lf 950352991003951142) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108474212521) (lf 130852622024760) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7379454317793297612932) (lf 954870333990141982) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288686605) (lf 1144037462735044704) (lf 3288686605) (lf 3288686605)) (node (lf 53331750395977) (lf 630578719991365640) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488242360368) (lf 882798990016839722) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 44533509398537) (lf 1080980471888609364) (lf 44533509398537) (lf 44533509398537)) (node (lf 1378164161560985618) (lf 138554572800112) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 14564270233) (lf 8707529812508821061644) (lf 14564270233) (lf 14564270233)) (lf 16846250171)) (node (node (lf 10330573028832560988168) (lf 105565197107224) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564735) (lf 950357387305697292) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 8560027918612425900046) (lf 1925349) (lf 1925349)) (lf 3473695))) (node (node (node (lf 11074183301) (lf 3342703) (lf 11074183301) (lf 11074183301)) (node (lf 12282290311) (lf 918839888374759464) (lf 12282290311) (lf 12282290311)) (node (lf 5302231115) (lf 122606955659306) (lf 5302231115) (lf 5302231115)) (node (lf 16040943787) (lf 8560036937906308562980) (lf 16040943787) (lf 16040943787))) (node (node (lf 7453250302387237781643) (lf 12886376483) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7315169293) (lf 1135017069474545718) (lf 7315169293) (lf 7315169293)) (node (lf 1990867) (lf 6125057697579801018376) (lf 1990867) (lf 1990867)) (node (lf 16443662515) (lf 1062946276330897456) (lf 16443662515) (lf 16443662515))) (node (node (lf 720655664502898824) (lf 7527028265980833103888) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134702322573461) (lf 8855446073854818779212) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827019) (lf 738667308461096972) (lf 1827019) (lf 1827019)) (lf 17114718399)) (node (node (lf 12550627475) (lf 918839887301017624) (lf 12550627475) (lf 12550627475)) (node (lf 140200551866527) (lf 122605076414478) (lf 140200551866527) (lf 140200551866527)) (node (lf 7315726437) (lf 1044923084413141012) (lf 7315726437) (lf 7315726437)) (lf 3309867))) (node (node (node (lf 11208417415) (lf 3416479) (lf 11208417415) (lf 11208417415)) (node (lf 26940786647049) (lf 1135023665604886568) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713566560397) (lf 1044957720908464176) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994218402152652) (lf 90165322645540) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 17043571204107) (lf 109964250529864) (lf 17043571204107) (lf 17043571204107)) (node (lf 12819193999) (lf 138552156831820) (lf 12819193999) (lf 12819193999)) (node (lf 974919) (lf 765686708812726280) (lf 974919) (lf 974919)) (node (lf 16443416757) (lf 1062977062656868408) (lf 16443416757) (lf 16443416757))) (node (node (lf 5704458261) (lf 1144016569598197776) (lf 5704458261) (lf 5704458261)) (node (lf 93696104730988573316399126) (lf 116009215262728) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 761933) (lf 8560054939110678544396) (lf 761933) (lf 761933)) (lf 1974465)) (node (node (lf 8191210140627843104918) (lf 9372026936926361485336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926090784102505085681668) (lf 116009886548010) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676901) (lf 882795697656070180) (lf 15906676901) (lf 15906676901)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 319523) (lf 918839887703670814) (lf 319523) (lf 319523)) (node (lf 13893181639) (lf 950352990869733412) (lf 13893181639) (lf 13893181639)) (node (lf 13282160193960349040712) (lf 801737501433020464) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 92918464454789) (lf 954852741401444376) (lf 92918464454789) (lf 92918464454789)) (node (lf 1044931881915957412) (lf 918844287226576968) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1071978770998018190) (lf 130856044576848) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129856946281) (lf 1062940778772758566) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892837519) (lf 139651064529022) (lf 13892837519) (lf 13892837519)) (node (lf 16174686377) (lf 954876383585796174) (lf 16174686377) (lf 16174686377)) (node (lf 5973385241) (lf 1098953083654373384) (lf 5973385241) (lf 5973385241)) (lf 135256306680024)) (node (node (lf 10671562903) (lf 1135023663994273808) (lf 10671562903) (lf 10671562903)) (node (lf 105015911276699) (lf 1071979315988381704) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401457348688) (lf 1071933684510752780) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375377))) (node (node (node (lf 2483134469) (lf 3309923) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682161262724) (lf 954862088324022312) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99135164195684672269221896) (lf 1004407181648838694) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638012073) (lf 1071961175657136190) (lf 15638012073) (lf 15638012073))) (node (node (lf 1006739467) (lf 138549068849182) (lf 1006739467) (lf 1006739467)) (node (lf 7315218469) (lf 900822192269885494) (lf 7315218469) (lf 7315218469)) (node (lf 53331750395921) (lf 7231763262812585050120) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192107185) (lf 1071950177184972842) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10035389090457605734408) (lf 1080987068958376032) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 102816485367955) (lf 8265060189303468556360) (lf 102816485367955) (lf 102816485367955)) (node (lf 761883) (lf 792721504743063564) (lf 761883) (lf 761883)) (lf 16980549869)) (node (node (lf 119307817394325) (lf 1008905282778824728) (lf 119307817394325) (lf 119307817394325)) (node (lf 12953575611) (lf 116007872626700) (lf 12953575611) (lf 12953575611)) (node (lf 1925351) (lf 792711605111881742) (lf 1925351) (lf 1925351)) (lf 3195173))) (node (node (node (lf 1006706695) (lf 3482023) (lf 1006706695) (lf 1006706695)) (node (lf 1384489) (lf 1080969474960392232) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 1071972721200316458) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 7010528450110397169700) (lf 1941613) (lf 1941613))) (node (node (lf 5167521805) (lf 131954483036272) (lf 5167521805) (lf 5167521805)) (node (lf 12819243179) (lf 1135023666544410678) (lf 12819243179) (lf 12819243179)) (node (lf 102762974726248130400632900) (lf 7231862342004387381256) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 8560172052492199690288) (lf 2007157) (lf 2007157))) (node (node (lf 792721505079361672) (lf 105565197041680) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 134152566751380) (lf 1135023668155023438) (lf 134152566751380) (lf 134152566751380)) (node (lf 2056403) (lf 8560027917512914272268) (lf 2056403) (lf 2056403)) (lf 17114833089)) (node (node (lf 1279072873453092876) (lf 1080969473886650392) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 9371810785588751548574) (lf 1062972117136277518) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7852630117) (lf 6494019607249497178132) (lf 7852630117) (lf 7852630117)) (lf 3162419))) (node (node (node (lf 13745036271621) (lf 3473791) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727112224777) (lf 1144052855092527144) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886822541) (lf 1071979318672736304) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 882795692287361060) (lf 1957999) (lf 1957999))) (node (node (lf 43432789811215) (lf 131954483085424) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040386703) (lf 138553499009120) (lf 16040386703) (lf 16040386703)) (node (lf 1827033) (lf 7231916385199915925512) (lf 1827033) (lf 1827033)) (node (lf 2023543) (lf 1044939574134571070) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235091) (lf 954868683783176208) (lf 117108257235091) (lf 117108257235091)) (node (lf 100617327796375) (lf 950352988990685192) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832804045) (lf 792710503989641228) (lf 14832804045) (lf 14832804045)) (lf 3187075)) (node (node (lf 88521357598865) (lf 7379454321087469649950) (lf 88521357598865) (lf 88521357598865)) (node (lf 117111747322053) (lf 122607493185586) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003074085041038983332) (lf 765703206855852070) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3227973)))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 1080969474289303582) (lf 1368227) (lf 1368227)) (node (lf 13893165191) (lf 1004399484933111844) (lf 13893165191) (lf 13893165191)) (node (lf 16175145191) (lf 1044931881311469616) (lf 16175145191) (lf 16175145191))) (node (node (lf 110512261111941) (lf 1144021517937393688) (lf 110512261111941) (lf 110512261111941)) (node (lf 1400875) (lf 1144024268595511368) (lf 1400875) (lf 1400875)) (node (lf 62127843434573) (lf 1071986467847127148) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913457) (lf 792726996664057898) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 26939175854093) (lf 1080973874818842696) (lf 26939175854093) (lf 26939175854093)) (node (lf 106114751733905) (lf 1144027567935701070) (lf 106114751733905) (lf 106114751733905)) (node (lf 15101272277) (lf 6272532573176966791180) (lf 15101272277) (lf 15101272277)) (lf 17114833147)) (node (node (lf 12282159251) (lf 1144052853481914384) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 122606285062156) (lf 102816351084699) (lf 102816351084699)) (node (lf 1013431976714764448) (lf 9003074034455920082956) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3178773))) (node (node (node (lf 4630814725) (lf 3342697) (lf 4630814725) (lf 4630814725)) (node (lf 10847144904496058220550) (lf 864791195287994408) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595131529) (lf 950356289807319082) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 130852622024784) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403029131) (lf 107214867333160) (lf 10403029131) (lf 10403029131)) (node (lf 401445) (lf 1144016572148334646) (lf 401445) (lf 401445)) (node (lf 62127843385361) (lf 738678308946083848) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175177961) (lf 8707746001783609655338) (lf 16175177961) (lf 16175177961))) (node (node (lf 88520417992841) (lf 139654889758846) (lf 88520417992841) (lf 88520417992841)) (node (lf 133603213631667) (lf 1135023667752370248) (lf 133603213631667) (lf 133603213631667)) (node (lf 1007691) (lf 87970326118412) (lf 1007691) (lf 1007691)) (lf 2089087)) (node (node (lf 972861642219094152) (lf 7379517368183718068248) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575583) (lf 1098994316951322636) (lf 12953575583) (lf 12953575583)) (node (lf 1990891) (lf 1044913185855504398) (lf 1990891) (lf 1990891)) (lf 3211559))) (node (node (node (lf 4764852231) (lf 3228021) (lf 4764852231) (lf 4764852231)) (node (lf 57727112241189) (lf 8855337967672552390696) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 116010288349232) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873101) (lf 8781415881189735350308) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112709673787525) (lf 107215270101046) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879637135) (lf 112163072458828) (lf 11879637135) (lf 11879637135)) (node (lf 134704470204565) (lf 6272640657369000624136) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662549) (lf 1071953475720052784) (lf 16443662549) (lf 16443662549))) (node (node (lf 10403094675) (lf 138550545874960) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930803) (lf 1135030265627541588) (lf 34638441930803) (lf 34638441930803)) (node (lf 2056347) (lf 6494001588452941152268) (lf 2056347) (lf 2056347)) (lf 17114734785)) (node (node (lf 10551960982613777399822) (lf 1135017067461279768) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953460897) (lf 116008409301012) (lf 12953460897) (lf 12953460897)) (node (lf 7852564517) (lf 8781532965983954173972) (lf 7852564517) (lf 7852564517)) (lf 3359031))) (node (node (node (lf 40134926082057) (lf 102265521307664) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999369) (lf 1144014372990861366) (lf 57728185999369) (lf 57728185999369)) (node (lf 1062962225558880396) (lf 127557509644344) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13503584177088541540430) (lf 1062939679261327396) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 9731956875) (lf 109964250579016) (lf 9731956875) (lf 9731956875)) (node (lf 1071953479747289230) (lf 927851487286640712) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1728711) (lf 801715505831755784) (lf 1728711) (lf 1728711)) (node (lf 2023655) (lf 8707908145663846449220) (lf 2023655) (lf 2023655))) (node (node (lf 117110136316053) (lf 1144019868133081104) (lf 117110136316053) (lf 117110136316053)) (node (lf 855784546461073558) (lf 116007603994632) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 794719) (lf 8707655913298387664908) (lf 794719) (lf 794719)) (lf 3260675)) (node (node (lf 123705863954577) (lf 1008905283181477918) (lf 123705863954577) (lf 123705863954577)) (node (lf 117111478853765) (lf 122608701145156) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927719) (lf 1044926383753330726) (lf 7449927719) (lf 7449927719)) (lf 3424585))))) (node (node (node (node (node (lf 286725) (lf 3359055) (lf 286725) (lf 286725)) (node (lf 864779649745617040) (lf 8855256897381701435422) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8412634141899923931268) (lf 129756533358700) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 93469226237994) (lf 16040911047) (lf 16040911047))) (node (node (lf 84122371432583) (lf 138551552507920) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104984289447) (lf 112163072409676) (lf 128104984289447) (lf 128104984289447)) (node (lf 100949364644900102929465414) (lf 1044957721847988286) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718443) (lf 6494019617145101828134) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671497359) (lf 116561320345684) (lf 10671497359) (lf 10671497359)) (node (lf 3288670225) (lf 1144024269400817736) (lf 3288670225) (lf 3288670225)) (node (lf 1826967) (lf 855758701360300040) (lf 1826967) (lf 1826967)) (node (lf 17114783927) (lf 8781713156148537688168) (lf 17114783927) (lf 17114783927))) (node (node (lf 954862087049461892) (lf 7600977371862391160848) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653868811560468630) (lf 116007604191240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827023) (lf 1062926485121597452) (lf 1827023) (lf 1827023)) (lf 3178761))) (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 99517145063557) (lf 1135020366398865438) (lf 99517145063557) (lf 99517145063557)) (node (lf 40136939708425) (lf 1062965521542905892) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175145189) (lf 10738073656) (lf 16175145189) (lf 16175145189))) (node (node (lf 6198790635083801870468) (lf 105564056305694) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1053944578863022218) (lf 1080980470881976404) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62128917192783) (lf 6272523563778688778248) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 8707655929791062081578) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 26939175837705) (lf 1144026468625399884) (lf 26939175837705) (lf 26939175837705)) (node (lf 1378131176212152338) (lf 1080987068757049440) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 1843417) (lf 6272559594774731063308) (lf 1843417) (lf 1843417)) (lf 17114816747)) (node (node (lf 31337759285257) (lf 7379454317788934766616) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998013082) (lf 1004396184787566604) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 942115) (lf 1062937482520002574) (lf 942115) (lf 942115)) (lf 3359007))) (node (node (node (lf 10000375941) (lf 3244399) (lf 10000375941) (lf 10000375941)) (node (lf 15503532199) (lf 105565599891496) (lf 15503532199) (lf 15503532199)) (node (lf 1044953874296258696) (lf 1004407181917274154) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15906726059) (lf 6494001601647080685604) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624270987) (lf 1080971124227833896) (lf 13624270987) (lf 13624270987)) (node (lf 7315267597) (lf 1008911881861857334) (lf 7315267597) (lf 7315267597)) (node (lf 679955) (lf 87970057682952) (lf 679955) (lf 679955)) (node (lf 8255348851) (lf 8707664940288851722288) (lf 8255348851) (lf 8255348851))) (node (node (lf 97317584773261) (lf 1134993977179881488) (lf 97317584773261) (lf 97317584773261)) (node (lf 8929061901273685835922) (lf 8265069198701746569292) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810635) (lf 6125057699778824273932) (lf 1810635) (lf 1810635)) (lf 17114816751)) (node (node (lf 10671579283) (lf 954865385785163800) (lf 10671579283) (lf 10671579283)) (node (lf 140200551866551) (lf 1004396184921784334) (lf 140200551866551) (lf 140200551866551)) (node (lf 1597603) (lf 792721505279934484) (lf 1597603) (lf 1597603)) (lf 3162411))) (node (node (node (lf 10134610055) (lf 3449251) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999399) (lf 8265069178910537269288) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344827939109294114947084) (lf 116010288545840) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590605) (lf 8560081973902582349860) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112159649513604) (lf 1144021519950659638) (lf 112159649513604) (lf 112159649513604)) (node (lf 12819194023) (lf 16913006778) (lf 12819194023) (lf 12819194023)) (node (lf 9003002017000365523092) (lf 8707610875103090622472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549813) (lf 104458973855800) (lf 16980549813) (lf 16980549813))) (node (node (lf 7748434236364146507923) (lf 9371765723749927010320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508519) (lf 950336496316022792) (lf 65424767508519) (lf 65424767508519)) (node (lf 794717) (lf 7010528436916257636364) (lf 794717) (lf 794717)) (lf 16980517089)) (node (node (lf 88521357582479) (lf 1135023664531144728) (lf 88521357582479) (lf 88521357582479)) (node (lf 1663171) (lf 116009483894820) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 792723705108496420) (lf 15638241445) (lf 15638241445)) (lf 3277113)))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624741008) (lf 138550948642846) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 5302198343) (lf 134154579869812) (lf 5302198343) (lf 5302198343)) (node (lf 9076870068535266164902) (lf 1062942981286101034) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110511187370119) (lf 107214867202072) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447385737) (lf 131954281709680) (lf 128104447385737) (lf 128104447385737)) (node (lf 1071978770998051014) (lf 1062965523690389572) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17114718415) (lf 8707655927592038826022) (lf 17114718415) (lf 17114718415))) (node (node (lf 13892706443) (lf 16913006755) (lf 13892706443) (lf 13892706443)) (node (lf 1369155862660448272) (lf 1080976073640771660) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 9076798002143725928598) (lf 1044909887320621064) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2007273)) (node (node (lf 3691192343) (lf 8265069165716397735952) (lf 3691192343) (lf 3691192343)) (node (lf 171527639580696) (lf 1044957718224109576) (lf 171527639580696) (lf 171527639580696)) (node (lf 12986944728738600517712) (lf 8707745985290935238668) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211535))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 1026919682362613922) (lf 1144052854421438494) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 57729259970569) (lf 950356289538883622) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145161) (lf 104464342712382) (lf 16175145161) (lf 16175145161))) (node (node (lf 7379454317793767399558) (lf 1080971123556745246) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7315267627) (lf 138554572701808) (lf 7315267627) (lf 7315267627)) (node (lf 62127843418185) (lf 8707493781512778776584) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312604388730732592) (lf 93463857528874) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10035389073414974177288) (lf 138552693514324) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 102816619602099) (lf 1144046259633373296) (lf 102816619602099) (lf 102816619602099)) (node (lf 1777817) (lf 738678309214519308) (lf 1777817) (lf 1777817)) (lf 9372081034555501134010)) (node (node (lf 88520954929301) (lf 900818891721736216) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823216672799) (lf 116007872430092) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990885) (lf 8707601871202370748430) (lf 1990885) (lf 1990885)) (lf 3490079))) (node (node (node (lf 13221666949) (lf 3375473) (lf 13221666949) (lf 13221666949)) (node (lf 15503646887) (lf 927847087629516840) (lf 15503646887) (lf 15503646887)) (node (lf 13893214411) (lf 1044951123436044330) (lf 13893214411) (lf 13893214411)) (node (lf 16846250155) (lf 8707610890496253411364) (lf 16846250155) (lf 16846250155))) (node (node (lf 1155085) (lf 12886376611) (lf 1155085) (lf 1155085)) (node (lf 892941) (lf 1135019268497834038) (lf 892941) (lf 892941)) (node (lf 1728659) (lf 6272631650169745866760) (lf 1728659) (lf 1728659)) (node (lf 16577880243) (lf 855780691592855600) (lf 16577880243) (lf 16577880243))) (node (node (lf 792713258540826760) (lf 8264898028930557345808) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 134702322458773) (lf 1144052857508446284) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056415) (lf 7010501415318493364236) (lf 2056415) (lf 2056415)) (lf 9408965512754617893054)) (node (node (lf 12550627467) (lf 927847086555775000) (lf 12550627467) (lf 12550627467)) (node (lf 12819292319) (lf 1004407180038225934) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 1062937482922655764) (lf 7852597349) (lf 7852597349)) (lf 3326251))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128485) (lf 1135030262674751528) (lf 57727649128485) (lf 57727649128485)) (node (lf 130305886871693) (lf 1062965522348212272) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135039063399416012) (lf 1044925280483213348) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 43431850270731) (lf 112163273785420) (lf 43431850270731) (lf 43431850270731)) (node (lf 16040583339) (lf 1144027567533047886) (lf 16040583339) (lf 16040583339)) (node (lf 581655) (lf 8560054936911655288840) (lf 581655) (lf 581655)) (node (lf 139104664461493) (lf 1071986461069115448) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5704425477) (lf 900825488254631952) (lf 5704425477) (lf 5704425477)) (node (lf 105015642841255) (lf 122606285029384) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305045) (lf 8707628891700623392780) (lf 15101305045) (lf 15101305045)) (lf 1843393)) (node (node (lf 8191210140627843104910) (lf 1144052854018785304) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926681079912863791333380) (lf 122606956314666) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 90170691551268) (lf 16443547845) (lf 16443547845)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (node (lf 352291) (lf 927847086958428190) (lf 352291) (lf 352291)) (node (lf 15503794375) (lf 1004396186398179364) (lf 15503794375) (lf 15503794375)) (node (lf 13282160193960349040680) (lf 96767761121328) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 110510650499205) (lf 954870333587488792) (lf 110510650499205) (lf 110510650499205)) (node (lf 8560081976655523119240) (lf 927851486481334344) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8781650092016033906830) (lf 130856849883216) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946257) (lf 1044926379995037734) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7600770206283894702214) (lf 918844288233209928) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12953460881) (lf 1008919579114340430) (lf 12953460881) (lf 12953460881)) (node (lf 6510288969) (lf 8707908112678497615880) (lf 6510288969) (lf 6510288969)) (lf 2056315)) (node (node (lf 10268893319) (lf 8855446040869469945872) (lf 10268893319) (lf 10268893319)) (node (lf 138001528610995) (lf 1004380791624548364) (lf 138001528610995) (lf 138001528610995)) (node (lf 1585320401457315920) (lf 1098955282677628940) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457297))) (node (node (node (lf 4630618117) (lf 3178857) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 1080962877890625576) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 1044957720237375526) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8855486620552901755048) (lf 107762877595716) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2885787659) (lf 138551552622622) (lf 2885787659) (lf 2885787659)) (node (lf 352269) (lf 927843790034157622) (lf 352269) (lf 352269)) (node (lf 62127843418129) (lf 639585919246123016) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194345) (lf 8707718980185845383210) (lf 16175194345) (lf 16175194345))) (node (node (lf 79724190736521) (lf 138553499082848) (lf 79724190736521) (lf 79724190736521)) (node (lf 133603213615283) (lf 8855355999663247949896) (lf 133603213615283) (lf 133603213615283)) (node (lf 680011) (lf 87970325921804) (lf 680011) (lf 680011)) (lf 16980549853)) (node (node (lf 720660063086346376) (lf 138550545940504) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115691405471) (lf 122604942393356) (lf 106115691405471) (lf 106115691405471)) (node (lf 1990887) (lf 8707655914397899292686) (lf 1990887) (lf 1990887)) (lf 3309861))) (node (node (node (lf 2617319431) (lf 3506545) (lf 2617319431) (lf 2617319431)) (node (lf 26940786663461) (lf 138551351377960) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634004080183119200394) (lf 1071979318270083114) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584194637) (lf 765702101975515172) (lf 7584194637) (lf 7584194637))) (node (node (lf 5167521805) (lf 16913031348) (lf 5167521805) (lf 5167521805)) (node (lf 11879669903) (lf 1135039059707428918) (lf 11879669903) (lf 11879669903)) (node (lf 102762089264516544363790356) (lf 738665111048454152) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 204517015437412) (lf 8707746005082144538672) (lf 204517015437412) (lf 204517015437412))) (node (node (lf 3422724115) (lf 900818891184865296) (lf 3422724115) (lf 3422724115)) (node (lf 1098977826827436180) (lf 8855446074954330406990) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728667) (lf 8707601870102859120652) (lf 1728667) (lf 1728667)) (lf 2089201)) (node (node (lf 1302559) (lf 138551351246872) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 116009215361044) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315693637) (lf 8707628896098669903892) (lf 7315693637) (lf 7315693637)) (lf 3195187))) (node (node (node (lf 22541666230281) (lf 3506559) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339370061833) (lf 105565331554358) (lf 31339370061833) (lf 31339370061833)) (node (lf 130306960629901) (lf 1062965522482430002) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826572574799) (lf 8560172045895129923620) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9961593089371192508422) (lf 16912957603) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040583311) (lf 138554572750960) (lf 16040583311) (lf 16040583311)) (node (lf 1777863) (lf 792708306576998408) (lf 1777863) (lf 1777863)) (node (lf 8523800631) (lf 1062953972912488510) (lf 8523800631) (lf 8523800631))) (node (node (lf 117110136283283) (lf 1008911879311720464) (lf 117110136283283) (lf 117110136283283)) (node (lf 135801968418983) (lf 792708306778325000) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353237) (lf 7231916387398939181068) (lf 16980353237) (lf 16980353237)) (lf 3195139)) (node (node (lf 106113677910169) (lf 8855193846986918133790) (lf 106113677910169) (lf 106113677910169)) (node (lf 125907840344261) (lf 14966587448) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 792724804620124198) (lf 7449944167) (lf 7449944167)) (lf 3260741)))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 138551351296030) (lf 1400995) (lf 1400995)) (node (lf 15503777927) (lf 122606552809508) (lf 15503777927) (lf 15503777927)) (node (lf 132506789404841) (lf 1062946279820984368) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 92919001391241) (lf 878294296917508126) (lf 92919001391241) (lf 92919001391241)) (node (lf 1342130965958639626) (lf 1008918478797406284) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 44535523155985) (lf 1099008065611399276) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856716849) (lf 7010555475006696325162) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 44531361898509) (lf 138551888470088) (lf 44531361898509) (lf 44531361898509)) (node (lf 132503030800529) (lf 1008922877649223764) (lf 132503030800529) (lf 132503030800529)) (node (lf 14564368585) (lf 6493893502061884063756) (lf 14564368585) (lf 14564368585)) (lf 16980599027)) (node (node (lf 10671546503) (lf 864778000074522648) (lf 10671546503) (lf 10671546503)) (node (lf 138001260109995) (lf 950349690724188172) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 765699907113009166) (lf 843877) (lf 843877)) (lf 3408153))) (node (node (node (lf 9463472261) (lf 3195245) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 7527091329569755938856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1044953874296258756) (lf 1004399485335765034) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7449960491) (lf 1062977066146562152) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476770955) (lf 105564391890984) (lf 11476770955) (lf 11476770955)) (node (lf 3288637453) (lf 900825490804768822) (lf 3288637453) (lf 3288637453)) (node (lf 62128917192721) (lf 747685508200841224) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057856689) (lf 1044928579018293290) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 97316511015049) (lf 864774701002719248) (lf 97316511015049) (lf 97316511015049)) (node (lf 6863008549520194945170) (lf 8855446071655795523656) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 614427) (lf 1044923083876270092) (lf 614427) (lf 614427)) (lf 14093884496544902529118)) (node (node (lf 972865490711134344) (lf 7527091320773662916632) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 17114341567) (lf 116009215311886) (lf 17114341567) (lf 17114341567)) (node (lf 1925315) (lf 1062927584633421838) (lf 1925315) (lf 1925315)) (lf 3227943))) (node (node (node (lf 9597689991) (lf 3277173) (lf 9597689991) (lf 9597689991)) (node (lf 31339370061863) (lf 1135017068535021608) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928820162573) (lf 122607358115888) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639757) (lf 792723698129174564) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 79174300680324) (lf 900827140072210486) (lf 79174300680324) (lf 79174300680324)) (node (lf 16040468647) (lf 113262584086606) (lf 16040468647) (lf 16040468647)) (node (lf 9003002018649834406084) (lf 6494001586253917896712) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662517) (lf 8707908134668730171440) (lf 16443662517) (lf 16443662517))) (node (node (lf 12013707411) (lf 837769595913158672) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 1135039061720694868) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956932425629850) (lf 747674509326467084) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17114603713)) (node (node (lf 10551960982613777367054) (lf 1135019266484568088) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115624206496) (lf 950367283447365652) (lf 106115624206496) (lf 106115624206496)) (node (lf 6778560549) (lf 1062930883168305172) (lf 6778560549) (lf 6778560549)) (lf 3424567))) (node (node (node (lf 79790579942186610048679940) (lf 107214867136528) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318121824421) (lf 12886425780) (lf 97318121824421) (lf 97318121824421)) (node (lf 1062970472097464460) (lf 127558314950712) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13503584176538450182222) (lf 1071946878650286116) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 113809185431691) (lf 112163273834572) (lf 113809185431691) (lf 113809185431691)) (node (lf 1071961176731369614) (lf 954873085050912840) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 2023635) (lf 74772159856648) (lf 2023635) (lf 2023635)) (node (lf 2023607) (lf 1062977062656868432) (lf 2023607) (lf 2023607))) (node (node (lf 117110136283269) (lf 7527172381168909221904) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107989974220161190) (lf 122604673761288) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 778319) (lf 8781442889593360089100) (lf 778319) (lf 778319)) (lf 3285391)) (node (node (lf 123708011454623) (lf 138550545989662) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377247941) (lf 14161281104) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040927463) (lf 1062940782262845478) (lf 16040927463) (lf 16040927463)) (lf 3375437))))) (node (node (node (node (node (lf 90119) (lf 3440975) (lf 90119) (lf 90119)) (node (lf 1008894837821472912) (lf 1135007172259135518) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8412670170696942895236) (lf 129757338665068) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 882798996190953514) (lf 16040911015) (lf 16040911015))) (node (node (lf 92918464454791) (lf 878288798956634136) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447402121) (lf 113262584037454) (lf 128104447402121) (lf 128104447402121)) (node (lf 100948774286038799349235726) (lf 1062972120357503038) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943823) (lf 792724797640802342) (lf 16040943823) (lf 16040943823))) (node (node (lf 113810124972175) (lf 123158390112352) (lf 113810124972175) (lf 113810124972175)) (node (lf 7583703081) (lf 927853686309896268) (lf 7583703081) (lf 7583703081)) (node (lf 2023623) (lf 8560145008904202862600) (lf 2023623) (lf 2023623)) (lf 16577781943)) (node (node (lf 954862087250813060) (lf 8265060158517142978576) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339772715033) (lf 74773166686216) (lf 31339772715033) (lf 31339772715033)) (node (lf 2089183) (lf 855760900383555596) (lf 2089183) (lf 2089183)) (lf 3211529))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229469349) (lf 1135023664933797918) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874309) (lf 1062972118612672548) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241481) (lf 127554087092280) (lf 15638241481) (lf 15638241481))) (node (node (lf 7379382255801213173892) (lf 107215269904414) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288686629) (lf 138552693653588) (lf 3288686629) (lf 3288686629)) (node (lf 53331750412305) (lf 6493884492663606050824) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510992464) (lf 8781442906086034505770) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 44531361882121) (lf 138552291123278) (lf 44531361882121) (lf 44531361882121)) (node (lf 1378164161762451490) (lf 138553499058272) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 15101272217) (lf 6493920523659648335884) (lf 15101272217) (lf 15101272217)) (lf 17114816699)) (node (node (lf 10330573011789929414664) (lf 7822176175558769311768) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1126002723126591642) (lf 950356287794053132) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 106994141370981130044981282) (lf 1071944681774759950) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408159))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 100616656707719) (lf 138550948724776) (lf 100616656707719) (lf 100616656707719)) (node (lf 1044953874296242312) (lf 950367284923760682) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16846282987) (lf 747687701855387684) (lf 16846282987) (lf 16846282987))) (node (node (lf 11476885643) (lf 1144021519011135528) (lf 11476885643) (lf 11476885643)) (node (lf 303117) (lf 1080969475899916342) (lf 303117) (lf 303117)) (node (lf 1745107) (lf 1062937482117349384) (lf 1745107) (lf 1745107)) (node (lf 7852679219) (lf 96762392412208) (lf 7852679219) (lf 7852679219))) (node (node (lf 97317584773257) (lf 810740301567426576) (lf 97317584773257) (lf 97317584773257)) (node (lf 99517816152213) (lf 8855365009061525962828) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056413) (lf 6272631652368769122316) (lf 2056413) (lf 2056413)) (lf 17114816703)) (node (node (lf 10671579275) (lf 138550948593688) (lf 10671579275) (lf 10671579275)) (node (lf 12819325087) (lf 1004399483456716814) (lf 12819325087) (lf 12819325087)) (node (lf 8929278100447367282850) (lf 855771900063236116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244331))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241161) (lf 8855364989270316662824) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114897932) (lf 122607358312496) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298240007368016167116) (lf 8707655926492527198244) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112159850864772) (lf 12886425763) (lf 112159850864772) (lf 112159850864772)) (node (lf 11476983951) (lf 139650863153278) (lf 11476983951) (lf 11476983951)) (node (lf 729159) (lf 6494019600652427411464) (lf 729159) (lf 729159)) (node (lf 16443547861) (lf 127550328799288) (lf 16443547861) (lf 16443547861))) (node (node (lf 1220629) (lf 105565599694864) (lf 1220629) (lf 1220629)) (node (lf 34638307680295) (lf 1004379691844468744) (lf 34638307680295) (lf 34638307680295)) (node (lf 6241820749) (lf 7231889365801174908940) (lf 6241820749) (lf 6241820749)) (lf 16980385985)) (node (node (lf 105014166282383) (lf 9371900836136794882072) (lf 105014166282383) (lf 105014166282383)) (node (lf 1613893) (lf 122606553661476) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 90170691354660) (lf 16443613413) (lf 16443613413)) (lf 3326265)))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 1138821) (lf 1138821)) (node (lf 1008911880453030032) (lf 1144016570537721886) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 6912860231) (lf 134155385176180) (lf 6912860231) (lf 6912860231)) (node (lf 1908841) (lf 1071950180540858410) (lf 1908841) (lf 1908841))) (node (node (lf 110512261111943) (lf 107215269855256) (lf 110512261111943) (lf 110512261111943)) (node (lf 128104984289417) (lf 16913006772) (lf 128104984289417) (lf 128104984289417)) (node (lf 999912930287337614) (lf 129756532932688) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9372026984762366017742) (lf 91264834273318) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671480967) (lf 16913031360) (lf 10671480967) (lf 10671480967)) (node (lf 12953460905) (lf 138552156880972) (lf 12953460905) (lf 12953460905)) (node (lf 6510288981) (lf 1062924286098538504) (lf 6510288981) (lf 6510288981)) (lf 2007257)) (node (node (lf 3691241495) (lf 8855364976076177129488) (lf 3691241495) (lf 3691241495)) (node (lf 171527639466008) (lf 1062965519663857672) (lf 171527639466008) (lf 171527639466008)) (node (lf 12986944728738600517712) (lf 1044912086343876620) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293455))) (node (node (node (lf 2483101701) (lf 3539297) (lf 2483101701) (lf 2483101701)) (node (lf 1026913085091496068) (lf 105565197238312) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729796874249) (lf 1004399485067329574) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145129) (lf 1044939577892864062) (lf 16175145129) (lf 16175145129))) (node (node (lf 7379454317793767399556) (lf 138549068587038) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 352293) (lf 139654889635966) (lf 352293) (lf 352293)) (node (lf 44535388905489) (lf 720654014831771656) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192107241) (lf 1044928579018096682) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10035389090457605750796) (lf 138552693776468) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 100617462112403) (lf 139654889734270) (lf 100617462112403) (lf 100617462112403)) (node (lf 761931) (lf 747685508469276684) (lf 761931) (lf 761931)) (lf 16980599029)) (node (node (lf 88520954929289) (lf 918833290231250968) (lf 88520954929289) (lf 88520954929289)) (node (lf 174826577117214) (lf 1004407179904008204) (lf 174826577117214) (lf 174826577117214)) (node (lf 1876163) (lf 765690005736996878) (lf 1876163) (lf 1876163)) (lf 3522847))) (node (node (node (lf 13221798021) (lf 3441009) (lf 13221798021) (lf 13221798021)) (node (lf 15503515783) (lf 954868685393788968) (lf 15503515783) (lf 15503515783)) (node (lf 15772262603) (lf 1062965521945559082) (lf 15772262603) (lf 15772262603)) (node (lf 15772246187) (lf 6494019616045590200356) (lf 15772246187) (lf 15772246187))) (node (node (lf 106507) (lf 12886376515) (lf 106507) (lf 106507)) (node (lf 11068532859376584917004) (lf 1135020368009478198) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 1744981) (lf 6493992579054663139336) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 8707718983484380266544) (lf 16846315699) (lf 16846315699))) (node (node (lf 792721505079378060) (lf 8855193839290336739344) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 99517749035156) (lf 8265096221399022469198) (lf 99517749035156) (lf 99517749035156)) (node (lf 1826971) (lf 7231862344203410636812) (lf 1826971) (lf 1826971)) (lf 2089213)) (node (node (lf 837756402512576650) (lf 954868684320047128) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 17114325175) (lf 122605076611086) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 1071944682177413140) (lf 7047258181) (lf 7047258181)) (lf 3391789))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833158153) (lf 1135039058767904808) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306960629957) (lf 1062972119417978928) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413930598604) (lf 1062939679261130788) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 17043571204103) (lf 116561320296532) (lf 17043571204103) (lf 17043571204103)) (node (lf 16040419471) (lf 138552693702740) (lf 16040419471) (lf 16040419471)) (node (lf 103367511432038938879508502) (lf 8707628889501600137224) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104664330421) (lf 882809985938522174) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10182981044251920580612) (lf 918839886764146704) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015642841239) (lf 1004392885984198664) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305037) (lf 8781415867995595816972) (lf 15101305037) (lf 15101305037)) (lf 1144052859925168320)) (node (node (lf 8191210140627843072142) (lf 6715371534432717832222) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 97926681115941660810297348) (lf 116010289201200) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 1044925284241702948) (lf 16443547813) (lf 16443547813)) (lf 3178821)))) (node (node (node (node (lf 1138823) (lf 3473749) (lf 1138823) (lf 1138823)) (node (lf 417827) (lf 954868684722700318) (lf 417827) (lf 417827)) (node (lf 13490512007) (lf 792723699941113892) (lf 13490512007) (lf 13490512007)) (node (lf 108807456308923179341512744) (lf 882802294725836848) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 92919001325701) (lf 1080971123154092056) (lf 92919001325701) (lf 92919001325701)) (node (lf 1044931881915957384) (lf 1008916279774150728) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 44535523156041) (lf 1062977069569114216) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946225) (lf 1062940778772955174) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1187857) (lf 927851487487967304) (lf 1187857) (lf 1187857)) (node (lf 16174817457) (lf 1080977173152399438) (lf 16174817457) (lf 16174817457)) (node (lf 6510288921) (lf 720654015100207116) (lf 6510288921) (lf 6510288921)) (lf 8523833459)) (node (node (lf 12282175639) (lf 1135030261064138768) (lf 12282175639) (lf 12282175639)) (node (lf 105015911211163) (lf 950340894631034892) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101304993) (lf 8707908114877520871436) (lf 15101304993) (lf 15101304993)) (lf 3522833))) (node (node (node (lf 2483200005) (lf 3211625) (lf 2483200005) (lf 2483200005)) (node (lf 10846928731713944436742) (lf 138550546071592) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 99135754527527676485861384) (lf 1062965521677123622) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925227) (lf 1062957274937262148) (lf 1925227) (lf 1925227))) (node (node (lf 2885804043) (lf 1144021518340046878) (lf 2885804043) (lf 2885804043)) (node (lf 892971) (lf 1008908583326974006) (lf 892971) (lf 892971)) (node (lf 62128917192777) (lf 720657313366704136) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074417) (lf 882798990822244394) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88520417992845) (lf 1144037463741677664) (lf 88520417992845) (lf 88520417992845)) (node (lf 133602810945683) (lf 8265069196502723313736) (lf 133602810945683) (lf 133602810945683)) (node (lf 1007699) (lf 855771899526365196) (lf 1007699) (lf 1007699)) (lf 16980484317)) (node (node (lf 7969714099905612644488) (lf 1144013271600185368) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953575607) (lf 1062965519932293132) (lf 12953575607) (lf 12953575607)) (node (lf 1892547) (lf 1062927584633225230) (lf 1892547) (lf 1892547)) (lf 3326245))) (node (node (node (lf 1543626759) (lf 3178869) (lf 1543626759) (lf 1543626759)) (node (lf 31338833174565) (lf 1144019869743693864) (lf 31338833174565) (lf 31338833174565)) (node (lf 1679437) (lf 1098994318964588586) (lf 1679437) (lf 1679437)) (node (lf 13429734148749317144652) (lf 8560054952304818077732) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 630797) (lf 139651064430718) (lf 630797) (lf 630797)) (node (lf 16040468651) (lf 1144052856032051254) (lf 16040468651) (lf 16040468651)) (node (lf 102762974726248130400632852) (lf 8560027915313891016712) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 204517015322708) (lf 1044931877553176624) (lf 204517015322708) (lf 204517015322708))) (node (node (lf 82814444134824463330082835) (lf 927840488949137424) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134152566636692) (lf 1135030265224888398) (lf 134152566636692) (lf 134152566636692)) (node (lf 2056395) (lf 8781388846397831544844) (lf 2056395) (lf 2056395)) (lf 2089185)) (node (node (lf 10551960965571011592206) (lf 1144019868669952024) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575601) (lf 122606285127700) (lf 12953575601) (lf 12953575601)) (node (lf 7315693605) (lf 8707655917696434176020) (lf 7315693605) (lf 7315693605)) (lf 3227955))) (node (node (node (lf 40133852274697) (lf 3539327) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728186064937) (lf 1008906384169500726) (lf 57728186064937) (lf 57728186064937)) (node (lf 1062970472097464516) (lf 122608297689144) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13503521126143666995278) (lf 8707745998485074772004) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 9961593097067841052682) (lf 16913031354) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 855780697633505422) (lf 139654889685118) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 2023641) (lf 8560081958509419560968) (lf 2023641) (lf 2023641)) (node (lf 2023667) (lf 1062957271447371844) (lf 2023667) (lf 2023667))) (node (node (lf 99516071190661) (lf 1080969473349779472) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015642742935) (lf 950356287525617672) (lf 105015642742935) (lf 105015642742935)) (node (lf 16980353229) (lf 792710505600253964) (lf 16980353229) (lf 16980353229)) (lf 3219847)) (node (node (lf 123705863954585) (lf 1134999475677626398) (lf 123705863954585) (lf 123705863954585)) (node (lf 112713432342661) (lf 122608298491966) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 91270202982438) (lf 7047274535) (lf 7047274535)) (lf 3293509)))) (node (node (node (node (lf 1335435) (lf 3539287) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 1144019869072605214) (lf 1466531) (lf 1466531)) (node (lf 8486430125394151096454) (lf 1004407181514620964) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257865) (lf 1071953479075741744) (lf 15638257865) (lf 15638257865))) (node (node (lf 110511187435657) (lf 819744752982736926) (lf 110511187435657) (lf 110511187435657)) (node (lf 12550758539) (lf 138552156782668) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412361) (lf 5239505895649074839560) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722695761) (lf 7231916403891613597738) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 26939175854089) (lf 927853686511222860) (lf 26939175854089) (lf 26939175854089)) (node (lf 132504104607889) (lf 1080980471687282772) (lf 132504104607889) (lf 132504104607889)) (node (lf 1777877) (lf 639588118269378572) (lf 1777877) (lf 1777877)) (lf 16980599019)) (node (node (lf 12282224791) (lf 1134993977716752408) (lf 12282224791) (lf 12282224791)) (node (lf 855786745484361882) (lf 1004392886252634124) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 876647) (lf 792721504877281294) (lf 876647) (lf 876647)) (lf 3424537))) (node (node (node (lf 10000343173) (lf 3244397) (lf 10000343173) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 7600878305864728363048) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 972888033719779464) (lf 950357389318963242) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040960235) (lf 1071984265401319528) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 107215269986344) (lf 13624254603) (lf 13624254603)) (node (lf 7315267621) (lf 918839889314283574) (lf 7315267621) (lf 7315267621)) (node (lf 101553901283135817486237712) (lf 765699906710355976) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175177905) (lf 1062942977796210730) (lf 16175177905) (lf 16175177905))) (node (node (lf 97317584773263) (lf 7526956208386795044880) (lf 97317584773263) (lf 97317584773263)) (node (lf 8929061901273753084066) (lf 1135030264822235208) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1007643) (lf 1062937482385784844) (lf 1007643) (lf 1007643)) (lf 14093884496544902398014)) (node (node (lf 972865490711117960) (lf 1135007171856482328) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 140200686117023) (lf 122606285078542) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925283) (lf 1071934784022380558) (lf 1925283) (lf 1925283)) (lf 3260711))) (node (node (node (lf 10134560903) (lf 3309941) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663433) (lf 8265060171711282511912) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551661581) (lf 1004407182319927344) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091621) (lf 7010555471708161441828) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 918813498284261508) (lf 918841538581725238) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819243151) (lf 116561118969940) (lf 12819243151) (lf 12819243151)) (node (lf 8117540287063797563540) (lf 747672308692598792) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664576213) (lf 8781695110963702595632) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10403111059) (lf 864791193677381648) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930791) (lf 1144052858045317204) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810525) (lf 8707610877302113878028) (lf 1810525) (lf 1810525)) (lf 2072817)) (node (node (lf 88521357615255) (lf 7822347312344609701912) (lf 88521357615255) (lf 88521357615255)) (node (lf 565315) (lf 1044951121959649300) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 1071938082557263892) (lf 15906709733) (lf 15906709733)) (lf 3506487))) (node (node (node (lf 79791760533807327459983364) (lf 105564056190992) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 92919941079177) (lf 116560716267604) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854107422429315212) (lf 129756532932664) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194347) (lf 8707908128071660404772) (lf 16175194347) (lf 16175194347))) (node (node (lf 87420906365063) (lf 113262583898190) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071961176731336846) (lf 1008916280579457096) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1728663) (lf 1044909887320424456) (lf 1728663) (lf 1728663)) (node (lf 17114783987) (lf 1071984262045827152) (lf 17114783987) (lf 17114783987))) (node (node (lf 810731505810817156) (lf 8265042144118633463824) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107989974220161174) (lf 1004407179635572744) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1040479) (lf 9002803818478277361676) (lf 1040479) (lf 1040479)) (lf 3293443)) (node (node (lf 106113677861009) (lf 837769596852682782) (lf 106113677861009) (lf 106113677861009)) (node (lf 117111747289221) (lf 14966587472) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577798375) (lf 1071947981517602854) (lf 16577798375) (lf 16577798375)) (lf 3391821))))))
set_option maxRecDepth 524288 in
private def p31698 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33f467d821702aa08e4670828105ca0b9c1748d0d1a0a32d4688835b0d360c943e987d50fb21dcc3bb877d0fa21fa43bd830d075e03ac077800a8473085c403825306ba0c943ea87770f763e5c11c8d050bf63dfa195c0b119ea0b0c68782a919d60b046558cfd017a19147ca8d090bb2086415280470466201c129832b0ee61ee43e98f8d19f60d1c1c88cb91a0a3e447cb8ce11f063e4a7cbc21306be08e411b85fb00b234441778cb49f27201c12980b119ea0a041748d0d1a2217d434d86149f1b085c3638f93064d0cae0588cf5170a02f43228f951a1217641ef8219008e08cc1528005100e094c5c487d10fc21fbc06e80e5022e115c23a846d061a3e341f886911972133c33483470e4233ec2ae815b072e060468281a306b60e22002c003000a00e465c834d068e344c67d85d90d8e0cac3e9877310ae1b527cac04708e603927c9c35b06ba34141728ce08cfb19f41864f91899e13446848f8f87c2102623984089f1b0f7c2ec84d107e13e2e28e84e09f1311bc234855c900f02c467a82191f12201c1174f898162210467a4f8590ce1f4a7bfc2ed1a213dee2ab847c9eef01a42864f7587c2102242dc04b06a520fe036850c8ef320fc3bc885b0da93dce2fe86349ecf1fd442ec84710b91f163e288670fdd2e1e43387b89707086402785f104610d8e1b187b8908317ac1618d0e900f011c1608caa8f071904321855c8d8b1c34686467d8f72219c3e8463b843217bc365823300220d021b1c773106a1852058c3630162085433e40b19ece32e41b1827d1ec234243c18d1309a2176410c86c5001e02c411785eb1a1e0b44675863b053a1f143b98f7a8d8b3d9c1b1827d1ec234243c18d130d8a011c65c84d10bb200e41ef86d710ba1df43fa83f1198a115c0a280de8d8b1b141b1478386c609f410c85ef045e011c362ccab056a19f61688cea8847055419243639ece32e41b18f7486cb1df43ec436399c233f41b28d0506be0d8c68985ef04263d9c65c8219008e08bc119825305160d246868cfb0bee055419287d50eee1eec11c436586c6344c2f7821905a633ac15a8cab008e08bc12983631a2608642f782b51956011c119834919f633841098cfd06ba3d9c65c8155064a1f543bb87bb045e0a2c68685f71f150d8e6708cfd04323ddc1af8d0506c6343414585e5045e011c65582d31ee50d8e67e82650bee17347b38cb91efe18642108f890dae215c3b987b919fa17347b38cb904ca17dc7bf861908423e2436b885d0efa1fd430a836506c60d7c3698f850856108c684442b87c2013c2f8840488473d9c65c84211f1233f413285cd170e2e0c1ef80390856108c1f884ef10361e0c40388710cfa1954687467d908220c434885f70b9a084c5c385eb0cd618dc31f86450b4e344467586c51eba1cfc33e844b090d3e2e7ae82df19693e167b38cb908ae3e1468483df00720fc27c2cf67170a0f8402785f11f0a101a7c4c4cf09a234247c3c3e1009e17c42034f7f99fa17341af8d051ece32e441b877710b21b5c26784d11a120f8402785f108123dfc68782b705a633aa7bfc4731ee93de632282a49eef33841098f6719723ddc129828b1a1a17342fb8f7f099e134468483e1009e17c420384210c323de441a4f7f9efe33827c2c5730a3e13827c1c8370eee216436b4f7f9eee0a2c68685f704a6084c7bc8f7e9f03147c2714f7f8b9a3dee42b86d69eef3d9c65c8cfd1ec234242ec84d11eee34347bd86d69efb084c11c4f7b84ca17dc10988571ef31dcc3dc82389eef3d9c65c85e5043208bc0238f7583a232aa7b9c2b519d53dc643387c49ed319143354f678432012c7b48d0f0bd608bc119828b068e0d346868cfb1a2617347b34f6f8f763db643487d49ed3012c67e82191ed20d1c1a68cfb1a26085c36385d31ece08bc2f28d0d0daa215c3b987b90fa60024670832706b60b646824009842e09941ae80089ecf1b1c10b8f6719f93da61668cab00960864119822b0be23da27b5c14519893da6329831101ba039c00e80bf030a15cc23b4f6784a609f41458ce11a1a0d7436a88570ee61ee43e98009888e0024194448189f20e0a23dc4810a8a11ea7b2c45108f93d8e29584448fe7218c3f94f618432013c2f8822e9ebf193c06482a48ce315b428d859a8cdb19b42d586709ebb085402c823a9eb721bc3d24f59819215727abc5830a46166a7aac583098e146c2864f5384c2095466b4f2d8b063cb27a8c5851e513d3e73384591cc53d3605e80dc9e973d2c35286a31dd53d2e764869f1d953d26324868e9e8f1cac39485c69e8b3c6c0f88f43838e009a223c5f70479110622384f50881192632486470ab93d0629581ba9e7f14ac0de4f3d904a3cee4358812902b071c06547a38ad213540e9881510ca1e8a79cc56503a6163c79bc7a110d6209279ac44b08c13cce22984949e6305ec0dd4f2f8b0a104c796c44d091d3cae2c18f298826124a793c4130b06123a792c7210e713c8e17783a49e433374678826519ed3c7e29681bc87431cfc0dfc7ad105a21d20dac1bf09f206d21cfc3a10ab60e7a78ec5f50c7a19da78dc199038a07c278cc65d0cca171a78bc1c903d53c561ef84b709620fb2789c57b0a1e15842c84f11831e0762787c5630af612cc786c5170b193c2e05d80bf0ab93c262df85ab009608ca783c15d0681) (ReplayFast.packedGroup 6 0x2c410877ea05b15940e18fd18b023f427f9c6ef1fe540ae2ef85c689c3131c2ba84e0a0530cb41a84f118b020eb4788486f8986059c26b47ed809608ba3cbc7ed0f2d20164378804a04f17f434750258e423e72811c03d01b91dee2c181f70ef53f762638fdc89bb131c26e46c5898e1b12428c85310a140860c68fca9f17131c2ba86ef1f153c5e1e1819f1e2d3f763718fdc9e2f07242c48f171fb207c27fbc5131fed3fce26385751fe5406e0c9858903e607a40de81b901f2406a80fc04106ad3c86745827b1e41407633a86aaa03705c480050198aee1ce280bc4c71fe50e862bf83a0a02b0e7c174837aa02705f40ba8026a02316240cf81c903e1403e284850706fd40362ba8738a017034c0e9437d889a15721bdc37b0a160df21d0c3a103b1402629081b8a00f151c2a483a28faf16243eb500582020542801c09f1e7d40060488085004d3ffe01e80e08fb721bc3ed4ffd881a2066437881909dd3fee37f87030b8d2e2629f8b8889c314842704ff990e6202642988089fef05ac0d44f239e463ef27fac58907963c5a7f9c17b09c11f667a387d88b1b145425b858c9fe3041c7974fef899615723ecc3c107460e9419d87d89fdb180c31a4feb80ee0c927f4cf0b004d3f9e27681a69fcb01dc0d34fe38bca08b27efc5891fbd3f8628a84b90b1d3f7e1da8f169fbb15d42704fdb82123cba3e8c5650fa13f66082820e9faf19cc17e4fd58a92156c39c4fd382e2009a7d3c4c71f4d3f463e8818b105e07643d7c7ed0f5d3f3e19686fd07820dfa7e6c56f0b351f7643287dc9f97159428b87d103523f26413879f90ca1e7a7e3c6fb0dee171a7e2c589078e3c5a7bcc5890ef70f1c3bd47a59ef21e92391c7250e46171a7e1c04502fe00740724fc189961c8c3684fbf8bbe18d27c0c4c71f013ef62c3872707961d327ddc4c70ae613827dcc4c709c113761f984dc9f6f113423c4fb58bbe19a27d9c4c709b920ae416882a9f6318fc3578366815f105c28640ad815a0034057477d8bfa177c3be4faf8d0a1a242e34fad8dba1ba42e34fa185d20e7a3cec5610986062c28b85810f393e7e196839e9f3b0cb41d14f978a5a06e27bcc86f10453dae29687b89e7b071c07c81e89a27208c436c86f10d934260cb8ce099f71bf40cf8ce1865a0dfa5c4c57f0dea0eb439f4813849a1f6615085c68faf0f0c0cf8f168fab09341c247d18a2e16423e4c41308891e7626b881310d61e9c3ce882503ae069c090858e8f7b14b43de47c78986143c26b8f3d1e251ef60fa819303711ee60cb81b88f5b20b43d647a190d61e823bdc1931e2d19c62c186708eef071c0f546c58ae60fcc26f46098f72219c3c245a38c161824286406d8436182c03644478b7616fc0b18342864b001466a83251711102602280e486cf177c335432581ce33ec2048d130d8e001466a8d091a0a08442238ceb06ce338416d8325196a02dc14e87c710c61f5c3bd4367888e33ac0738cfb0812344c363800519aa3424682821106ce0c9c3ec88470f7e1f242d18cb505c6344431e85fb1f2d168e05b80591f3a0a72223c0e719f6102468986c7000a33546848d0504220b5416882d7196a3384688836700b217ec1938f6f047d10260028cd5088e10242e886c4888f111c68882d71ef1111e0028cd504220c94670859f01ce33ec6848d0506ce18f467582d5196a016411f87bb10d21f542d18326864b0b4416e832519d510266848d0501ce33ec2048777000a335410884471a220b5c16e82e319d6338465a8059016e0a743e388630f7a1f4411b44478b42039c67d800519aa08442fd8ce105a20b6c6758cb5016e0a743e388630fae0c9a204c4091a1e00141648cd4881310247b584471a193e6609c80dc888f342468280e719f6001466a8211055e33ac16a82d1196a338402c836704b6111c7c982229ed710246848d0501ce33ec0028cd504221af415782c719d632ac16a82d1196a338402c8367047e1ee443387b104463dac7d6825306413e5e11f8007053934266848f799f3e33aa684c00519aa0b4c5c4c2bb19e9039e0738cf5000a0aec66a4b85818e1572073cf791f3232ac0028cd5170a2e2416482af1a1e33ac1cd839d1f1a3dac7cc8cab19fa001466a8211017a038401480491a1217741688f9719c21ee412b8fa081c7038c00780e6871f06040d1838e9f5b0f6c6624f79843e00147bc8cd49f5714b437c87129f5301942864fa78ada13827d2c6fd1f4714a431987129f2f001466a82d105a6338468282571f2d3e8643387b104453e7e00282af19a93e762cf823e9f371574785846b01c91fde41087f69f3300141638cd49f272e1c3d84f9181ca3e3623684750ab93e0e20a84449eff17dc30c4f79858e0abc1648cab19d6343c430c0bd1ef12106238855c900f17fc2e347e9882e009a3e9c3df09a20fba204c5e7000a3354014803b006e00cc6848cb919560f8426d84088fa3095c67e47818a3a14323bec6af0c691dee193877786b633f2036c06d04a11dd63c088608ee718fc3344771839a072c01343af87660e7a195c7b90ee61f841c543258c7a3442186c771001508e60e583a281df084c1ae832681d71dd400540b18bd619a2002c0b119ea21044038253016233d410c82c105520b0c6558ceb1a1e011c05e82331f2a342400283df0656344c1a683491972)) (q (ReplayFast.packedGroup 6 0xa4a04dc08f0136009a897c227052518ae311862b0b8d44b61218290a25718fc2e351298e4e0e8a893c64b0b8d439e07990e70445449615083a4a24703cc0eb486b80ea21aa890c5e908093c460e18f1083b3070c0ec441f883e143288fc45108fd3cde79b8590a23b03cc6d1511b8172037288cc7270e99445e0cb81bca22b104c24651138116065487b51118dee1b42887c4f70a1606da886c55908f9442e02485ed080d41b6206906ca213158428784ab07d24212883c103004d421e84384d6a20b101c2f4847c821f07c4085c10b021e009a847c44d211d427e213860f085a427a881c24300dd44063d2858ea1ff0cec36850fd8416064c87b50fb89ea14240dd50f98c52171a87bc52d037543d62f88f74a1e7142c0de50f1901220a2877c193037943b624c906ca1d70f9c22150e98cea122411184ed21cf14f40eb44d389a63d02872c63f0cd5438e0308292a1c31e840e94fc99f9241a286fc5070929437640488730e85436e0248404a1b315fc0c686f50f3221d42454ff98d0612327f3c4851ff2122a39fc3ab0e7d10ce81f8432886b10dc21a84d11fcd134e29485090a16110c2698712a1af1b8c7d950d58aae11fa869c043014d0fe628e86e707f23eca868c05d014d433e40487aa815f019405750cda0821572437c6d310dd432e0248406a03f00fc80f50c9808a0372863c44f0b8d43161e69076a1873c64860c44f08ed42fe85d90bd9e321ce285dc70106621b4285cc53b091542de0ec853f0e7d42d614f83a4a1673c2c07050b181360fec21f50af9eb621b45c4cb891e2142b61ce855ca15707240f850a9803a05fa853c03d08f14296209848e89a71b4c26950a388a211e2850c40d090d427e0028298a13b13e40f8509b87a207c284cc5e70cd1134e1f384d2a12f113c2ae484b8342212a84ac5251f99424e0848490a123062c0e181d6a11f1a0c248508d8aca16440e1908b90463d6c0eb5089814214a431987c8a10f3cec4128590a10b135479d88250b1d420e0cc8026a1031134246507f881a112c243507d8a7a121a83dc19902c9207621583568017002c40e507984820bfa83bc241070541d605e80e4a0e7090414b50718c960a92837c04f0be208ca836c44b090941ae1a38281070141a62b2905ca0cf0cb41bd5065814218cc7a98444a0c73ecc7dc817d080910c638983e70c1e10c2829c1051f814146120837a9fc314a43198fcb88863d4e28387129e8b19d42424f398c661102798c6fd0e2503ae075878690d70e1c8284869807e010c26f486780c614321fec3fd1f6521961348e2690c709c470a485982ce138a429c04b09c5212e0cd8026908f147c386843b1f6520f62be9052907715ec7e548338b123d123d1c4c30f4520b62bd8f388f8f15843e347418af63f82211c25f1ea5085e10b8422846f148479841db8b02076a109c213046d16562bd85948653085c1944327842e0c9a11dc213047508fe109823e853b085414e43ed87be0fb21f7c3df07dd0fae1ef83ea87e30f7c1f844878afa121a26bc4c309ad134e26184d28b2715ec2c9473f8afe1cfa0ebc58103ad07762c081dc8e7b15fc3a0448b8afe1cf2244c57d091512162be8484844715f424442118422088a3ccc82d0f311f8e43187e281d721a4075483190d221623f8c8690fe11ece43487b2904321a441e480190a620023cac8530f29206e432881a82af21ac0ab47ff90d61ffa3e7c86b0f9d1fae3f5884a903f1fac41d47f98fd61fe2408c82110211e3e410878e8f1320843c447e5908e1f922d3c8670b4d0c36433830c8b4f20c42d3481d9066169a277c81f09dd206e40d84ee8f33207427741578f32055a830c5f7047b084c11e458d8af6163282fc18f03b316040ec505d8a2e163e2bd858e89bb14742b984dca0b7064c0f547438afe1d0a3bbc5890eed18ee1a4863a9e6716147994233843208ca118c2190461100e1f08402880f0f8420346d189961b420b2c4cd02c908b610c822c845f0864117422b843208aa128c21b04a1166e2c1859a89cb131c27244df898e137a271c4c709c511561f28454880b0f84202448f8b0a123a20fc3e3083d0a9610e82a489231614248448d8b0a1232249c585092512562c284948e9b161c3a64cd5800a33521a1c21f06850d1610f83448683087c1a0433d843e0cf219fc21f067d3c1e10f8f069e3f065c78f41ef8b1207ba0f4c58903d107ae2c481ea83db16240f650118a463f327e0c3c320211bfe37f8fc090c308744304f5f843a3d7a78dc5891e354166294862d0e25415e0cf83cd03e316240f85055882a1432829c1d70a7a121a828c18d1e1b145c2bd81ab1f923c32827c03d014940862c284130a193cf62c48f3c9f9b160c7e6484f8af60e1c81047fb8d56213c3fd4803905a200a684c6fd1a113f3e0cb8fcea09b065c0dd47d18af61f4207cc0f901fe009a825c1931fe916462bd8590a093142422250478632083a822c32d069d410e2c0818b03b13f8e10c8fe2a0831c7c38e85c6a07f21943fd503d83e6064c2c48319020a05440f48085012207147a14ff38a423fca81dc12f04ea04b2794c5891e5140e606d80269e53044c79444d58986135281bc079026540d62068434a01715ac805484f90ca213a819c2011ead40c60b38fdd8a3e3f72817c21906a11fb602581808eff0d443f683528017) (ReplayFast.packedGroup 6 0x150427981bb069605740bb87390d7e1c4c16c806f0bbe153c2a5850109e60b4c18880cb004e16dc1f0843f0c69490e28185870a0a1624921525ba4b649fc60e5281813a082293fcb7d04e631f293ec7890f6949ee2d9866aa4f30b346135267a3fe3d8423c4c5d8d7a0c825c6cc5d171a09ac6114c5d84da499a5b7cc5d16de306c1378b7896df09d41348b6e98bb317460e826b16f949de60d8b7904e631aa93ac60304a149ce030805d05f549c62c48a17133a05ac5eb526f81e62efa936c5870b12491e558924715cd30be9368c5d1836095c617526da4da30441348c30a4db097412a8c1ca4d7180c934c06104a1499e13c8b6ea4cb2dbc1318c10a4c7140c2828382a4c349846178b7904b2306a930d26104aa097c5b7526196e209ac608525f87b62fda92ec67507b6302a78ec4831e393e762a7854d1f39496e92d827b04de308a92dcb8d04e22dba92cc03f0151488e0619222a4af0d2438952238b0a162417382910276488a92ac293246e0bfa7c9cf932471494e33a84a5192949461228292a49f145457e524d8e660d42925c6c70da949262c385830e661dba923c3ad1415491602a9234a4870f4c16c8380a483160c2c48147041548fe02a823ca45715342c385830a8248ac3b7523d8b0a162405c8135244548ee34d85f50c2d48e602c9234956b16142c38aed075a2ad291bc5fd0b0a161c31f86af0d1d48d62fd823aa46701642fb823aa463070c2b281d294cf129c25e8a66a45f06ec104522d8c5a1112901c6eb240544de2879136a4571b9439c52298b0616241055227903e1f0a911c05d02291eb69118c7d18ba09b460e436b831e0eb43d6836aa44b3c6c1ec81e8a447488c63582711835488e134827718454886136827319e1487e294852d015548761a884db069d486e04087f90f1545de1dd9176a433149c1008fcca42f103424f8486a42b129411142038a4e080c0dc517783f245da909c1131f81484618a81ff07b946d601e813523692ce659c8b35093e2d1a598c4b11661483e24d84a116652cc625284b716612ce624c84ab1671435e28f857521ad43362bb90cca41b10ec2f18043080d480e296817b1f76480c2714fcb8a523f2a905c515093e163a904c15b0182009a86ec5150b293d1633a8f450dea4372903c6290e25481636380eea4071bf40cb87130376010c2f1843b080948067748ec70d423b9a8ffc64523fb17ac3354e3f9c82387c3508e3ea3f7011c07251f9828211e28fbc16b109d47d64288828a39715d42bb8f7499bb004c00f80dc99973374136826104f2332a66ed1cb04e6096c66e51cba396333a8f9d1f305520aec72b51f39cca0abc75151f1a3e235e415d8d52a3e30b1c1608e64a3df0ad41578d50a3db35a41638e54a3d70d5c8f4c15d0689479e8f382b5058e39628f3cd6d055e35528f2c00f003a06028f1c00d003206028f0c021002a03928efd1df1d6a0ad46c451df856e0b346b24e5f9cbe0aec1618e709cbf397c1648ecea3bb17ac11751db8f2e20ba8ecc1f503d5475e0698132a3ab17bc11651d39a620abc69651d1808e08aa8e7cf0b219147360458026a397099c72251c9851208aa8e3c01d030947167d98184a38717ac11651c1808a06128dfc04d004d46f60b386c4a377158c2c751b9877e03e28dbc049236b02e406f51b3809613928d8c04b009e137a8a0d1410b2146be32a8a9ea35b43843d351ab8a7612128d3cfb3234e3ee28d4c1c9040d469e026817ea34b151c2a483a4a3473eec33641bf875a06fc78851a18c6211128cfcf1b233e07c441985590836123a8cfc509033a123c8cec453004d466e24984910a1215640f846c58a3a1b128ccc4b501a635da8cbc51d08894656022804909bd464e0438101029103e68c080f8a323090c17b40f981f23d0e8c081ef03da06747a1518f81f60404013518d8126021c0134ff7808e45727e4cfc91fed462e8378294a2eb07e48ba51898aae11da8c3c3b503920e8a8c2c1c903d9460e27c850908852e265c4905ea2d3062c8a941038836040c247505d814245a23d2c7a520b946060e2819903d5421e2b09086a0f7071483d48398f1220e28bfc1c50ab945f60c6883aa2f71c841d151798d9e0d02841c19d21053d16256844b081a3d128bbc10503d945d61dd9173820a07ba8b8c3bb03dd3ff62be8ffca087070c821516f80e210fa8b6c5bb0cd545ae15282ef0e4a1d328b4c6310881459e8b382bb055e0b1c6b05167a2ce352415a8e4ea2cf0aa41608d469d5335fc15a8ea8a2cb012c8b1c5ef046545860268f749a271d0c689858e8bff18042ff850ca2bf1a2c248515d8bd608ca8adcad3144e0eb45af515987d213528abc4bd0b2544f689e843c830f15dc33184768307061c0088182a2ab12cc069882ca2a705ac41d515182263cba8a7c5290c5a10f2409c32d0fda0dec1cf86e10dda204a839c30f20e5453602380dca297030c0135149822612528a3c3b919f51f761d887dca28b191405847dd8dfa1f74196871306f60d4c1a8804b0bca0a0411751439e2645068578822a27f0184827513d80863dd289dc3e50ab944e61f38478a26f15842c74b898f4a3c4a0dfc1bf0e851f7e30786aa8fbb13e427b83b119c11eb63ef87dd0f5a21c64388b88a04b072481247ed865a40941a9835102b61fb289ac047046544ce18791318482))) (q (q (ReplayFast.packedGroup 6 0x2fdc59183ad158525762a7854d074625724b2c3d50a9e15342c38589074e257412083d292bb140c282837f24da4a6c62f443b87aa10ec11780470096010491788a597e20b045cd443b8bde179494343d592ca0c541ea895d114a0b4c921843a92cb22941eb88a505a62574914843b97da0ad44b243d5914a0b4c21d83d518f910ee4ae88a505c20b7c16982d912c226744f78a03064230c45028a010b0616142418b15149a2c5c25b84b115f62c1c2a585030a8213cc5b88713029610ec23c4a059406160c2c388a50ede30c44ae832105be051493f835094072294169899d0d7e3142500c2af189527be5ca8bc4933b229416982e112c2257416f82d90b0a30545e082b7184e267435e8c2109063044526499d914a0b4c60a82b5173e0b7c5e082e112c2257416c8585064230842418b711499257645282d3061e0c444ae922918f9258662a82af18512576189830f0516140c2798c310e2522964528c7713de22942c4895d06260c644ce8a0505aa0b445e68c3312c227c4079894892bb27bc4ae88a50b0a160c5008c89140619d458a8a05062225c425e8c82940b27bc4528585133a28145264a0393de2294501899d14a6281616889611865280e2c28b170b062c941888977094e320a500c2d7188a0adc6439237183927be452925e933b153c2a68c45074a4a844b5c2b5175d25764ae83db114a2fdc1eb895c92cb2fb415b82af25752586132825704c6321460f928916fd257645285850b0e2c6c4ae896105a60b5c5e68c8917a6120c1888319133a2fda4b0c95d0b0e161458d8583165225844b28319165a129462582b5176925962c385851636162450f897b245249ba4b0c95d12ca2f4c5e28961172925962c385851636160c5948319028a2cb42528bfe92c3161c2c28b1b0b062ca4188897b17a625924aec54f0a9a161c16f8960914b153c2a6858707562574452896b12c30b544b0496b8b0e25742c288a51636162450f92b512d625ec9148a3e92d725ac4f7858712ba16144528b1b0b062ca41888319165a12944ce8bbe93df257445285870b0a2c6c2c18b2917a60c4418c8b2d094a2ffc4cec54b0a8205145da82cd058e32449338c2092d7257445285870756153c2a68961874a2b9a452c95d256a0eac2a7854d114a0b7416d82d1074a282c5e248a592ba0eac2c2854f0a9a16244b08a1512d649b450083a3074a0ccc16b82d5053e22944ce89ef06220c644f88a1b070e19d464049ef8b12160c10692b6914b162445388a50a0214144f78177068e009c037808b200227c419080dd186a2ee24f7c50509e606ec92081b892d70eac931496192ba0eac281850507060eb41d585850a9e15342c1926d15822b141d282d705aa2584563831912be03cc4b2c4a7179d25862c183ad158a16149298ac092bb4ad41d5831512c22594504926312d60eb455a8ad112b925ae1d58a0924c60c5c18785850b1225ac16b92bd13de280c502867518722e4c640496592c24ad44b28a0985a225ae1ed8bec92cb0c542c38965141225ac568c3db147f49bc16a8bec941316142c38aec92cb0eac93185870b1228224b0c3ab0a9e15342c385891f3a0e94168896112ca282695e8a0892cb28fc4b0854f0a9a0eac1d282d105aa3e7418a858707b649bc95e8964947f25842a7854d07560e941688f9d0b0a161c95e8ad092c3153c2a683ab074a0b4416a82d71f3a0c5c18783150b0a49741d683db1816258451f8bf517d2098c12b826516da2f9c9448c0292c349bc33a89609727098c12b8265172630a49448c98a4bb16142c4925d257a280a92ec589257a497450252bd87b64ade5fa835f17d14ad695b83db0a9e15341d5829b074a4ad415782b7056a4aee5f38b9b2546301a95cc07102654ade2a7854d07560a6c1d285030a0a49b41c1854f0a9a0eac14d83a5256a0b7416d8a0b17292f4e2c285870b12287c58d80f312f5282e2c285870b0616245738a0b15c22b7407989670632494c5714b95855e0adc15a8bc117a64a8c5ca52b58756140c282830f20ee49b2959c28b045d49e6168860c977349e45cf82c917714a9602392a4a563153c2a692af843e08741d3436b8dea0daa956cc1b055e30f2628c2af05923142955c6510b8d4aa65f882bb17cd4a9e280850522054a0e94183a2a27f050c89f527780c202925c6cb8d24ed4a362a7854d07460b941d34c678576319a924c21d054a16f4013522b8026039263ecbed055e2f9a618d2492455307628184f30d624a325bec7330e252dc65b881431862307412c8b7c986b1af48ee8c1198fa30446118257186930461328271182131f66188c7d04b63072952c5ef045d4a869508c8710c231141578c1f2547011c8ee52a1856e0b246228c1f017a0a9402385ab045d4a6e16182a925354a7e2879140a4fb49f4108529d8bca4996023822e96e330bc0a1926504de095c5b8529b990e218462252998582317a94bc2eb074d4a5694a8ba905762e7a94ac2c70582306a921c54f0a9a48a40a3922f068e490a949c5830b124a0410552918b0e160c947c62f0edd4a262f29288a45f160c282858909e648ba946d2490e254a2e2f2814d25130a3493552878a0613cc389526b808208ba143c28724d54a162a6854f05da0e9a921d24325070b4c1d35279858e49e293fd229028e160c2c48209043e153428085030a0a) (ReplayFast.packedGroup 6 0x12949074c1f84e2488260ec1992449131628e90b082af13140ab4bcf8b0e2f3a505c5ed1415306e141913e982b064c8ec4c11817a47ea607c0412391302e1e19024980f143c2b0908497e7064c5f94a3f8a3628fa601c34d22c92fee19a86fe8407065c101473d8cea46ac39e4bf78926124420d919c97eb163425b882910a21ab25f9c1f51fbd1e06263878097db127c206848497d3142427c91a097cf07242c487210aee15725ebc1c903d12f4e0f98193037a3cf48004bcf89920f8c29686f90a192f3675f82a91db12f1e18a83dc978b142c3894bc19246195449c4bbf813a18d25dcc3b705fd2ed628d856d1f652ebe1f283e30212123a5cfcefd1dae1a5c77f4b7f851208ba211cccb16fe108c725826b19c52e6e1f083e30a56110a5cad1831e7d247e8f791ec922f088416491e6872f0e5c2ae4915922a12642558916922b247c24f8914830f0f841f2818697270f841f1809f0a5610fa5c6cd731b0a0ab46b14b7f999633dc73282591d152dc61f083e3229d2db6145877e95db0a2c94e4ad18a3e137a560c52d09920f8c37e81970a192ad647e83e91209290605e82a488a703f4229848e947f15b426f4a1f84820f041c14a0b89b6101a504c62121f1191e2fe86470b8d2816051863305312586298853f1fa125762038476850f0dac1ea843b1402191414385af12ba1ccc3b5866892bb0a1c1f0801507aa10ec94a8a0110c215342a7836b12ca0e8c19980bd0a8213cc1ab8fb30302484406e428787aa280494a80bd08760a1c1b5896507ba488c92a82e9048621842a6854f07460cd41998645043a25744b0428787aa0dac94a843b1402259450288611f3a02f41438a0b143e282451f866d0e66285251fcc1b08764a542c2858308ae11cc4ce8c630bba00ec10887b50fee3c541f684a114c9287e3b5836a942b10241ab4a0b85764a5421d8a0112ca28143b58a09141630a491b8c230d4a2672505ca090d3a2672504c5870b1229044fa83ad14e1280695682a9057630524b2c3b310c10a1e1ea8287185d25761ea854f0a9a00f491e82fd017a009c152833307450a1e1b583d5252a10ec1438b6f0f5a0edc91e92371f3a218417e428787aa257414387ac92bb0f545b7443b88760aec1648c6e8877306c1618c2686d70f5421d9295140225741b592b112ca282c50492a9028249845c6928d0c060aa415d82c3066a094460a8c2700360a848154a0b87aa10ec2c185891416082c9544a0b87aa10ec94a8a0106d6160c5288585149a1404279899d094a127c5298a49147e027c916496587aa10ec94a8c1b055e30f44b282ed18e60bac5e38a0106d616145058a4d09062672505c3d50876306c1578c3d12ca0b94617496587aa10ec94a8c1b055e30f405e8a0112ba4ac41b5854f0a9a0e8c5028333143e25945058a3f20022dba505c5870b12280e5018a5692cb0f5421d929518360abc61e80bd12c9280e4f883ad147527be02485e91f1d25961ea843b12ca4a5481189ee94030f5421d92951406306c15782c9187a28046374a0387aa10ec94a82bb05520b0c60a8c27140321841e08f9c86d70f5421d92a907aa10ec4ae836b12ca4a4c4f7c50509e648a40de49658b06162410692a892c30a6414886030486171c01385e1008a0d5a4aec5870b120f4c9368a0486d70f5421d8ab512ca257410f85850b0e0ccc50a839106d6009c480891314160a6414882f112c219d4317890a86d710ec1ea8a3f013a0f5421d80d912ba0c8c1488235133a27bc500836b140528fe2c18589147d2ad62c185050b1213cc0228093037628fe10492a8942b257419a833312ca087c21d83d50a9e153450283a5017a0a8450f8027142a024c1228290943f161c2c48913114e0eb446d4a15804e171c022809306ae178414c496588760f54043912c92bb10ec1ea896512ba0b941488a09141705049544a0988760f5491492a8940b307c15d8c5e940716142c18ac1158a126455f4a018b0a160c2c48a151432126450949ef8b0a161c2c18b2916361264588499d98ce30824b5c6810cfe171a21dc43b133a25ac949922e92d7267421d8225044e08641ea85830b1248a41a3834d12ca27bc1f0896b028204dc05e92a71fa608224b5c219140615342a783a3250a0f8428186d1140219142e385010a060b94175928b0c1925962a7854d0a0614141d38965140a0dfc936896b1889281628185870a0a16241e98241070125962a6854f074e0f5428185870a0a16244ae896507020f4a4f7c34d068e10ec113821907aa27bc501ca03054a19145004a038a06153436885870a0a162401080bd140219142e3824507020f4c9369299175d27be1a6843b14020a7c4f74a018a9a150439c9291250d27be1a3854d0a9e0e8c9428503069a1b444ce843b044e0864280864505ca0bac1e089ef11b6171c310860c93df13cc1a685411f66089410c85870b0616249498209254e05c40138913120e229c8a18904933b10ec12983d517e222941548bed17ea26741a3834d17e6257460782e505da0bac3638be918162efc0778f6f247126761ea8bf10586301c45282a917da02f47ca8bf517f621842c2854109e6137c5ff899d06922fcc4ae82e505da0bac1e08be918162efc1ae8483158126762798505037249c45eb83d517e20aa45f688a50586301c430858706a6303c1c8832d09a2)) (q (ReplayFast.packedGroup 6 0x63c99041db81e6129c9a485950a6614bc27381db219e459294bd2970745202e274880aa6a314cc2c9480b81e6202c111534f8d1a4d0a873c0f3094e4d242c983ab10461d347ad88050ce6439a99ed0af26794d3625381dca69712e486e5349894e164c0ee8822a68f1aec23d53458c3e105421e5343879244629a0c5ef0de14cfe3088bf4a67b208c2c9533b94120a6299cc04b04654cde1228296a66b179c378433986720dfa999c7290e5628247a386fb0e254cc61f283e108fd4cbe31782989b67347c0928db2a65b13ec247532b8d1a4c0a98ac67526291cf63a184eb0e794ca614f80caa64f01c47f0531b86324c6a992cf2f05c64ba2972cf2f150d4b7697292dd16014b9625b92e4a64714a4389507d80ea41f24b0c4bd10d50e8628b818b075a1bd48a089610a660e82990c6f507414c7e28f8fbaa63b18b4220531ba31e053298ccc610ab941f61c381aa89db189c38941dd900a3d6c07981dd03b613b483e52ef87824bbc3ec438589f20e1298bc45101951bb685f86e10b8e1bb485f5315894a1aa289dc4c922754c4e0d88296a62312f42ca530f92da4c362538afaa6134c244b684bd16014c2e25c849f12e14c2625c84b712ed4c1e1258f329fa3087c7e8530592f23fcc4b9530382124bfa980c4cd09960d12958c44d25621252642c24319094bfe226849086fb16141be43ff87fe137a639c44d18e54bf607990e8a5f70f6c14c52f98a0e01ba977c24d05fd439e97790e6a5ef185c1f692f58fe220da873c4a721cd4bc607992f0a4030c2490052f386123aea978d0e725df13b424452ed86121ab2975c68d25d3113488a4c2398460be27f7c5c71e8e3fba219c49f0866482a96ec4b725b934366868e7904b23a52802c31120093cde2b28f3724614b9e1258c84a5cb129457d52e388a21fa27f4c4ff032a3fa2588cc29162142162589084a1e713dc87950b58ee242d23eac3c10fa9135e0b584d6a5c33c2c07250c382d6442236fc577014213741f986df0882188c861862aa5bf0c4492f4af9896e12c457c52dd893e2c5a7bac5e91ee94b6e1839200a5b3012c0c2524184824902505c04d14154b5e123806e81d703ac03e47c38fd61f0a96ac65317e943b620690dd1046201487652d3809608aa421c821108505960b8816480a314ac0bc805082db47d4355400b82da002a968c25f24894b3e10f821d073d4036377900ca59b040c3b852cb81f60542964c5e90bce3eca963c0450301202e40587af03ad4b162f48668a58716cc33452c18b7e19a295fc653171a0ae41628e9aa57b0ffc23c4fa987e611e20a4c093029101a60348fa8a577017401352b78316063c4df519581a60fa43d1416583960592882d10508f142d685a8026a02b12e409943c58e0a0f141969015223101461fd8869232a46c4028506d892e41b295acfaf24c54ac627d855ca55b0fcc28e87e9011210fa953c5270b354a860de81b90706092c92c44338866209a94dc5c70cb64a6622782a10ca143ae20590ea890f112c2434f599eb21572949c3c104820c4c17f528d8e0a0f1488c44038bd2100a7a0c0a31e814a1e37686e10b8d3d663938f59250b0e9422ac64f08a949fe24e8f34a4e319cc88c4487893a121a7d3c51b1f4d1fa61f187e8a4df1e4c097526d84823cca89ec4130a4644f43e452678bd2177c21e52638e0a0f3c3a6525f84820a4292ec4b501aa195423252558202090c1888c2f10c20bea929c6ed0dc23eba921c41d0c1949061e082fea47b090418882f6a45f0284222522d8c0e0a5a914c5a304a1489629d8460a4470a249525221832e0e0a87ac04f21e9483e0258230a403195435651fb844a0d5a8f7c04b22b947ae8f58350a3db16ac2d6872ca3b305741a151c98b6216fc33551bb8caa0c2406a8d7aa2db16b48b644678c8a0a92231c4630a5e119a8d5c10104860bea8cec30f07b9464e27b84f906fd45ae364872ca2cb03cc243515980ba02928a7d12d251238f289fce29225b37340d28cc686e3092c1c1436f86e20dbc28644f389e61572883c5e70bd21392881c417088921c624c91ba81fb03f488347a98f5221c23c0c58508261e02871d0e3053143e620a860c890313dc24050e3a1c6029a858c0750265421624c8b16a0ef075c0748494a057104c229502580c202a27efc68d0e9a155c2484f598b0e1c9c7ac83a49fa712cc8dd4fd184320d3a7cec4ab13013e5611383569f1f17bc39c4f6f848e0a5a7a5c42d02653c0e27b84f9143d1f2629187c89bbb3c0c6ee84d11ded3cce1e090669007200c42a4f159cce0abc7524dad9b5a0abc6d84eff87c613242864ebb8caa1aa26bfc2dd05b21d32665c2d305a20e0a0b2c33302c932666bf84d11a4d322664482c505563aea644ced505723a7a0b2c19102c9321e73082c91da932160ca806e99070404640c417220531f610f821b070131de20b806e979700f40544bc997962f24286498d896a12c424d898c98e71a0c88a4c6f879e1c140cb907698cf0d5c1a786cb068922860868f32913f227c4508026916322c445a802698bf065404681b698ab0f1c8c24c5182124292622c6831ea130e60f781ed09f215242cd4c35833e0f340f74c338cea126c3544c318b3613d427c848f0ab207a22b3c56722b130be1889192985315948a04c279e964802611c0c322d52ce65988b389843) (ReplayFast.packedGroup 6 0x504c49f9406a82b331c15c8cbe927f24fca0285eb16fe0ad465f4b7f80822dfa49fc93f28270ad41638de2927f0ad449f540f8b761bc2a04c6191072020a49fd40f21ea381ca0a8e110bb2501c2f59405281224fc02591ef045e0d1c129827d0516380c6f98e0b0bee0d742169412927f50240388dc3036a24faa0ac0711806370c0da893f2811504e91f9227a44e186249fc1a501ae034449f540fa80a503ca0394118e665042a07c071280a501ca078fdd28231afc336540f8a3e17ac02591ef045e0a2c38986bf0a0e19b439b844520c5503671e842d1c6d502e15a8e0aa8130ad47025407859a0ad4706540581c6501416082a91a6150160718e01056a34ca947d28f058a0ae4700528f9c1a0aac70e4ef99a6634fc1568d309a23042c4194a1f8dd64a3a43bcf6109c520260cb8a1e8f5734442168ef884471ebc43b87ab101203cc33a8222a367013c8d94c35820a30d29d6c20f0416064c855485da10614323fac40d094612222d2c3df0bb20fb43f787f510ba1b542d286c702af055c1864c5ba75a44da62ccc5b18b20d7461654038e3a42ea85cd0b917d950060b584d4a7ff07e49af53fd8a5210fa9fdc1f907b942b61cd90ac89af15a426b53eb82fa4faa9fcc51f1f654fde375931ea7eb0c0c1ee53f3814e0c929f8c56f08f14fbe2b4816b03a54fb631993d4a7d705d4085527f8ad6034c93f5013a0263ee29f4c5750ab94f9e7ad81d883d707240c981f303d54f96068812e97af064c0f98bd6a7c7064c1e390aaa56315dc9584ad58a5a2f4a563cad5158d40de1829036a7c3025c0dd4ad58ec62b5280bc6eb202d4f7e1d59210a7bb17fc31a53dba6ca164a80ac07720294d7e0828c54a55b14a48104fa9a7ae15642a486c51f5201440ad935f01b24ab480953d98a0e10fa9ebc5590a920fdc06d8478a7ab14a4222520f8bde483a9adc50d087206f275bc21f04360dea6ddc5cf26b536e60e4872707960e92147c50109ea142427d85ff051e343621c86348443088472482671a19088611082731a190d8e1b1823a996b36ec65a842d1b7133ae75b842d19d54f4e2168e72a7a30f44089874d0aae156c24a850903e14a3e94787129f2f06440b88f96a7670cb41d8906727660e7a5c2cf5f0c8a2e1415253cf85320a5c112824321694f3608c81a6a797087c10e83a8a793132c1a152a1832e4a8292cc06124b11d2e3a582faa78f4f1c529830912914f1e182830712ed01fe3fc878b00fd4f160ca8866a58716a49614fe98436087417d4cfb83223fa21e1c3c319f54f0e28f8406a783071c0f453bf81c615dc78553bd80220d129ddc3b507720d129dcc28b1fc5412e0f9904aa223171c7a386dd066a44429dbc02d0b9a10b426883ef25ea18629dac6fd06fd4ece16883dc93270ec41969067073e09341508fad0fb925ce4b9876313254ec625885929e3f3dac78f803f03094de69bc81eea75f425c2e34ce18dfa33829d6d36d10454eae1e383a2a75306540468f3ea74f13fc27881baa74b19842e344338a2a103421953a3833e3f660f58fd903e14e861d982a4a20f441c2728fb908e6147486d52ab8992132c2a8855325554e7e2f184069ecf116421483ec8fa713443e98f670dad4e7634a8483097d3e4e301806b80da0944035850c84233e4c108539b81ba02ec0f4539995fe128c58a5397802e003c0545395823a34ca9c9c017001e02928f3d1e7059a0adc6a3539182864e3e01e8f4c82df05540b743298d8e0ca23e5c0f50f1e1f2a9c6c00f045d4e2e2e88210a6f70d749bd51b784ae08428dad1b7236a10fa9c4c52b0fd2009c046843e9e8b0eb47a252f1838a07a2937c0f325e249ba028c09f0a5615cc1f986c500a210fc0b987e901b2428a4c0c6a5085e26029c3c15b039d4e1633a936ca117070c8458592a707086410d8290a703159491887a1104a164a9bfc1fb1ead4df625980d50a5e4d968ed812e90c7218c9b2537b970e3e1491f85a10651255e2528956a6f314b40de81b900ba00fc9045171832607d48b85377832645d2907c34d241d4dd6029802b023202029b1c3ed0fe21eea432d36310c93d661e581c90e4e161c7ac4f2383921c9c79150178a42405a9b9c64d05494dc65fe8bff0ab94dbe37e8a1ea6db20144368222a6d7191432083a4a6d3018413f80aaa6cf397473682611c8d4d966f28de704ee37ba9b1c2bb05920b1c6bd486590ca0b0c1668d4890cb399c1608d5490c7218c136886490c7218c70d53618b46107a297c5630966164a273c84d10aa201441585930b2a14bc2738484a6bf056c0bf47c98c66028c3e444eb8e0a1d32111c489044613ac85c4c31820e30c40fd85450a92123c28481e8a6a31a0c981480b894e4bc4411935110154d7601585cb08be4d6e21683eca037045c9848aff09762c925e9d01b038a2f4a9acc5650b210bd60cb86fd05e941de0c4850920ed4d5e0cb86fd18f90bd679792e905e60bd41c152b58e464ad2269c1af035a134a9aacae70cea2b8a978c8051eb64bc2405c5930b2a14bc40541dd894e076e0ee882303b50ff6373851f07f932060478c80990702846414c3183f630c287fc70121fd159e288856698bf14ac62f4c1d838a307221ac51908694b169628478a2df45bc0d34651889e19429a9c6e309b94d26038863308854c861a486cb0de145963869072a19f)))) (q (q (q (ReplayFast.packedGroup 6 0x249c44d5459912e5164495545ba51e162c4948187289a209441387a10f3e226449794598a1e070c0c593ef02d642340d380cd01d201c40a55457916e24042de85b70d1e50a4456542f8c2240d2448d45528a22404448893b0ec6244a448c58b12522244a2b88da9123070c1d68c29215e0e845c48515104650bc44854578ec6238aa2ad44f28a7229c3b188b4a51f0f8400a80250a3e15cc7d9928f15a315cc56854518eb21d3c487544fa6be07e41f284c917ce243aa26c7d11121249e49388d6a897059c0b586c5125d20c641888b6a8930edc9085447877e305288ec49d22395116469867511ad3a9e75382bb1cb5510e75082bb1ca945ce0f9819307a245ca418c71b106151060fd8670947f28fc6018bb4918301dc03a88c081cf045c00a801b11c6509c1dc819f0a524ed405380e7113201dc48e543f8ec624d2493c3e102ce05ac4938930a87b24ac5b88918a877208c4385439830205ac6ef51e78ed61a3a48bc91723cd50de12882f6a86b02a40de5433814618cc5cd5101a2020762a18c76b126524a62b28569125150be5c9942d87c2246486b891ca85707ec7e6520ba8362412448d20b0b2622442528b71112d2f3e0c98bce92530f8449454298cea373a494c93521ae24a2a0dc3e1002a009451f8bb5251f1bac0bf513b8e4244ea77fc51f0dfa3bfa493c51f251d24064938900a47f1bac91f513b8b12072489d523f8a4248faa0cd4192835249e3b18926a84f1bf42c4819f1dfd50962a9854d0a194d9606d809502a519ee9b2858e8cf319e42cf867aa84715d47d947cd8fd61f323c5c6390f1550863c18fb4a64317bc990541f809608ba400d40b1a7911864008460a01305ec804541d9ab635cc12b8d488eff40bc3bf517583f21624082935f22ee45d418a941d0aaa071c27c850b00d616cc30382a505f950760fc810526be45dc18a82f705fe071c8385415808202aaa06c315043a086c08283bb05ed500e18d83dca6f715dc1be5361894a19d462d535d888a11041fb87e8a6b7095c76452f58dc2500a959c55908ed4a3e37584e2a4974d6c389523f82f6138a7d0c32d1f42419a913c17b27ed486e0c981f31f891cf643688050cea12a439e51e9820a07a28dfc16b0acd43160cf86fd21893f9628c8fe4a36346c48b14fed84360864149483f907e4d827cdc4cd22fd37ee6fd82711bc13dfe7bf8ec71d1e09547354f7f9efe398c12e8e489eff095c1348e889df34a2400243a985420ea2711d1e9068a0d5c00892b296db2db41a84dbb813e400c9d481b5032246fa6cec0311b7521ae748826d1d0d13a6274858e90af145c0c6907c9063008401281cf22751fe6259886a8d5f177c35786688c27173c213869907da4bd430947d380923e6a3e5c0b709061f2c14e43638bee09941b1478b8d2a17ec24180f50cee1fac3c8407f80a600c42ea84291ece048403f434380220d0a30cc5211f650ca61338df682df050c07140b590321e4a004c03d0286446a001c2b71c0a194c6ce8de302de108430c8e070baa02d43c58e11280e011c94e822f0456382c2d487d31b860d1c70186c70daa215c42f8b871f0a1fdc0048df30ff20fb40018031065232fc1ac92688ff3186470384591c111f4e01c87d28f1717bc1178047280d02d630c8e0702de10846ce8de30ca6094c1618e01051209f465f8df3006201543c58fed01691e2e6ce8de30586380430c82891fc205ba30ccd9d1bc617c430c8cbf16fe3be230cce051b3a378c02785f104663d84129816f084218647088c030692370c701802d034a0b0c0aa8e0104fa37cc02a88308c3336746f18f610c3237cc13e8ef88c33174c6ce8de31ec2094c0b7842100aa18646e1802d034a020c3c5881f058638041458f7f1c151e6e0aa937a8c33174c6ce8de31ec2094c02785f1046605bc21083471c060b0c1ae8e010516382c2fb922720c105be6ce8de31c4632fc77c87f904a60a2c13e8e0b1be638142e585f70c32381c2f8804f080e08cc267816f1c221e6c1a38e0306ba1b5c91f8a5d970e215a3cdc04f0be208cc0b78407263e10aa0b7c04f0be2101c2678a0b0692370c701802d034a05540b7937b0f35186677c8d9d1bc61fe41458e0b04fa37cc2fb8e23197e01547028253006210b452e86191c223fb660183491b86380c0d281551063020c9bd87848c3310b42e593b70c32370c41b83471062492c7014a5d9b3a378c7118ef90ff20a2c7058cbf085a2a643b18a828ff336746f186530ff2382c94e94068ff3388c65f8d9d1bc63d8470380310baa3be4329842d280e381413d87f914ba1d8c3af83209f3315cc8d947d39ec2381c2ea92a50fa63842711ce231df30b0c7004e239b3a378c02086530512501c0a1939701b93676329941886c701641b14285850a3fb23fcc11702723674704805324363d9a186c0b91f3102d68ea8c030bde458c89a82530052013c0208ef9251e50549dc827d0ff238346e68e37281a38f489f8dfd042a02d41ef85f700aa020c3c28b87061a48fc0aa83590c76388a3fcc2b91b86381c7058e051be610b49ae81a500aa1fe43c580829df3094c6918ef91a7e34e465093b904fa175469e8d2f1a6a10b42fb8055034a020c3c3878b0fe2207c1f686550c2d501ea038d31056e34faa0dcde3056e37c2a0cc2c9055e38321b3c6bd06cd505e2fb8362927f) (ReplayFast.packedGroup 6 0x11922d2c88b120201cc06f8b71122a16942be876b11d21d543d688fb11fa244c46d840d0a2a063c1d686f510e2208c7ad88190a72417a3d6cb710f5a062c28b81a3002a16bc00d88fb11fa10342b188711046209c7ad8805207e0c6441e80e9252622fc055822f00f640d4786880b84ee09c466747ad96e200542d788fb11fa223c28a8ac1032e21c49b7882706320f0445f903f19c208c45b787ad00e2183c81a45a590162dc448a89010ed619cc8768b710b4a133ca1645a58ce62dc447d890520da43c489b40e78a2a41b4402943a81bf01cc06f80e70b4a1dac487480b8ed623f22d2c75f01cd076e4178797025906a63cb80d10259039e48080e70352076c07988a683b7076c0d4858b0036008408a890101ce129c2de85b710161d3c3478dbf0cea22dc2d289249017162c45689210b4b082c88e41db8352240407388f709121be425388b503b6202c1d592708913162c3b741a98036008408a890101ce1d8c0d480f3116906a62d785bd0cce129c5e08dbc81bf01cc073890128a2037c3b58763094e24ec49189390cea139c97940df80e651440d4890101ce129c2c583e1002a0f8c01088fd121e158c86b890501be143c069858f104a20bc3ff879724fe2ad447d8529091218b42218071025a03a41e3849fa75a3152244c913120216f42db868f121619d46c941a991ee1d7c48080e7094e0f8400a83e3003623cc244886311d620a4294843f087a21443078633014a22ec5e7830b203a23e2073c8850ec62202039c49f00e6220424f8763110901ce48084a71062127c2c5807301ce06a443e85a501e624a4105888910161dac84583b30312063c4728ce12889222624f81a90b16039c41885a50416006c01081150ed6162c494890101e614b425383e3101619d40ed908b0b260eb40c4882f158e1e5c37e936f17922314068903a8b4b162c24f80e7035221f448084a7002a16f401280210b6e006c45b85a5115a1a3c33a84e71252164c411882f100a21b43cb88891152221c64a8ac1113d2226a19889d06161aac3078b9b00e20344099487d8eb2082a2d2c58b0ed6082a0d4c0e71202129c00a80250042006c0d480f30b4a227c43e88a9111222b40c388b491171dac45348898a2a4c44411880510da221c44b88b6910f1bd4448487d920206a407980e70036129c2d285bd0b6e2dc4a1988ad113a09441858897116e1a3c33a84e71bfe1aac1328e2a8b4b2ffc56041a98036127c01080e7022a24042538da281cf20c41f284c917ce2fcc487407390620f94264807301ce2f9c44c40e79202129c9478895226e208c7ad8831110e4d340e183ab224606240c7888919c2222a039c073093e005400d80a710fa240425380e7218a230419240e78a2e2404253858b1252163c00a8025251e060424f801b014e0f94264883110fa2f9c07381a91fd624620d4c18d104e1e7c0b58fe51239039e46e88e100ee05ac65c407387ca1324418887d17ce145c48084a70b160f841f1852916e2509c494858f104e1e7c0398ac72896063483e81a726922312039c5171202129c2c5883110fa2dc42949427035224a42c788270f3e209479d882310da16f42db849f041e1d6434783b5002a0094947818108420f942648be708ae0f84451867526da03a407880ed21560624a25892f01ce376c0d384d711ae01cc29f85a49147145c1f0893111ca05ac26b818d109e1b4c0d39327118d06a643e83e5099220c45f385171202129c2c58015004a24a4947858f0302209c3cf944b0a52509c1f083e3078e3f146e38189034e06a40388075088618cc2db801b11720944446c35f1b8121f624f858b120200540128929251e081c0c0887d16e22234455816b28ae225e3a788b4911b145c253858b1252163c4118f5b111921f628b84a70b1e208c7ad8015004a06042c582070036029c43e888d8316070c891487d915222ac03b88969063127c480887d094e234c24488eb10c6209c3cf8831111a145c46c88a301e6062c84648d98a2e14a41f083e3284e23640c68857117618cc2218071034e059c568816b11dd20c6480849f10fa234c47984a710c6208c4028f5b07c223dc86b857711de20c447c867525fa1cf462d88a3075603a40c981ef03ea23a2418c58b12521cec2c386f9179e1c6c873883091af19d437a848a90c70f8489b88ef21ae23da244c8f3120221f446b888d0912208c9a54489881a129c40289270912218c474492781d203cc451917111d1235e210887d094e005400d81a300ee4fca469c76b11d1225e0b58cb6893f127c44b889b8ec623da431c67510c5225e24f88e8912319d485c48638eb223e224fc891093e51445608541032e2e4c37e858b07c200541f285af0782202467083830462484443191f9117e2dbc92d83190509218e00a85af04622b042a0852d07c2009478f90d71f661dbc386831910c622fa24fd4550b16513ca288929112224042de85b7251e249c104944d104620944138f5b100a3cec3cf849f0ed61a3c44b88d3113624c428b84d70da61f7446b48d3862a00542d7867521d203a4920822f1db60aec73e4897912e24ac28b84d70da61f74469449f87c20f8c252849f287a143c3b588971236062c0b5852922dd249e00a9451004a4a3c0c0858b28aa24a448085bd0b6e516c347944d104a209c3d0879f28b212946e48e3b0cea)) (q (ReplayFast.packedGroup 6 0x1ecc07ad1b7005200bc01b8b7317b203d45f5421598860d7c12b84c7042a3e143d8823520c208f4626859d236e00ec0178c47241a2dca11ac257098e000402a91b727162dcc2ee8c4d241a311a10acc4306be13f427f82350706095c2aa8553099613341d28345187e3df42d0832681ef00f426484cd01724aea07ac4c7099a06c40c040eb81d6309415b8c1281d70b241578c4e8167131c26692c680ff13c427940578d761ad43608ab500fe015c6bd8ee11db236d4059811d090603d476a886525123d8467c82530502014c0758e8c81eb1b0435a86bb156a01fc02b83e7268e03d4944886481eb35ec76c845b1b6a3b84241811d029a33e44c284291ea225f202bc07f0d82015c1668d7680af01fc36086bb156a015c1668d1c80af01fc36086b50d761a4402b82cd1af9015e10a80571ab60b946b082b31a92179494482811ec208bc6538d750052016e09082aa80af120c1d582cb08ba0a9c08e80b308ba120c07a80f700a6016c02b82bd058a212440884c107be4d649f38822858b117431c86770cf216742fc82c507be2034410865687bf130428a84be858b160427787990f5e21d485b42bd982e4a245ba42a78c721e343c888210fd619dc2ce8656842b120c31c85fb054e19dc42287f3042a0ab608e878a842b094c43285e525123d841178ca71aea00a4480407f8d821ad435d8ab50d2201fc17282c105860852155c459101d0a9e2fd92390f8619da10acd911b32357c690812310ca4a24656825f0cfa4b420aac79b0f0903ae91c87c10f1e03d203fc6c10d6a1aec55a82fb054e180c2f29289050205347b0822f268e0034014804b04a20db415e807f058a0aac6448ebf19de36c422d812304ea252a03fcb8d04ea2dc40d280eb055a346c6b4807f1acd03ae6c88d6d1b1a34846c08123042a02dc1ef805302aa03aa5b8c2c31a552ad617582bf857e2ad45b84b8d994a0ab46564b7185860aa46b64ab585820afe15f82cd056e358215fcd7b056a3a9215ed2bf171a0aac75842a7854e0af416282ab1cb10a9e15f8d55054e35b215fc2ad057e351a50fc45f1915263e22e8c8c930312e425e8b3492bb257425a84b112fd25764be84bd16650e6658183e916410e5e1cc83968f1701643c5480f920210a43f9880f27391e2e059878a92731dbc403c70d0e711c063808806926f05740c04933993235d2498c1c9225124ae2168d0e92530c249f2492782562602492c3cb1e45248e0fc91b8923b159484544d78a1e135a3fcc5630ff124660458c84922b144ca0049018baa3d9a357c63f0d5d23ee020936891f32ebc00d4455819211521fec57307f923ce7f492ee8ddb15dc37648f18aee42fa477c4a925f923b625a92f291d712d490048e581424682470c08720091f5638387d491bf159488048dd849a0e0a46cc03d2235234e0b589b6918f1ca487f48c5834a020a1ffc04913de11cc8cb912084db15cc1ff425584da095473182611cf1095612d82551dad09b674a8e8904da3922460c695158d22ee45d88c11e4209dc13a8ce2918322ec66f8e8704f23a4245dc8bb1182097c1308cfe918322ec67882671d9122ee12e826504c633da435c86b11764d9c12e82651cc921ae460886b04d209c474548c19c8e391413b8e4a9177095412d935a917316aca0748b78932263a456c22d045616ac00782a4915338fc45486970d3638f2454ce1d0d26386a451c4e30af1227e338856f2022257244ecff50a163ef244dc68d27a1225e04e90f6911707ec61c48898a0e4f52441c52d03ea43ba431c3b3242120f67eb848a89bf3ecc1a684de8b6f0d1c1a484e489af05ac84340738aea44ea00dc0730eda135c453801b110620f4489401b80e61db4039801b0ae2243a00dc73b00e6135c48085bd004216dc00d88830ed2242c347867510c6045444080f3095236fa431c5250b06218c4448ac12066486446d88fb1e8a23f2431c3e107ca0f8c24d84a10b3623f443188fa911319d4905888f099e0054012943891071db40394863a3f210fa41ec75700e701cca1f8906844712a411145a58006387226bc4d70b4a1db4474883d1ef2223c3b4890b120200542de80250b6e506c482818102d61d5c489868f285120f644089010ed2242c2548015004a07dc447941b030224140b5890b120216f42db875712261a3c33a8dde8b4b01cc48380730b4a1d6449b84d71106240400a85bd004216dc06e80d10ed624cc34783090cea0f6c6be45a580e61d6449b84d7120220f42d28675286120f63ac85bd0b6e479a2d2c883002a008406e80d11a81135e03984d711e24ffc48344d783f64d7c3b688e881bf1494a15407381be169403984d7039251448bb891289af218c47c407380e6226c474407380e6037c2d2883d1202222439d849903924d7c1e384d69113414c44444d78ac6162c1f081f303f2164c44788251fb23cec27c850b11a2135c48290d7143e1bac45f84e302ce213a26bc51702d6135c884884f0da623ec7d188be911307248bb88da90e303a45eb483d91da4ffc47e45a581be01cc48080150b7a16dc2d785a528a620f449088ed094a21c434789250cea23f418a887d104642bc9b688df01d2490433591e1045e219243ec5650b2521c63ac88fc90c71d3c47b483d8b4a20f44858763127120f648084990ac6164c41287ff1063112c3d6c65501ae) (ReplayFast.packedGroup 6 0x2e6e061814e972702f49d04b8d971a3a6c15d8e50971b0abc1548e5c8f9718f43e54b7587c6123c00d4b738d06006c4b54b718026008c0c08fd0966b007c91542498e0e1dfc1a98225049206040cd838096673aa416082a91ae12ad655a8ba9056a30f255ac2a905822e92530c01d0022039252ec4c727d1287e128806121e5279e05e924893c7000c71449df82163d0a0a4cc3522ea04140a449318a4224c24d3c03d01c9263e0018e0c929700f446c939a926315d483791b1284524068d88fb2918b090446248df82c6073a462c291118a05049c748c585220bdc0a088d8909300440b18f90904309d4737481f8b4617fc4354811803a004406e480f801e471a406c1b1007e05fa3f9c5ef22691fae020822a8fcf403c24a411f860604ac08f8db28f8738f471b84271c711c0e344870326851ede3db8dfb1bed1ede3db8e2704ae37ba3dbc25b04ca379a3dac18b0a2e237a3d9c0450ba91ec63498d3c8f5f37346e786931b951e6e3498e2e8f2712f43564791873e45e41d2478f8f1e253c258894a8f1f12f42598a608f1b012c8ec85ad046102460ff809103691e2e196824b06f51dd619a86d08dab15cc9fc426b84d609bc13a8e6484d73b241358e6c8d6f14942cd469783ea064c9bc905a820f101427140438ab2152406d810708f2010c0a5467981a240da30ac0a11fc1182611288328bf317e487b41db83b644da2fcc1b50326082a274c8250a5d075e3c987951eb620a427481d68baf1a5434e8e1c8bab060c49b835088b73c2c20442b1879624c201ac5d5006a0fb2092ce19198a049469d413d8bd62dfc158402d8a1a00b42eb407d80fa1824922402d88b61434263813d005a0ac67c38f6105161112016c13f17ca0ac416a802c88b704fc286845b17f9176e2d4927a88b7143418c85d7027215442a18479027a10fc09f859b16d62fe4214845b166a2ccc0848b308baf04e409f8b988ba31b6436845cd8aee11f219bc3370da1168628f850c8b031794145863489e715dc23c44ef870e2b1a264c21b043a0be2260c00f215112fe2f185e11f65117656384bd12c5100e38d872715010f7e00880a8836f40040db438fa58a19b21b2c4cd27910c9e1e3810e81df03bc50f8c8e858b0b1434b86a319250b1664d869d191d0af65f08c9d09a23232155c35d158d085610e84cb099219142f585c682ab18fc2f387330cd103de27e871281eb131c27d84f11eea100c021844481df116c4c7402f81de00bc609815501ee0d3415540ef805e304c0aa80f7069a315c1a38c3f0d8e31042a98555074e00b461d821909fa13fc2a1821525120a048358b7318560d740778ab906ca1ce43df80f525a2314a10ac253005e304c0aa80f718820d3462b8347187e1b1c1628047098e133462685cd0daa1dd43f3838e81ef00b461d8215058a00bc60992a3057a055427e84ff188203dc1a48c3f064e09fc615838106ba1ccc564432797b203dc15e8c4109fe13c45b981bb034a1ccc4ea40f7858a131c4f78c47005e304c95182bd17b213fc2788c57064e13442ec89cf01ee06ea15ecbd9005e304c1628155098e13fc27882bd0692315c19383df188e13442ec845d254603dc0dd876313c903de12982c5005e304c10c80f7251209fc5e18c4d185648cc52e86d688bb00b410a8c3a87bf0b140168c3b098e27bc10a43279882131c27e84f1034a2dcc1938c47241a1c4a193cc57005a30ec0178c1304320b140d28b7301ee2f0c5f58141098e13444b9812318910af60aa83530aa615541d382bd064e00b461d873304290c9e61f8c4109fa13fc621837f06b62ae2165c16b138d0b160168c3b05822e8a153c4c7099a13fc2788185037505560aa82a717450af61ec8bea854f00b461d802f18263fdc10ac2c3189d05560178c1302aa07445ec4155898e133496c402d805e304c10a8c0317b200b495281d1174500b61538b73005e304c10a8c0317b200b4129827d051630ac6208c4d00aa17dc0aa8c47085a23143c28b87047a0d641ae863b187d055602a802f1826300c5ec802d098e3e1c8378421069223140aa8c3e842b00bc60984fd09e2315c10a82ab05670a2c38942ab805e304c02584fd09e208bc2f28712842b31041538b7317b200b40178c13098e13fc27881a503760854129827d051630ac62680550bee17349db8c471f0e1084a044215854e2dcc0d2802f182608642a98551098e13ec27e8f61188e13444d3826304f630ac62685e505b6180c16e8d7f042a314c24a89e713c619d44ef42a7805e304c27e84f116fe4a2411ac5ef0e25085635e86b7255503d62fe80f4805f3104017823481eb132c26485df225500be01783db17d500be0178c2b05b215542a983a505b62f0c27d855105ba12546298add09063122019c053023e0202017c21504ae131c07a87b50f1200bc2ee85d70bb617446238c4f18ae31344f7920d17462dcc0198055054e020403e8421034a282c5ec402f842a00bc16f8234805f00bc11ac2bb187500be12b80f5005e311c01d8bc30422314c1708214805f00bc11a42a7823204945e182df187500be3db881f0f6a1e2412b84c7009231241538c4d241a4e7c5b98421005e015404188c5034602cc5ec42a7898e27bc62785f70d3e185207ac0f5098e0a9a10ac4c7042a0a9e2ee85d7188e313c4f78235858e2e8a10ac2150f76))) (q (q (ReplayFast.packedGroup 6 0x39668418dce894701dc25181329c5f05f4136422184420c92621cc4308361dc26b8c56d098e113462181030396325495e87709127112c71741b7832607cc79e81b68b8316bc2e08d708f170f8c1f28892820f4c7c08343a987823adc1d442478342091c1c043a9918e0f04799878b049a1dc41d44671840219c2727c0a11e71392e07e8f509c8f12c499e43a9865a3ccc1e0821b075138fe00d85851dfd38be24b90a09c1b05e41364bfb97f637fe5ad93429bf7087c8174c8f878e044c647848e9bbf147c37590129bb7142c7d14dcf83920f1c6e746ff8dfe2d6a6e7d3cb021d373626383fd0ae63d1c9d74dcb8df63f1c7a390969b7f0fec27144bf8dd6418c25f8f3080e701cc6df4dc98aea1b8c8d34dbf8dd6072426385890e4237242ba8dbe9b931c840e492af0b1215d40e484c71fba435c02686e30a3e351c79291210f064b247e385c70c3e1c4a6e0c04f0881214e837885290b30f9c42c4cb78ae6041407d83c706322dd48558f1b033a37040138869196d370610d821d05ed36fe86b8f891e4936c626e86349b031e0c3344d7f8036463a437c86f06a135c65b983e52292006a6b0c55503e106fe37a81be9aa7064c1bfc3cd06fe0e0c197824b1a2135262fe82fa810b065404281bc9a8f1c8437b83350ba1349e2bb8fb687eb11ec23e83f5218d348637e880890df21bc1a74d0f9f8e1c4a678c11327c5338e1e693a299bf0f0419cc1970dfa338419c4cc583920f1c7ec4cb98a224652645c6e117f532160bb93e098b707241e5872705ae0e92623c3d11136460400d89de91370f4444d81130a1607ba5aecb5d1f792d7e1e882fc96bb0f2c28590aa883f00640c8841e8c2717d43094b5b8d1a006c7d74ad382ce074495c90f6954b1be44924a6b844a4cea519c4a1188d289e07f806e91db0f2c24f480391da200c92e49e5a7ae1dc2409c1ff07620f723fcc76b0ec627943fc881317e6316c5848a6b12e614bc4118f5b144e1d6456988130ff2065c62d8b0913ca29ac4b9852f01a62fcc5ad8a2709664e040b3882f0f2e14b49b781bb00e204cc552830b14652d6e40987f917e6289c4f28a6b12e62d6c3ac8c5b161214bc4118f5b15a72d7c7888ad296b7204c3fc8aa7832e0ec46704a6b9026218c3fc49e58ec61db45ad43a99e8e0ea42e344e98f4213a2048c1770121264e5608696925b19545ae47f98eda1d8c4f28b5b102624b44c98ad30ed62d740e48c5b161245dc4b980d30ff229ac187866d01c619541848d7a932727945ad892d190924be2ab8559074524b6409892f125a264c5534c5b8eda115c124876316b5315e1db93b4978f0edc5e34bbf8aca455a5a8c2ef02992cee04f8bbe95df0c549fd42498492225656f88138ec62bba07dc0d908a2073407d93288493092440988950b162cec50b8f7924360f1c9d6897301d2044c5a88565163e164c417879712512dc618493da96a312f42538b5096a7196c9d24b3b8ebe2c824e2c627222122ae05193ec912b204c12488ab112908d62f2823491570f040cb8ce1151122564098b0915862c8462b85650dea45040df85150ce62bf43af92e9163e19d458948138492204c5844893892a006a409c813032e0ec467088929123113434690df2685204e3ac876316be1d8c5f98a270ed61d8c56985650dea45040df851516ba19cc33a8b3b25d22d4a124c89515be225444888131642162c5848f170aee2a2419692f50dca2dc479287ed06a219941d58249205a22ac78c49b1894a4db244ac76315de1d8c4488895228e2a9a44ac8911612224c2c583b11d6e0cb41bd839f27660a8412682e9040e1f74981801b1f59224e3b18aa69027273c44889e5138a0ec444a8893102626c2448cb091122316c6458b208e9b1be43a64cb7820a32660a68c9581b240e2649c50b09f218bc3894c8b95de322c5694c8f8a1242aa645c9e51916323c3ac8b5e991f323c3b5830f039245dc4b983b5259e1f444178797104621b44978b5d097a03441848929026603a403880771e362cec3198f2f279e2d4c38a88d6991f1f44413879f039245dc4b9885714d5322e64289e49913192c5044c85944e40b43ac915a98b72a9c448cb090ec6273c5618adf0ebe224462bc74f164522463e8882307421bd4390886d100a15dc2c58903120a2c7c50b81c9078e3f6427c84ff0a1206740cc8be706fa42d42248b1318ae22440748afd093e0fdc04a843e98af19d490a4c5387ee460a5a4c82f0f2e19e2584cb090ec62d22627c19719950ce619c8f1e890f121c8758f3494c719545314c4d989a0b241668d52989b365c1638e7e98933f9c29a90d8988f146403d942e988715bc1be43af843a087c1d74c418c5e0a4a542c9ab150a2a2c54190c3151130fe25590dc987b054401e814e98772dd418e918d02a130d61e38c349873040c2268c16986b1a0c8cd4c2b94c247025e7d443055e2f3a33ec2610cf9305e006801701c9304e1578ce68cfb19f49194bfd89ea13dc3064beb9a4e329c0d28d7297b31c841d34b7587ca2dd25ebcd75056a3a7a5e7d4430552398a5e4cbc9055e0aec7004bc99bca0aa46f14bc387c60f94246801a975f2ebc5e182a9058639625e1ce67056e393a5d7c2bb05923c525d4cba91ae60b0c6c24ba9859a0b047654239866608e25d2c3e307ca3fe400d4ba3a52a15724d3c0bd134d) (ReplayFast.packedGroup 6 0x107e266841e897f147c25f48858b8240f2304c3bb0c1207244f092cf228e221425e83f70fa220a4428882f0f2e46c4184892901d2461485584f90a16067438983db0c1e1aac339878b05fe276c93a49dd8a3e0eec0e489e1259e276c2858fc721564fac7ca49db8eea26a650487128c13221425e83f70fa220bc3cb83bb0aca46c44d488f70612034449488f5157204cc074896100e201dc5238ae9061e3e8c319850b0532320430449a9897a1f444178797218a0c2406890b1148d221657788851335042e089801b021522161fb83bb15de25a40e489e1259e451c3e889a91046258c4ed90ab09f2142c44291b10e261dd43078a0913ba25424f0c72b224927763e8882910a2213c96d8f651315276e07489b122f126a625284b1096e26444c5915113050fde3b189e90ec60fda44cd16708ce219224acb75187a03e21fbcaef138e25044f68bbf105e1e5c41287ff104621b425e83bb259e07248a38565236e0f6c44c89bf06120344494813301d201c460e90ab0a12067424a853b0e2a497474883a507462774150833514d626a433c89db07ee460c4e2c61f1389125637a88d70916278433984950892113492e89dca36f0eec8c280e912512bbe1dd8aee8cf703a433d51b18da61bac26b87f88cf7159406884bd0cf5010e226810306fa071c0e28043004d205e29588169e1b064c7a0817102ee042c78651a7800638c28c8cff3163d3fc67f884b715b140c6818884ea2930c448c84425898605ac48a8819084a069a7f8c4a509622b747f88ada9927324c36986eb2291465e0b5899ea32b486c47388e915a9462e6148ab8a2f3044c4c84e3f8dfa31f471f8ddea2ef32146e74ee3a43625ea3efcdd71daa134477144e78df24d0c8b786730d1a1ba458c8713094a139c3ef51758a1e493a8b7c6f91bfe1b745fd515b89a2385a21ac07b096e184421a5157841e277a8a4c4d7164144e6375851f1e6142ee36e90ba97eb01fc38948598c1e2fd2218c51f08621b5221bc43710b2069a611c3cf184536fe28e8dbe98471c141208c2320f1205e0cb8177013206ea230c8170a7a1182869ca55070e2b22853c16b13553d5637e819707013cb686990a680c7018c7964869889619d4401451b8a3621a4053805f00c63d52895c77b15c5144e289816b034d405e2b69016a25324fc69f51218a4e445a88ecc9508f5443689c89148ff718443fd8a32a00b0c240688dc5200a34ca111c2231e21442650e83ad1591277e8c089dea203141c7d150ff89524e12878c60f11d543be082814a9a3b330470b842d1c35327e0918129193d330e0938d1c8653330c1948e26a1db000c66347cb80a61f2a875c4b112dd43a60c585172119435645b8994895712ac5854f8b82ea3e2a57dc8fb029912ae86a84ab09322bea59cc49d09662c5224bcb39167a2d2c24b8b54966f20440e74b3196622cda873c52900c610f2871c19925e1437e1cb82fea1b70f1c17f4fff817a3ffa86cc1e10601435657f84971629299e66e8f1901c5253e4a78a6709724c9452d50cf8bca0a04117800d0096413493a50c7801a005c06e50c38a164be285fc0bd2299219e02f8866a173152495950b78a3e14a47c34f7b8a8e3dea85ac54721a942a62a4910ca143082c84bc19303e1422e09f9406a10f083c0f6484188d6210283ec20b28313dce2f28f72a0db050c01e902492bb12ec4ae433fa3d60cfa835c1452831418e27b93d88b43131c2d0492d925a2c2242ec58910b9418684181f0a0770e7436783449fd33fa414c5039808249da81bc047009e11fa7bbc0c300cb04540328f76931302a4056852d278901960328114806710b401946b3843a3d1c9b9428f8c7e1acc2ef85fd0d5e0a3c3a7848f0d1d00ee2ee803b04b201542149363246920e600083ec806700c42e78033107248ea4bec97d130312cc4c048b7916e26227cec5eb16fd25f64be84b11f3925f64c484b712f940d62f490da9843028482e863123152cde6108b37095a2d12819c4ad130d40be49e89c900f2268a223c4470ab9350e2e594169a73348c69c84d11a8540762d685bb0cd1404e326872c9c83000c720500f8ad62c3a802c811258d3fe6792873926e62eba7f4c03d21c53f9e3f5822b009606d246ec1f90fad1c1e38388dc9faf1134966837c9f7b27a432a89dc9f6f2cac32a8b0e9f5f034406b896e9f233f745444f85875a433a7bcccfb03793d9e7b3894900f625b27b3c07700ea29227b2c16702d64c7c3fc4c498942146437a8675081a31224c9c3b91d6e16244c94f45809211da7a1c199038a3f6264cc44d0206326279ac311026e0bec14086c29917322c38185771e323c949298ea9250d0cbe0b8832f20f50c9e0e483269e4705dc8fd4f15801e3c52790cfbb08553c7633186c2936319d44d84f179bee09646f349bb93760fa44de4f1588a2441204dc62b01364d72786cc811a212fde5e18bf69dff03647b24ec98dd2481a754c72b2531313e37e8c4e986b044c61a405b8062016a46cc13722351e3634c8f1c8b830f8c2e0445f868e1e3201ac45f00691dd639487748ba31bdc2e84135826a23620aac6b102a924562b489149c1b14847064ea5a7064f3a711ce23067d3a4696790b49d174e0c99d4dbb87c236ea67dc50519f53a1e2c292b09cfb1fa4222496b9e8e25ac94d4e6d83961dc48c7824305fd)) (q (ReplayFast.packedGroup 6 0x1704678832701d205dc87b8071013245d41b48591035220ba1fbc13115c90cbe0678131232a25e20b4c1310911002e0b4800a811b205c1978193079a354c0858d110a0e023497343cb82f61bac91f922710390da6985930e863f0c2c48d42f3897a43aa14dc4a7162d09c687b852d06ae1c4c14680a98a5a43dc1ab8353008202a400c834509961bdc9e2416d8b1a12dc308816c82eb159425c8b490e8104c63b5813082af0eec4ef4131877604c418780cf03ea0f72098c3bb019e220c3de803f0a5a09c408b815703ea064c2c48c15230207bc2a4855501d2017491480a902ea061414d80710262211c3db8a3482632efc25e882f0f2e4fd40984175819e07d40c981ef01d21ddc44180710f7a00fc0b3811702ae2fcc2c48565201205d41ee87f90606143c78987c726fa209441786d31e761e5c8f584d5026208647ce914d07ce12f434b847b12410b3e3498eda8537483c5c1804b238909c606787bd110600fc0fa827105360eec8b8918110f2042a14dc271019e1ef4441803f17e607d47cb887b021645c20bac4cb0dee05d44c44271a6ee033a0d5c6fb20a905d629686dd0dee492a0abc993019f05d4067858b0056083c0d58a7504e2055c1e588ed113a0bcc14d80e91fea1424339895313561f44413879f10ae28bc4118805119a226c6238a870fea1314541429b935606340c18a89214e454c4468dc682af033c0ab427182ea033c2c5802b041e254c4d587d110462a4453e8271151a1d7c547427198aa03a408990ff150d06ae06781750056162c10787d714f9033e3ac87630356033c015817512b61dac3e888270f3e2abc1388a7910ae28dc18783bb105e1e5c55684bd01a20c244948133202a03a40388a99215618cc8c1906f053109c63e888231f82484c0748aa321fe1dac55641ab82ea2a020c4cfe11535033e3b18175136900ae0ba80cf00561d3c54740cf8eb200ae067875f0055033e0ba80cf151d055e0ba8a7c819f00ac18f8188805706ac577817504e22a44546810502ea162c53e8cc509f206645478a75031a232c46688d1119e1f44413879f0a2e162c14d884f034e28bc038831100562a1c64c90891b922a12015c5170fa2209c3cf818d034e45f442786f5104a1e84411886d100a15942bd84a50cea26c444388d71a2614fc29b88190822074c9ba835b0056033c0ab87848537059c0b58f9084e32bbc0ba905314f906ae5778175135506260fc940d0776041424a417584e207240ba83f70b160f0c2e083c7198a27847a184f9031206743af82cf0a2e1f4464988270f3e0da4375829b21a620ec0d5816709c63ee47b085471d2236fc02484011ece19bc18c88648537331427c83c7259e170414d4369a1a6454c59042cf82ea0fdc3af89d4853738bc65b915684e305d43af829a82eb0fdc2c5827102ea0f1c66292cf09f2142c16782b1066a3b246ff42cf82ea09c42c583f7198a142c27c83c7259e07244f082cf07ca323c00d42cf93b61b943b7417582ea0fdc3a78ae485370fdc572417587ee2b8c1fb827115ca27043e885170dca43142c4857b1046209441387ff1e7640fc3cf88e911ce2ac4573818d0dea0a6c56f84c70aea3f7428f817d02ea042c191900d170a0b3a191c6e50e3a1c7c8f58a09044e343a167d0d707ce194c1678adb0962035c23142cf8a3e15d496490d7098e239c474935308d219742398ad9102a3f1c25b84310816217214dc16b122a10940d383e7264e2b62138c4e718b60fdc39081c9078e0e9414d83a30646162c662850b09fe062427c92af18161d3c03986e504e207241e389e1059e0da456391f7163d0b3e3e888270f3e209479d88230a2e15ec51d88bf14ae293c37a8425059e29221b4c7d110522144413879f104a1ffc28b81c9078e27842b2830706d2213c42b838702d606ac1248973164601ec258865501ae1194619810515fa11248528b1286d31f44413879f207e236c56184d7086a2af4167c9c50e2509c64e989a31372275c4e783070dea3c4c411882510521f6c3e78851139a272c258865501ae4b6c167827104b60da24e6c7210aee3c941be8653262a273262dc4e707ee159462d89c115c62ac4522818d070e25844b38ff11f9240c456f4c5b89ce0fdc2c58ce31382239c47481c7038215241e692f5033e159437286fd06fe1c1c7ea800d1e3238fc3e88adb15be209406b816b21c127061fb89c089cf0fdc52a8b2b060e24342c58ae5198a13e42c584e70edd2d0662d934293bb2b5c1c38a7293333c3c8ed891a87ef1dac1fb491b8966475a304c38323d50fde3ac876313320fdc3e888270f3e182481a8ac710ae06348d888251e76145c57a8a6f2072069c7f28071123627743fc891507ce3f845a0491b87c23f8448d503982ce05ac3fc851f13ba0f84271503587862bd24ccc6090ec62bbc4cc46098ec618227b2c30912521aa407486531faa07c2611d28d18452cde05d8b3698430c746104b3196ea467a3e5c1210f95125e598849692bb045c4ae4e6da512433a019c2790065372e0d092d698fb14a49a24c399872431a50bc7f9142d0a0e141906c988709fc81c49319fe624c22e2c473206917062e285c08ba31c742e84487893a121a264c4c91cd930f627e8dca94d7004c53543e387c6310a1fad33107e9307663e837e82930eec0a44849803a2122479c78b11e5) (q (ReplayFast.packedGroup 6 0x6a6339868b09163eb437989da8313089479180970e1a4bea097c76b02621fe4287812f23161d6457b412f825a04c40cb80cf15ea12f43fc850f0aca1644417879701a20c245698f36825b062409680cf0ff2143c7898169136a1fe4789850f019e05a42c58023022e081c9d98759025d06263fc850f019e04b478989c702d3209c3cf88250f42208c7ad81c302d6062c84893cd27dd04b6098802313fa1dac2c58023019e045c10393b30b16008c0678117040e1fe42b2899f232e28ac503900512c20c3c4fb40cf8ec604b4067895a825f27b461489be825b1d8c0978863025a1d643fc82371e26209c3cf88251e76208c067850f0aca15ec0b488d3136e29ec3e384d5205a062c8b483870da60f9c0d38361147201c40d4818882d3143c6148a78825b1d8c3fc8237019e05a478988270f3e208c7ad850f063e3cdc06689b5031642440d380e902590c7e0b589b4846f1d8c067802313f9076e10393b2822305dc80f81b48153044405441d987660c541a98f9506ae0cd419982251d22463c04382431d4a0bfc17b85fd224d033e067812f0eb21fe4287856503b23c4c0ed82370ec6266a11bcc290ec6258a0edc8251e7608dc13841d980461d8c4a240cf83b604bc3fc88630aca143c78988251e7608dc3ac82710ec6033c78988231eb64adc0ec88270f3e209479d850f0aca15ec8a089ed236224548a983e713ba0d8430a84251685033e28792b7211a03a418a8f13104e1e7c41287a1038626fc0b593ef034e033406742cb85420bda138c3b320ce3e7c12682e90fba0b9c150878b1f59076e097886303b508de10f821910dd076e09781db0eb21fe428780230aca15ec3b18a2d232e267c50385910dea46c40c6884f1046209441389f71e761e7c48a842507ce185451041db80460ec46848763133e46c43ee412f8eb204ba0d4c18b084905a60ff81971e3e3dac0ae8c56825f1fe409781690ec625a20b4c763004605a450781c328922aec9ef8b8882d3143c0988c2903fe2f1c55c413180462832097c7630ff2143c01189691e26208c4138f5b0f3e28344e382cb0316424479b81a701d20334096c315019f01c40a6408d8a4208dc64291cc80f312f45b84023804604c403c875512221d7c0d44079825a023408b81310b1604bc03c80cf004604c40b48ff3152101e6096808d022e04c42c58079025f2a944764079804604c45918a910262008c596850f1222244c03c812d011a045c09880cf27c60f1c78693c70cf501e6011813102d2033c096808d165a12f42b2850f0b1e209c81f87210a5a2c1403c8cf1163501e60b28913032601e48bb8a56825b04c40118ae70e9e0fda03cc079285d0236067802302620234096874f1dc504b6046802302621d3c573408d819e008c098858b011a0c7c37c904b124a23b2046c96722e62b9a011c0cf00460cbc046872103920f1c67893cb0799008e067808d19e209c406780230a5602340988565025e2c4c12484a7089614bc06993e31046209441780e9100a1ffc3cb925d26fa04b458f830500e2293c3188486825f0cbc3af82711e2620bc3cb88250ffe208c402812f022e033c011852b011a04c42b293e301d2034420084b326fa24a40ed93c7162e01c4319848688032c1c87f8b0c825f02340678cf108ae09241388f13065e02342bb913b0e4220bc3cb811700460724067813108024f8c1e380e92796034409781db00e20c0c0c9875f278e3c343198a0521ee41bc6018fca880304c425384bd0ebe2c5a18fc131063d008e04680cf19e20cbc3af808d065e1c8400d80cf0326100401183cc880309c4098811706d20cbc2b28593105e1e5c41287a11046201404680cf27c603a406889290802076c58b8b0100e2485c449853d08922c340e98be702ce4e9a138c4110ebe09c2208c08d0e7604c406781a9243621fa138c08d019e33c404680cf0326006c197872104e2008e00980231b9d09c613883cd865e0234067801b0326435c7ee804d02e60c9a197c1310e760c7e48681a884e3023439d8131019e0cbc47f890310fe24244389360811b04c4473873b0352023456f80cf1fe629f2054c41b123102360988a7d01521044789882f0f2e20943d0882310da10c4067852d0262239c39d81a911d2064c3af8ae3022645440468adb15621bd413881672016070429f873f03e109c60678193026206ec7a08071063e2912054c4110262239c39d81a914fa04c456c84b91e2620943ff88e911ce033c3af86e515c60f340548adb01a60fa432a8462815304c447480cf11ce1d7c57186e515b212e4789882910a220bc3cb81170a5a064c2c485770152059c6038679148a0c8c39c8653061203447a592ec815315dc372852d01520d4c13883230d9a1bec85e43cd8a5a064c1e690c50dfa3cc4383837f0c6a05dc21ac23506ad10c60988add14fa159420884a70b2620a4428882f0f2e208c09888e70e7606a406781930ebe1b9457193550e7a0eac7b244118262239c39d832f865e04c44a984112436033a208c32f026229f2197c1a90262033c2b2919512ce4c143af83c312ee257c37a832f0a1e162c9b08675094a03a468983ab093d1006589824920fe2bf20d4c1a902622a3a197ccf112e106a619780cf026246540b480cf032606a40bd86eb247e0f2c7a08f6106ad06a609880cf032615941fb816527c6) (ReplayFast.packedGroup 6 0x6c38b8719002a008406e941b251e083c5e08e1d090a501a00dc73d0036044c5ba473d802a008406e85af0e7e1e0415f830f0e791e063b585bd0b5e1e2a39fc76b0b7a16bc3c0873f0f171d8c3344781804200542de93a10e3216bc117919d0eef1db4103473f802a008406e873e8e7b08bc39f47198e7a1db439e87630e321cf6487876107c2435c00d85851582241c3bb88a711b624143a7873c8eef1d8401189068e331c6400a85bd0b5e1ddc1198ba50cd21cfa3bbc3e1247e00d449a473f922e1214432473da286244a395c71907cb0f9400d85bd0b5e2dd45e187610d060bbc1718667057d0f961f083e527e11c6600a802101b91c5e485830911011bce227878308ed1b368b784358dd210d2351c3c11f3d0cc619890508d3b092c5dc43a9865a0d441e083a9232608d234bc8c71e0626a233dc3c10e0e1f6230cc46d26e1172e34590808b4f18a489745a5833e0ee40f7458f841e07ba2c6c29f1cb112ae18184ab0a75162e5928655161515ee06c84510b9914fe94a843b14020e4443042cf859e3b5c76e86951dbd0b3e167869f0d323b82167c2cf1db114ee5cf869d0d463c12255c69b0d4a3c021b4c369095514be15b8da889c7138c16482c71a7d138e69682cd1be112561548d2509a2359a0edc2c1056a374c2688e9e83371694154898e821b098c697400b8ec6002c076407980f20aec1648e1c80f337941618df080171d8c005926d021a002c03c86fd20de00d428f8235267208cc271809322c904363b580790016076c01a810d0a3e0c6c1d8936f25be44cc462819b01261c34432817f2345043603c8495001701e418a876b021a1bf4297822d046a147c005452f87623adc0ed807911ba00d42b288d513fa2ab451b89b5060e145c3e890e9104e03a481f852f153214ec43280cd1e6e059c3628a9f235e12c476c453b8cda13741fe8fa902aa23ca297c30702da4cfc5198673235e4c0c55141db80f20c54409807980f2451c2c581db154e01e2290c0030f8501e63b5876300f105d669982bb1a5901e603c83b10046162c103803507ba0c0c187802312b626d455689fd146e03440ba84bd00ea26649c08a99237a2a7a03cc763006a065c37e8d21004615944ad8aad13fa28dc068817500f22a6407987811545139e96185df1675135621b82fc89a721947a68bae898b2d6c611412f869204ba24ac3b12805122e8378900890f504c8e9448585ae0b543c5446587fa36c2231c5730c3111760e191ad2085112e1f98c7c80f701ec5794437821235fa218c71127b910965e18e4a87bf0f7c4be897f2066265220dc621052d10464d0894700ee28c2207c621266d10062a9854d0bfe41021fbc5311f090f7e4c0895d167a12bc5a543cd9d1e3b9c1338cfc865f2abc53c83a113f90c7e0058aa8846f023c88141d386ae05741a841ab8a5206aa0d4c0ed14d9062627a8509037905ee2d68340826305ec29086eb079604b46ed8f40825b0d5c0968352825f0d1c79084e2825b0d1c43b410d87624b3c13840ed8eb201ee07680230aca283457b8aeb00f62ae43b58e4715e901ee54080ed15d600d43b5920322722bd44e3860f0fa220a4428807b11d625a203dc0350ed6480c4e387d110522144413879f207e008c506818b01da2bac57a84b1123a03a489c860f076e1bac47a88f70a3e0c5408684bf15d2151c03d90bb148e48f46449078821b44e430786eb1f4a4b6c523407b8a2e12dc03d843681db1d643b58af701da2a02078c19718ad03b601a92270dd64fdc26e81670262159457a89c715d2145c79b918b059a0b0442c913881970f6c6bb40a980320f7a01ac76300171dac3ac800b155e04b4005802313fa04bc2b287f90a1e033c8a08a79032e2ab42c888231eb620144778aa3097a14b466f8d210dfa0f6c51b830b02ea2a64632902080171d643b5800b038604b40978aa70766059406787f90a1e15942c888231eb600d45b1893b15ae063c846912301d22d640768a73233a02a40c4830f0b0a0ebc1d98e910ee2009c2a385570e560a7c06582fd019a1a2c79b8fad1fde059c7ca40ed819e12f43fc850f0aca1644412882910a220bc3cb8f3b025a0c2c0ba8b431e5e2d348aa91d702ce2b4c03881b521e2134a01ac12d025e2a9c2b287f90a1e033c8a0859110463d6c4028ac711de2b3c471886d0a5a0ebc1d98165006a290c8ce830f031202a474880270e2a1cac14f810d03520bf201ac12d025e2a9c2b287f90a1e033c8a08ac7061605d456585650ff2143c06791410b22208c7ad8805158e23bc567811708ba20bc3cb80d112523cdc09980e902ce01c479781b5159a038c33680348017008c51680230ff2033c0968a2b025e2a9c503800b144a143c2b28591104621b437a88b50766059407689f7233a0c3c0c480a91d2222c438a829f021a20f2076c0230ff2033c0968a2b025e2a9c503800b144a143c2b28591104a1ffc411886d0dea0c2c0ba8a2101da14f429f848b0ce64ba492e8a2281db1fe42878565019e16444178797104a1e840968023145612f408b856501a224a409981d301d201c40b38f2f036a19b40718a23006b0f6c8dd400b8a1e15942c8882910a2209479d87a1104621b440284bd004622cc457867526c2235c44380f101da14fc29d87190e2e121420783090d521aac2e585a700161fbc26a803503a5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cee4f4873b0e9e27aa39dc73b0bff17fc4b180230f321d8c51547998bfe16f44b1803502621e624bfc51f0dd604b41a983570c6604ba3ccc5ff12c6002c563879907421d8c4f447998bfe1d8c5b145ff951a122659685ff143612243cc81c312fe2b1c1d083ad171246444e9497f92fa2b8a4b5c6fd12d517fe011879888030ff4375851f098e067c89c84010bfe223a244c4890f3125f637e86e512d70cb41a9835100960052126c24d10f125a607e8bf690eb3cec886479992c2258c3b08b2a8e871e6443a874292c71db44b043b187623e7a4b0cb6112bb1d8c592495b8aaa153c2ad80bb239e251e81181b486e30f0445983c106e125163b687630b7a04c401a8b609277431c06e8771017a0e9249ac9351276286c5148035026216f249dc023164a2fcc5784935926a44ac3b38bf315e924d650d8767145524ce9e080269247221c490c8cf0e25246e01782a9055e306248ccff9017a2eba48ac1432045244e2b8873889bf137c245491185820b0c6cb490f9a660b0c69f49099212241e48382c105523292484c90f05820ad4484490f97d60aa46b181a51a49242e37291d492133a6c0d28dd2920f329c15a8ce692070adc74e481d9206207476e490385520b0c7604821892a1fe23c5c78b1c71125624a82c1058636346cd84d11a551f7e69c82b51c0e370c2688e1083b7076c59944958fbe0b3449941db83b6125449943cd879a098c13d8e94867b300c2f7926b036903e606d80f8819f058c1cd8c670679020e4fd8aab075a29da029cbaf10ca02f403d8117134e10240728029009201e409b805301060b0c6438ccf1cc63d3c2148a9d1526033c6df86e3153d020e4328baf017a039402489a7019a240c73b8cd91cf610a40418e6f034a26cc4d789a1135a12c414c86310b79020e4108e6680a70b2415d8c871bae36d476c8cf90bba014c2148ecb034a09bc93e8082920b192c04849039aaa3f0c6e8484b8dfa212c1c143a98eda2bca00ac01507511a5e00a86968cf7005433d458d802a1632200c0150801055e00a81569203005495a41d9802a0762046c01501190dfe00a837e808700540214323802a0c8a47fc01513b523f600a89de91f3005453346b3802a1aca47bc0151fad23d600a906091e7005464548f1802a3262264c0150991026e00a809a836f00540db48ef802a35c2475c01512d523a600a8c1c91cf00546ef48e3802a30f246ec0151b99236e00a8a6a91ab00544f248d3802a3252468c01516a5233e00a8fc6821f00540874327802a0c9a380c0150e01233600a918c81fb005407e48cb802a3ea2464c0151d49231600a9286917f005484148b7802a2b5245ac01519f522ce00a8e909163005488848af802a248a456c0152711229e00a931a913b005499946ed802a1bb244dc01524a5224e00a8fee911f005447846df802a1b7a446c0151d15212e00a884a8c8f00543234887802a2822441c0152199220600a92088ee300543b840f9802a03e2315c0150c5521ee00a904090f300547d64863802a4002419c0151ff51c8e00a87228b8f00545e943bd802a3d1a0ffc015106506a600a8f18812300542e34027802a009a03dc76d012207fc18d886307ba0ef43b1807a81231d8c90883b30eda06a418a809090ef16c49604871999a390c1318e5090df0b347378e4d04c63362436c2c910da340412b8ce490db09bc12c8e9290bb21741648cad04de361242ecca31a8a098c6a5485989e213fc0de485790ae39fc1578ec090af0b2415b8e56902b3bf474b82651dd11e8e3d182c9059a3542273c0150286036c7bc42e5828611ea13bc27705760b2476e42779cfe0b0c732425d85523332048c25303fe0f741728fe7012208bc2d585eb0bca139c40a8b9304ba098413b881d856e3a8a13bc2b71d36099474242619d96207476e425d84ee097413082c31dd509de1618e9904ee3a4a40ac815057d213e76e82cd1af1211e00a911c907b0adc74f483b856e0b0c750481d84ca3a32273c2e504a607fc7f38091045e0f742d483b704a214b404242e583fe0f743b584e7175e219405e93a10b5616cc05e821d04a60b9443586351676400c6dd881289cf1dac3b1866d258607fc1ee8253076e14b4042825110d63ed427385df0d5e18d42df8645037a0bec9b2881c87cb22b41f2481d832210da40cc2eb02a120565cd93a09027142427c843e8feb245c16b88648fdf4b7457f8b1509422c923edd309203625d23ecd26910d51f5e29687128f9f13f42818f8c888f0d9422347c384fa49923dece5b058e35ba3d1ce7b058e36423c5c2cd1a751e065638655159915e626c85788e7f1e0439f878b093a129c5a5478ba1aa1e064c68781094a12a44c34781931a261425e8b448e7f2d5445b84b3168d1cf675182c11ad51cae83d810a8e33000c71c43af875e233238bc21d0432459a1d7c3af1191170606b87a28b7b2ab43b18a8c8b5f151c8c44485802a08748a543e5a38608ac02382be87c31d8c3b08a8a830f07fc5454169a3d61dfc9de822e804b2ebc00dc3db2831005647c80150e56006c4834015804a005400d85c1114d00960128517002a006c1f08881121e435c0c3890511fa05a47e9402580361c644474021884e341a00ac4850e32005401281810042037400d8881111e2414068816b1a460f9410744858b7a16bc1f090d70cd2) (ReplayFast.packedGroup 6 0x2db2474c19f11d114e64f285390a6e3e124f2c57f0dea206c3d449df9f8a2b924eec04901b9276e6098cce93af00bc15482b718d9274e10e85b30b7619141fa49b393663d7a4e8d1670d7e245a4d4c9a919e5018e226856f00c5273614f8026939701bc01349c7868e47ba4e2cf0b2299270623e8f5f122d26fe7b3902e8fb71f6c72882c91d611f6e15782b71cdd12ae1ce901282530bb43614123824630641618c2482470aec1648c6c8237046c0918d170252367a091c123272902a67a880a917ed047e2558005023e1f6a4dcc8790ee91f6e3ed8cb093670cb449748cb89560c943ed88cb19611d264d98ed8895712ac3a449b7936e0b0c1648cce936f33e415d8cd893670b2473149b1949212bc52549af857639d24d4c2bb19a5267e15d8e7282eb267c1608174933f05d41638de49337058c1a9463d9b220b0c6bb40b78c7a02dc14e49998172019c013498d806226024c3c771074d047e465811f000925de5b28b670ab924165bc8b770ab92376631931889ef31a4635855c870b13dc1c248cb823e327a26ec5fd1209112e22584dd119623724b8c6fd0fad244e489845a9247008c4ba49138aea30aa481cee505a63ab2053cd3b058e37b2031c0631e5a029a031c05d00c52386346853a916f380c1ae8e0491171b3c3964833a43e3cc23fdc1b1041d09a61348cf6893b2c244b984b3093a2d3a3edc123023a329a255c12109551d266d9812b198509e6135827904e63972371c2fd06da0bea13cc27904d5046e70c8d3b0236368a14dc2f305361f6a179c2f312ea12d44b042f3896612c44bb429b8dc60a6c97482f316190a6e30a829b12ed1b8e4b08b0b25d21852350c8332685166e348859a8d1308240a946158c2a2c5425489748c2b12f4252897089bb1b6c26e459ba10a129458345958f0617a4337453b8df24462208c221082112ae08f8db3023235da1f2c5e5277244d415f42b185623b3c1548eb485630b0c481417b917e289c0134149804605220abc0d901b629040e488f4829300ac08283d1111605240ab817b164d06de10c85ef0e1a21e414b8041046505ee015871b0aee1a2410c817b0e7217bc44d8b5b04661fcc3659037057e0ac47af417b820a08640d484cb02f626848ae417b80561c6c2bb83d1020a3c6c10c8589044a23cc5c289a92292009a0abc02b0e9e055c0a4802b07a2041478d81b707ca08b40bd82b0836f017c0978f61029200ac1e881051e36222c342868922e608643a48879036e11dc2a48fd9033a211a0dbc3d10432156422888f5008e08a415f8bfb0549055e01583d1020a222c8298ae0829300ac1e8810511160b5c6dc8ae0825f17ac3b940f9862208ba039c1c9078e45ea015c219005607e41dd8157062a03e40a4402b8056011c020807303f643ba039c21900560044025805f036e04bc039804f008e349c2ff80230fde27445948aff162a19d42558a51060e1fea255c2251515100627c8bc4836f14b40db422b8d5a47d42ca412f80be01cc015804f00820044006857704324dfc42384410bd6187c31981a9045a351c06fc02315c100ae02f8073005614a406f86e5025e41947b0412f81be1b94200861523b9037e8378e4f045501ce06f876e805701cc015840122c615dc09744018aee1b94097c5af0e71010e45f81e8805701cc09790d70e661cc410c805f22ba17ac117865d119e08c40218451117e22dc662802b15c10c8e0118b1c808715dc2c480430aba071c0e28026846313c42658922808722dc32e85770b1203fc8f1808706a608c4021855d00fe23fc980404381fe006400b855503920a941a285b50086078c8a4404380861a3c92a4231911e10746e5412f8aee07ec2cd84f91e7a04bc2f58731045e08c44708986846313e42ac91e8825f07ec2bb859b09f2086423d84770b5e244c2ac87f318060d240f4907b01fe234a039c05f0b123e1c26394410ae61dbc0398451038e1574398857a80e7017c7c39441216e1dbc2f882190b1222fc118906f1ec201cc200812f0646174480681a90cba10742d0423184323e1c02f94410ede1b8c98f90b70ae6131c2f8858911ce009c11881c502ba17444c68922859f0b3c25586a10a7526362d9844f1105168646785a080bf041402f8663133e26340a6847b1ef641bc7b0900d1331263602f899f0432198c08289a1135a26342f8899b0e3a21ec30e8b731e39266e02f898d20de198c082899f134226b423582190af622fc2bb8987201a32047c3498d80be198c082899f134226b410c857b117e266c0a0857708ee16bc2278739133e08643f988c50c3a263478e49ad8aee3d8411785af1f1d267e2bb8663063a3d8423d85af254a1ce202fc319020a08644cf81f921c6053c0a8805f1335267e4cf899303f63f3427c89ac933704144d08219133607a47b091dd217126b608281fb288240442b781e90d623e1c95949a981b2071c98b405f80be234a4cfc105134208644cf899b03f22b944d4814d04fe436a4d4c105043226844cf899b03f22b940fd81f301b222fc662499b829e03644cd49a78c5e1b0a4d0c047008205324cfd1dd045e1794361499ba1c630ea4ccc0a11f0d265630680909327008c593498d8c3a48b24c4d06f08ed261e2c48f9b130b086401388d3009e11e24c0c5cf084e17d497b4963a59219ba197c32f13691e660a792810299)) (q (ReplayFast.packedGroup 6 0xa4007847307ae08441c5841088c70c3c18b88591f7d1046180918510c1084608a8e351bf237b47128da31c76177412b821083730c9499281b909220e2e16a833d9c120abc6f641b982aa0d5c0dc40f1862a0c3c00380e308da006c1eb8f4d22360c040aa80f11e5e123c3be829d89ea3d4a078c007062a446c00d83d71e9a0c040aa867319ba0f6c47e80dd03120c3c863904f064a038c239847525460334329831706060cf426084e50ff216f43548855105644dc0dc80f112b227ec9378aa083731df42084189800e006c1878315062e0f5c1ed8111053a283c7a680dd2236038c180845108e605542318189067a203c0da9397051e14ac21e850903710cf60aa8cdd07aa0d5c19e84ff09fa132c2a9893b0c110cf631f80e308ea29e48e785a90e8a1a3a0c4c4511e5e123c9cb8188853b0f6c1878007014e04467ce85a50369001e1ed860b0a4e001c1c5875d061e0cf4088822f0bca006c18a859f0f8a0a741ed87ae8f8b0b3469e475d8a4e0f6c18a875d217e000a3aec01b0a4e0c3c1ed80070716182c19e8111045e17942cf429d84ca0a72305c0070a4e006c1878315062e0f6c305873b0bfe1d744b0810d00164e4c563914d070e1ebc714460b800e0c3c293801b062a0f6c30547b1854a16ac2dd81688c1704349449393229a501c16b860b0b3f167c714460b859a1ec46a0410d8c164a743cd810d0f5f0b3469a479b9c5237f41318cc68c170ca4086859f9bfa099471e410d80060b3485f810d19410e2e187876300360c5c1ed8fe31fce1fac96991d10652501c2de89b505ae44fc3d782cd034a3282003c52700360f5c1ed800713c638a46fb82d705aa0b347158da11a6a01645768e270d26350a003c30f0ec60c5418b8007053a0d7c8d38e3105ae0b347198d3715da1e6c537429d9bfa000c16690bf1a5d001e187876307161f845c38f71000e37f400182cd1a5e011c05e884b1485001e1098f7d000e01642cf85fb0a5e0a744c7452f85ae0b546d3452787b610e2232ce7905923bf221ccded059238e216ed3730ab90a0e27f84fb099a272a037c4f509f201ba138cde7059238a20cecee9059239aa0bfcde104c632ea078d01101c503866d682c9033901ae3ed886d03de21c413182b71c99006e18a831707b60b4416e82db00d605fc138801b01e2245c50780e1017e124439f816f82de0adc1648e5482df3afc1578e7a81e30b6c03582dd05a20f6c0b7830f07b6006c7f3833d022208bc2d4806b05a20c54078401b80d60b6c16e82d1062a0f6c00d8c4302df39044c790ed000636943e5871881e305bc934852b0f720d1c078427188ae01ac16d82dd05a20c3c18a83db00363d841388c431c82263c87694070006369471b8aed1c7a02dc3e28d9c84e33f9c19e852d022239b411789710fae16a450f401b80d60b4400d41ef999a0adc66c419d8a5e36b20bfc06b05a20f6ca0c83db062a0c3c035875d02fe067480881ef1ec228fc2b7858305a2501c18783150f8628e486385a904a107be0da81ef1fce0cf42d483470efd06761ed806b05a20674a0342039b220ad475f419d862a038a0bfc2d1061e0c540b7901101c6501a0b7c283204a010448b406b80d605bc18a831701c620440ce8045258e05fc26383d507fa29e20cec2dd05b60c540b780e325fe11cc2368475218e01ac60d830f25460b4410d831707ae0f6c3b687630eb24b0c2ff819d04a2002c37e8aa907aa0d5c1a782710e1e1c3443c8373166e299c2208641107e4dc434c8c0882df0b44187831707b6121c3b191c30bd608bc961800d04a2002c9d983a880d70b4418783db14d614ac03584871cda182a035c3db14d614ac168821b061e0c5418b92a3040601ac934816f032e11d4408895b0a4e1c2c386846508723c7ca1283d51f1a00bc1578be48a4f4ea42398a0f0a5610f427d85270bce20ca101c603040529ae16883db14e614b45354a7981c6037423a80bb1e1629de3988d8094e73e74141848694d70f6c187831700d621663b192c28c173d847ce8b948b4b17aca0f45278a5611cc2368475087a256c28088831b01080e2ed860b08e610f2035c859037a43cc88b850500d507be2c1852704062164879912100d506762d281ef033a0942533d40b1c1634f415792a31bdd291e5238d6b059a3b02523c2b7056a365a51cc30f0ec63d841688315254a011c93291d10b5616b49d9872d102203743fc92c71e1600bc15b82bc946b3b0c1578e82946336641638e82945b346c1578d18945732b41318d5e9453355c15d8d7c944f0aa46bc4203815a018492c820304a128963fc8a88944719149d04a218336288416082bb0552378c7fb8d309443380415a82af1a663fdc6f24a1b856e390a507c03d008a06d2506c07910df25941ee485d90ba21b44374a09997e0abc65d4a078ebe1dac54749b98816124a2b1c563276122764f6889c8b87170c4dc4539831e14e228dc56d0a35260634c8980879b01c41e6423193da08c2425ceb7109528164f68920802b1bf400a41078a3e041a2c6c21d0b1927f60809148830f08040c349f787823e82255c6cf0955266610d899889bb087426e49ed9bf60eba4f5cfd1075d0cee1e092cf077a0e8c4f0833b012127a610f86cb0121232611c88c88137148c04d44c9862213221f1c4fb07c5238e28188e29093133442449e59bf6) (ReplayFast.packedGroup 6 0x202a123c4c7099a08fe02583470309035e06b8c75088a20cc017880b05a230dc63f8c03048e0d7416b82d519362f442fd8059047e1eec7b6920481af111406b82d1106600ba06bc0d709fa13fc1c085510a86131c09e8f87088a11fc2a987d910b22304601835d0e720b34263813d1f0e2ec456683e91595035e22280d705120aac2f7926a81af15442a184c7027a3e1c222847f274e13f427f83810aaa154c2a885430fb22164460835d01ae0b345cb81a512ed035e263813d1f0e26f44dd80d7176123061668bac90b30b345d547d9859a2e82222c2c5088a300c27e84f115da1c4a222c445005e2bb4263813d1f0e1f649d382b7191a31fc5f08c97171e10b40d289c28fb3488c1a98c0e888b011c10c82d1017a290416a85ab16fe0a0a162c5550aa64a0a155c4c7027a3e1c3f5424797760b3464e413d91fa0aac3ec906f1ec204f41a4828b048e230463642ab89f613c422288fd0fb2131c87a85f10432154426584fd0a863d845bf82ab04fe0b1485f89d308fa02440aa860c8fbf10dc0a6413d89f6131c27887d9027a3d84162862304290b16263802f13ae27bc3ef42ab89f613c4917424785861f647b08303009e17c410c84cb099a13f42788c7f18ea275c42c8bb7017a009c12382370c620a0426e8c37058a0aaa47ec7d909fa3e8c7b048c18fb23d84329804f0be2086426584cd09fa13c44eb8859174e02f46328027048e08dc318828109ba31644608c7090e317944f2486d90b22edc1618ba690b30b041668c6c90970a0494e4833856e0ad45db480b976e07445f047eb8aa6150c39c84c70fd620cc3fc880a90670af41668b9709a22ec2405c4c716411fae5f181d117751f8601787df856a0aa45d347d989f613c421f87cba51210f23e2c7f9139d1e4600583408887131c27d84f117320b3415a82c1180a00bc5f785eb027a2dfc16a8b6b177a0464221828b18b9110e5b58bf909f613c46008443085a25b2157c2af17391d4e3c88e53058e1d4a3dec7d904f51ebe2638b850eb6404a39ec2b50e791e6e51682c71b511e4615a87528f1f0b045eb475d8eba35623becbd70552359a3bbca271ad51d761548d5a8ea735941578d4c8e8f2e9c15d8b9c8d331a6416382c11cb91a666b982bb1a95032e06582c10d361a641638e688d370b1c73140cb94521a6c34c80ca8e8b074c50346c58576353a305c1db0ff118260b1815b06a517763b880c11102266c0e7459f927e34ea297c7bd056a0abc6ab45038ed61d8c336425d93b60aec12e8cce89df13f428184f4898300bc1548c64880745744c4411d8b6616a408e43d79d9a0b046c3428f8ed60a3a13dc27b10150a3e012828f000e2f3c0aa87590e1a47cc2ff83958d4a1a64260428f804a001c48d83d714020e54277876b22ce1db41478a790bbe038c1ec88110cca037405d84631e16100c1ab81b125f616a488d90c712e250da201c40323da25c43c8428f800e459c0718bcf08e600f402290fb06ae16f43b193fd051d13be1ca8025000e459c3b583d7123628045078a79000e459c1ca8a0f004a1dac23183d71236280427787310cca42ca277c46309de473c785894689df001c1ee8747076647b21cac007004a459c3b5846307ae246c500852f07ba13bc8e7855b0e8e1cc427a91ed072a0d44510452f87ae1dda27ac4630f06360433587311f1913be1ab8a2089833a9c1578e6887b70d5c50343d787ae0d5c3b583da87270e541c98f8c8823001c1ee43db800e459c03d80450baa1d8c012800722ce0f6c33643d780f6001c012841107ae0092231c73708ea19b2208d1671f86060c1edc4730da90f5e3b68a070ec619b4554931f00690e2e390893a865330141648be4851f0a3c25e84bb167d0a3e4c184b7132d09c673882c71b11095e051840683131a7c34c8a3082ff339415b8cda82431a644c6411d8a3e2812088ce31059a34da00dcbf917aa13446064007862e0c5418780070eda05fc16b82d50222047400d8f61217e11ea08ec73f1ea20f7a00dc76d062e04744b0801b00162b1a00dc3db022209c400d8317062a0c3c003876d023a048412b83d7059237a41af8de0822305fc18b8315061e001c3b6811d0242258400d83db0c8a04447da87530bfd05fe18b8315061e001c3b6811d0242258400d83d707b6000c12b81110312121c0bf800906020a3c2368fb082ff282478b826f02fd04463db81111f3a002c39d84ef065104864b0894f042104763b1876d000e0c3c18a83db08221a54001852f0716087416b82d5023a048425484bd1a8233245ab803d015110463b6800700360c3c18a831707b6104426084a9097a12ec2318a59264a2992231c3db062e0c54187801b000e1db420883d704ae13d499284630d5e3ed438686450602062424380b91542149e864835683130c3c0c444f58eda2cfa260c315000e1db41c544638f6e3d847ce844083133d8495181888823084433682579c5237f42cf879b04ae4a246f8438b932e12c425284b713162644992898284231e3c4b08a5f096a25320dcc1b9094212dc55041b9952e129454a418988c60c3c18b83db090e1d8c2d2866d0d8a1fe438687de81e31d8c8a2400781e2001c18b83db014e34ec3b182b5228a3822078c007061e0f6c95180f105ae0cf2078c3db062a0c3c00d800703124a8c071846d218e413c07880450372))) (q (q (ReplayFast.packedGroup 6 0x142c283843d0416431ca1a40a98a5a01ac05b85e50bde17ac1898f610ed216c418c8317074e281c11487d70d72142c283843d0416501c0de82d501520da43c540b7816e1da418c83170d7e19ea05bc0b70b1e01aa139d109165d02de3b48319062e02dc1ed80451e9a41f205bc06b0dd2281a001c76907560b4c35f82e105be01ac2e483130d221b0431f8f61000609cc7588eed1dd636dc05b8ee884e70adc75789031b5e3acc75585f50c72120c22c827280070c5c18c806b05a60b7c35f86c105b21724348820b000636946fe83631c7918fe18b831905a61afc83e458f863219840714543843a0a84350444587a6150a221ce4905923a5a139c6771086195a138d17b05a62f62133c8c50ee904c63af8a54819f0b4c16a858e816f1e343e680b680d7281c3b4826706320c5c10786bf00d60b4c2218273122d01ae13386bf062e01ac5bf81b104e60d3c48b82710eaa033c16a90970c7e491a035c26706320c5c189806b045e012c87e406b826201ac35f8319062e0c4c139891705ae0b54168885d0d821e8c36e9161263a111236ed0fb09264f541b4463f93d614b4133806b07aa1afc18c83170626278446786b90d821c4c43c863f16fe06bc35e82d11ffe18343d18419082a0da235ec0eb13a2219c0d58bca8c7f01ac35f8319062e43ec9ea860d05a20b6c221849306d205ba2a1d24723bd110e189822f009649ac1338319062e110c29681bb03261da4105444384ce0c6418b8769041d099e03586bf06320c4c221926504ce0c4c935926505a60b541688755022204363af8319062e0c4c2a1810d1405150e18b8c5515c9110e35f827309c509c613882cd05923532139c44300d71afc18c831706261da403586eb0dba150c932863f19ba20441078b73258e506463382d505a23aa4475908f119e186c30684150f6e10e413989488c7f150c3b4852d0626499436e83d506320c5c66e90c716e618fc075907d03261af4914854912b6078c86c46bd862e0c6431f80eb19ba431c408852d07aa1d7c189819324521c2428686bd078e2b9235ec1930602043c09a804521f518fe16982d5017a3d348648a0f069e033c85045438ed20c6418b8543122e0b4c16a863f0cf642a484b467b8416138a31fc76906320c5c2fdc20f09c5150e18983a680d71afc18989ed0efe01ac367816911d6156c2a389ed11c6186c08e8f7b0b5e4164865406b86261dfc4f686bf0a86499403583db0e8a0b5c16880bd008a1ec40138ea9066a233c048861b2485150e4f686bf062611ec8548f6107b6245c02686c10a86101c28f85730e26238c4e04543862614a482c8a050dee0a840b4406b86261dfc3b483d506320c5c93283db01d601ac02291cf0ae624da035c3d5218e50640d880eb036606b4159922900d511e605e90c907b511164d8894888870c6407142a786d20a9a21ac04713590e9e7b0847a86cb0f1c8d242c586a2281a15ec35f14750ace10582ab80462942153c0ad137e0c92139d39909724c32133c003225107be105910e82ff215c0f7827304b605fa0f7c2a71436099c0f742a79c9a39fc1338cd8848f091c16682b71ac5091e75882b51b0908fe3a382c1058e306210ac64b0c7e2eba077c9410ec624f206bc52d0dfa10d40cb90f7065a41147aa827f24d502ce04580268037131c00d87f9027a03bc059828902864e5c8a640b381de011c06b85530a8602cc9d382a718060d1c39c82c515c902ce0778047043202cc15b802f05a202f416a8282816703bc0598aed01ae006c263813d1f0e323463f8c97171e2f8421681a513b103be06b801b098e04f47c385510a8611fc58480ef17622edc22c8bb281af1afc06b823f17b6085463d8aed03a22eb210acf9d16f6131c09e8f8718f2006c15540d7847e006c263813d1f0e035c10a8247034a2f74155c42d15f9091e7ce93a70036131c3e24215847e3e742f584c7027a3e1c5c08b6900720854336877308ae2e443098004842b183c27e84f116f9035e7ce823f0aaa154c2a8854301ae2da45c58aed03a225da06bcf9d047e4e9c00d84c701ae2f7c0d289ce81af131c09e8f870aa2150c576858108f2176a00dc0d705564a8c187821501ae006c3998ae48037035c1558ff7042a091c263813d1f0e132c2668353068a006c27e80d70bd61f0c27f83831f3a091c9d38555028a0b7c82b82048557035c12384c7027a3e1c2a8854308f25044155802f0d7e47fa10ac0d71f3a085415982bd05aa001c0a584428567085406b8f9d048e17ac263813d1f0e08642aa8553008e3fdc3e1830d050602f41d383490035085610c8553042a0acc023814505c224ea159c21505ae0af210ac0d71f3a091c9d3855509f613f427f82b3008e0af416a821505a607c493c86450d7a03c47da876104110af612380d7098e04f47c385550aa600bc1d382ab0e664c82155c2b517620aac5cb42b381ae17ac2aa855309f613f4278915d045e0a2c13e860d042a495c1d3424781ae08fe27e85a509e2300c15940d7898e133406b823f01ae131c09e8f87057a0d243f58247056e0d940174381854202421b2c0bd05a2011c10c82d5122a0a0a15ec0d70aa6132c26684fd09fe0d941a082bd008e0dc215ec4cd0996035c1a08365098e04f47c382190aaa13fc3f585ef0cf50aae2688bba848f035c263813d1f0e091c15e83490fe6) (ReplayFast.packedGroup 6 0xe7443280bd024610ec27280452192102403d88410b2b1b542ea44e5800e048c21d88650b2a15143e984e50eda16861ab831e8b2b0d5c00383dd024610ec432855d0b2e2aa42ca807b0a5a038c7dd80348b2b2aa401a8023263e014c1034447800e2ebc43280bd08763d7c52093730b760cfc1db83dd001616541ab84470b2e2aa22cac0bd20e2087c0ae80452192279c21b869c8b1f01048ae458d8b5644d215ccce9057232a22b5c4fb099626522b3cf890b2915866c88d8f0d26364a299c06b0d8513a667f8c1f19a1139e862835889af006c4e244cf8cc6140a1fbd33d0a660fda240c1b1029d118635d914488bf011c2f2823288b31bfc2a141eb83d63d0c2c6444382b615720ebc14509cd03ce50385bc8133026458c8b2b164e008c50e84bd0aca070c07981d7125102665938b2b097a008c50e8565022e0264581874110463d6c22c8ac9088627543da9091075603a43b787051fbd1166593856501322c0c3a088231eb6008c50e81c31e22417c59783ab11c22b92221cb270046082c3b78705079e31bc29692a081331dbc9758b0f0886275459384e908264bac587868d11422c9c0118a1d0386045c8058167151e2c9c011820b18be24347cb80990bf1110e5938b2b097a008c50e87b520d20eac4118f5b212203a43b786f91fbd096e5938b2f143a062c0e1825b00d60eac1d68ac9088641a4411882f1eb61e5c8919091163203a46228683160641e433c8a54888712cc25c84a7161e2c0c6398b1884b7410c3d38f5b0f42208c12d87d1164d096e0e1825b212a2c3a12dc0d320164fbc0b38b211f4e1bac547405983920f1c11c858d074900e621382cf0d3e0bbc1748dd71b6a399c746803904b601642fb93630475107613d8278882f0c1453443e9869e16f21c6c8bf021d0e1634782ce86f71fcc15f4369859e17fa04cc099004d0d8e2f3886102aa1a821acc06b06410d2e3c1866a863343dc9448356862f034c2b58cb90ace0fa423043138c821cb216dc6eb075e1b6c37385a1083a024215ec30900290a9e10c821d175d0956942855c845309fc934419da04643240dd417d8e920b0c15d8e7a82af0f2496787570df245bc37485ab02fa23fc3ab817d0df24d0c9a783c9259e45bc37487550e9e1c9c11c819d168236e449282e90b1a23b4855800d045214240ab825510ca234c02480451145055e37c89252156142427f875711da36e417485ab0e9e4b3c7ac81570fea095635792670fde0954155424b8d3635da0cec75702fa1be49a189f7269e0f24967916f0dd21d5410582091f5608d431385df0fea051472f8baf05d21fbc7bf819d057a110a0bec4f90a5a3314104401582fa25cc125801512a5092e1258943054e25d42b2897b12be4cf40df89790ce60ab63af829a82fb254c15389750a1e15844bd817d12be450416d417d854e25d415680ef02fa1b4c26b42ad855a259a16dc24b12850ab6153897502ca21fc011820b055a05dc98389cd0d450ab619687b90782464a153c76112f1005690186eb002905f64b58966802b25e415389731fba05f400a8966854f1d844ba80ef099e092c4a1902d12ce0eac3f6424b92f21d8449141bd8e1a1102067c78f0ef902960208dc080d71afc001c0a500d60b44169831300123d8418c80cf0006065c1bd84811996117c28381bb16fe4a242d582a5087a4e5a067c00300d60b447998a06814b1da40018319062e01ac067820d05a20b5416982d7062600247b086c1037a029422090bf137e00146648cbd198e32bc1568ca0814b3d840208c0f015a02941968417070a10f20dec2d505ae3d847af8491217e11ec0de8b7f272616ac15241bd88820a9a001c7550005033e0cf80ce82231794117804b209901ae503875500061d7c18b86a315c9002618c831706261a440888769037a068c03586b90d7e1b040b788570eaa14b40018359032e4d5c37e87db0e26281c1ea800901c2092c7aa834b209a1af443c863705b217d42418677108a1f8c1c642d9946a0adc1648e5a849700249ab819705b2092c071907d20ae07fc2a485591e89002616d82df0172002424090c9209907be1a78a0680d70d8c08880bd05aa0b5c0de876906320c5c864836900d6000c2d58a4116ba07bc9a14369989e06f21b1d391022107a63909372837b1da40888319062e0c4c35f86c103d206f2193c72f0e5907a6038820f28323d340248441137d06f635f876902220c6418b8313218e083c8278cbb0592331a088c319062e1ae435f89d10f460b4c16a87690bf619ec0c981f1233642a4491802316722c2a086c55b170902de105848680071da400180b7140e1afc360806b0b6216b437485f323d60d5c0e9804d08020c9a05bc0030ebe01ac2d88317016e2b9450393e302ca08a408540b7816e0c5c82340b7862e01ac3af80030bca17bc20089de8153064c0f482df20b5000e5038313062e0c6403585ab000602dc2f58769015208347b085b1045204340de80e30b5e24ea086c0b700d608a418983170632000c2f58769015208342f285ef1ec21d7c0889407248e0b54168836306a60ccc255810d1166439c05643638ed20c6418b80a9041a01ac05b85eb280e0b4416a80030222491c1148313068e043480380a5015a0fe48f141bda48e29048d340a980d602dc2f285ef06263d843b48319062e14b405480470fae)) (q (ReplayFast.packedGroup 6 0xb3415b8d6886ab0f34002434da7a6335219fc5ad0b6a18d2195c33f199d0c4e227903685e3037c92340e796322c3c59380e7160500860108d051dde10b477940218042340c2178ef0804310a401042dd93aa28745648b2707422cba146c9a313e2295c52883a11475094e1cb82dc847b0c1c130423b925e3d7a10bc2c11959084e16182cd194d070615b8ea082ab0aa467740ff8172446c07f802682433a8415a8d7681031cf43bb4037808e17ac53c4001800e0f74003808100020c4c05e8a2300f200dc09083471c260d3471086c71c3a174c9d0864b1c3e18dc60884571c32175c3bc8656806f0c4c00080bd000e00dc2088a232742163403c40378eb200dc1898001017a3044003886f010237143b583dd0bfe4e849fb85ab0c961fe493288a90e1a18cc7108f8722b500de00380811b8a0c4c000803900f237941aa850308e6191401b873302aa426422b8e171c32387c35d86131c3502061898001000e21bc1898001017a001c03c914d010220641ee412194464e84784807881030c4c0008007141a0004189800710de4a2405e83dd274216ac3259265115209fc1618e3d1bfa0bac6d2867d022e42fa000c0070336140c22b831308e6014c5e492a304a60f7400082a91c12381c0e08cbf025610a40408df30502382c09082f11c1d02060188055116e02043c28787170e1fc411e859d07d90706129828d04fe382c6f985cf084e1a942fb88b70c2e20d441b8b870fe220e411e4001800e066c18992a304a6140c22b84731c2e38640e086910d761ac470d8e1f0b9e109c2fa89810242185c0008cc1106a09fc5c3823b1be90706003819b06263854951825303820a3413f8df5042604d46cf4213800e066c0298e1306ba386c2fb8e0106563d720e0c00717e20c4c0cd85eb17de13d40e085031c32385402984731c2e384c1ee92a304a6115c660842906d20a046fa835d00aa00c422b83b307760edc1098ab313fe1eec3df87c120223db43f887e50f122adc10b920507d60e243ce808086d333041298e1b052e04841788e1e8627001c18981f983f20b0415a8e008627001c09781750ec60c4a10fcb9905822fba0ecc0c7001e0d04272412f825e38741608d3e825f0b3448740b18d761ac492188d080a702c40b1803906d2011c10f80bb004e156c2818053138e3fdc95190c7025e07640e7412f915e00aa058c0390a06014c1b483b9138e11d4883846d254617ac00387630ed604bc27780b10c8201fc389803505020be41d983a887733fdc95189c7043e21841ce81d9217d0da63b181a4868311a47c48a5d027a44120fccd31055234ca0d2c03903f23d840d283470a06014c1a093f71f4a3e1a1a0c039034a001c0fc8f61009e140c2378347043e1dac058901d228a190455a87e10ace058c1a281cd0ee2013c85b93f71f0e023c3198e7c83f300e428181a503f20d1c02980070ff2076c189c76b228907e62b985b6834b06943b5901c834b140c01c805322ba3e6400891ef20de001c1a0860b22ba01048e1846120e5014e60186cb06921ccc9a0906f15a100e600380530072459c43286450e660ee201cc0530d96001c01c81a50e660f7429f8965051e0efc1da93bb062621220d2c00700f200e63b58039000e140c5d780bd01ca012407180530e1a069201cc053000e115c2de8baf0876048c1b4839d073621043b5870d000e05f45d780bd04ee06948649023136e4bec220842f083a249c52d8c870b9e00e20d2c00704ee05f4066876d00f607e40a089b725f61104217841d14b629644d289f3184e145c0d28f3686d3001c2de8baf017a014c83880070e1a1d643b583688b7b014c00387330bce11d423985bd10c2280448d85c91f1a3604379875b22d51726430828f000e05541ec81e105f916f62de85b103920a3a2dec0530e660f649b583b98ed6426219fc2631c89032e430839d1f19014e0298503000e032c2638573067e0f642de858903f20ee48b38473220e01148e78fb32236156c84e43b980a6140c1dc80ca8b7b032c0298503051e0ee636a85b10c8a140c2b984c7000e11cc23492950aba1cc41ce86cf0f5e0e3a0dcc307283906760dc80f2819706743b68053000e1d643b1876b0bfe40742de833f01960a3c8b381f910224b1c1ab837d8f222aa2065c76300a61dac96187590a0619142d884ab1f6a032c23687cf17e9032e2818007047e4a548f8837d1e92032a19fc0530ec61dac80e800707ba0cfc2e4828e867f0ed41dc833e8b930f741c883b7067d16f6029819d0eda1d8c2d080070a0611d434c876308de459c32285bd23e21dac80e81830baa407c46d85c8833b1db40298503000e067439b847508de15cc8b386450b7a47c44b8876b203a1a6419f839107ba16840d882990b9309ec01a8a6c8b7b4d1c7da419d80a6001c0ce91670b7a1cc43ac84aa8b7b014c28185bd033a001c11f837d02ea001c8b38645252a08fc3ac87630ed62514a1092c323e21a3c065419d80a616f4281846d0b92218405e839d00fe17cc7c68505033917ce27f819d80f606722e4c50308e616f40038a01051e246c3798bf3288e3e34398888a8b7b01ec00385490b620a3c8b381f512b516c62ad854f0aaa15241cd8b8489cb02f485144478e4e4dca029c007175e219405e84470ece24642bb840901c60d5c0294447800e2ebc22383910736) (q (ReplayFast.packedGroup 6 0x426435d85e70cde4a5457287090e1e0dfc01f836501564d440c19335030a16d420f437f8d3247c414c827b14a90dbe60180b122ce191439990990bce19bc1b7889901860dfc40791e502c612040a6437f89b6136427243638dd6281a055cc0301620d8c8b386450e66426435d823f252a1c5c01f829f0e121c3c43c886724a2009c0b280aa86df1ccc581836386fe0d8c1b280b11806459c322873321321aec8f8869904f60dba1bfcc030162459c322873321321aec2f3866f252a1c5c26d844108960d921b7cc030162459c322873321321aec3b4836306860d9414c82aa86cb300c05891670c8a1ccc84c87690ff605d21b1cc030162459c322823f252a1c5c1b1803f013e06040c18159035621e21b1cc030162459c322873321321ac435d85e70cde4a5438b814d08822224173804d08d211bc080888121f2224a125c24b05760b046a84343841605d2127c0bd0176280448d8f8c81631ccc05880451806179c127866d10ee42643b98a0112362f3c23984750c821bcc8e78f0b02b6009c48d8a01067e1c24387870d171a219c8f9827b05320e5452943278996246c10e8645012102c66018733049e280448d834301620c9a1a1c7330c82196c22d87690af10cfe577828e864f1ccc1278c030bce19bc236891b08ea280435d80450ed60c9c04888790d921b6c2218184864f086c7f6886b117902c62d985b90b6a179c337847508da300c127891b14020114384875501620cfc1938f0b0aba056c013433f98061aec928824f0b7216d438480b10e1e1d543b58769140e1a8c0b188d302b20cfa127c0451806179c10e8645035e290405e866f0ed21aec1b1824f0b6a1dac384870f01624944013815902ba1f54503833f899a0a1c0b2881f198a0a32127c21d10f2281a058c24f01610c8e27e856a8603198c02380e50176133c7fb836b01c64a8c10c865f027a18c482e80a123960ffc3e9841510f50a8e09c814300dd0a1624b896907bd091e0a08bc883a3082c5e440ed81da2bca0d0c5e10d6627a41d1419f832a219c0dd41638ed21dac0b1820b0dd61d7c3aa86d315ca00545908b2f143a2c9c12d91430f8e2754564816701ad058e3b587690ebe264a088c20b00f1041e035807880af015c00440df964e25e425c8b0280af01ac23c8bae8007186c312862f00064a741ed8745008a1dac38586c10ebe10ec5d78123017a015c0c2840915ca27b43ba88ea80af186c31280bd0d6618bc94e83db0e8a281c05e804506a2102436a88410736073c47487b080071dac001400980122192001c6250c5e015c1178fe30006216a02bc6c110c9000e31289ed0c3618bc1178fe30096000c02b83350701000e15f8003122e0afc14583592512041c088874f01be015a088c107122e17941f28ae5122e08648b7876e820f245c15f828b1ec211ec2f2822f001a0f94944876100ae091c35192751f6e041c15a8a2b14a9041e6ea81d11ad9037e15f876f1e4a0d94a03820902d243da02bc0570006015c00385e5020e08bc007805701be16042d982a51fc60d4c19f8e230c023dcc142871106b23f8c1ea801b06de422c18040df80ae041c7f185e5045e3d84944800701be1bf440b81111026332a088cae51faa1d846718209280d037e003800f0f622b943b0874f01be111202bc1071fc625fc2f2822f001e3d845d482bf092a1ec49b982a520e2498c2d980570c5a205c3fc81110ec22b9206acb09125a03548dd84171af5044610c860f12721dbc2a4888f19c62c2458f87c5041219548a740578bca041c117800f1fc60afc3d882a50b6618d43b4876b06d61bf48388f5f1ec21254436897f25121c4402b81a102220b9c1c18509033e12343448f76820f4a24319828b057e041c7c3849502c616ec15280c30343047c0a6897282c70a2c31981071f0e12540b1835314fd058e14582bf0432221c32685e509ba4a240b187590eae1d341e7834502c243dc1e88209025d058e2f28343251218bc31086330516041c15f8219110e1c44385864d1f0e125430783230e721fe414585e5068621b4112870b057e0864443864d1ebe4a442ae82a302c649241a281a106fe073a191c2251f0e12545d4821906460d1482683a90ae21d8c4478b090bfe1f1432a912d11d20822191c16121ee0ea42b887630aee2c242ff87c50caa44b4191820887531fe43b7856f0b2e1f14496914e86870d0c11941078bca147c083897f10a50e8658e8b1309322c2213cc27909d10e267c48f7486d3008c4b0435f841200ac107435d81e6255c4ac42358dfa1a5a0f9c645035e3ed479841af8bce06463228668830f0a5c1228299044e0ef4464416980d606b40cb81af0a1213e40f9807b062205a421f8f6106ae29d40c389f90aca2a3c3a784e115224a7c54441698802065c27f85050a1613e41888f930c1e051418181ad035e01ec0b4835701e6061c5178a830aca4b5442e41698622100409f8145035a1424100807b1ee6124c3f781691bb207446c141698802080403d8509027e0c447b984930a1613e411a93b9067e065c0b481ad13d616042d986a10bfe1fbc7b08f8109fe14147c9860f028a0c0c0c8819503e60d7442386530d5a21341b4835f15890da68ba822a86bf28648578b2886bb17fc2ed820305a60d7432a858b14262c242878b11157d0d7677a8e971bba0d7c56142038406) (ReplayFast.packedGroup 6 0x499a077c0ab01da01b4077800110ca048c21d8baf017a0ecc15080390ed608ec8038035235215743949023111903be18780ab8ec603b40558007000246a43b5806d016e00e41cf90070746154c2a680ef0d3221940d792c328420d448f880f10f7a28da078d19303e503be0368039000203b405b839f017a43241a780ab040e008c55440ab800e14b40768bf30ed601b4077803510ca191401c8763015619a40d792c906a20c7a01ac0ed17e603bc296875900da038c05e9023219203740dd826d032e03c405b8e5f00720d3c01a40f18ec606bc2d040ef80da0a3a06acd1f059a36f2036c00702ca01b42f2822f036602b63b6870d033d01b60d68165039a01b43b58f6101e202dc3b6805301da08ec803847e80db02b40e681ad0ed6035445d82e900da0b9c28181ad036602dc3b6805313661f9c157406d82ca06b405681cd0a061dac06a88bb05d20b9c036876d09260aba06ac503039a05943b6821103ad02b60e681ad02ca06cc0008f610ec60864020926b0b5217ac2f78ba9016e1db43ac876b00a603b411d900706a61f7423f81b1045246a48ac9393015a23d41fc80ef12a203540fa8961158e27d48a18a7083eb0c2453191bb1d8a3b3c1ad8a3c81df07d41c380ef1f7a0c1413041f5958e1e0411e41cda17e06b60b280b70eda073493285a9000e06cc0768047076206b20e6c0ed00a60e7a0d9c76d010506b688d90c7286d067e023804b00a60d4a0b2c0b702ca1db40764165833e089c0b280470002001c10c88d9217e24ec1de824505ed067e0b2804704321db489a85ad217e20441cf838b06f905963b680ed00a60e7c02e864d0106001c1138219119e1ca444383bd0a9a154c11281cd0002081c0b2852d035a067c4e641ad83664c4c0d685a2839b000410c81fd01da020c029805d044e08941cf864d039a0bbc173872b18060ef4394888717fa22720e6c00103fa03b4029839f010608940fa91a904320a7c47a405d81da0864041822700a60e7c00383a3039a10448c38239044a1dc41a3805d0c960cc21a3c8cd0116081a02ec083044a0864076805307461dc4003839f044e0a8412182ff00ba0cc60c38321910e103c46785c282bb0ecc076405381060d241a380ed000e014c15f815d044e0c844bf851f05422812190c083068e0d2400380530ed60afc0ae8225044e1d6410c87f90bfe12542038fa30c66233c32582ce82bb3d847c088208107020c3b1831e8107020c000876302ba2aa4005808320de18ec7c0415da5a64ce40ae85ad0bca20348398f06810702dc07690070a3e122a01ac03501050556190815519f10c8615b82c319cd0bc61098cf8855f1cfc0ebc1d7059a18f20ebced905823642085c331098903b63b180ec816f0f640004025804a02dc1ae80fd80a64932012c025016f0d7437281d306c61d841ae86e506fe199432e828703ae459c15789ed06ae233c07e80b71a4e042c1e6852d02ee0bc40b4891f09e6143497187ee85e30d74372835702ee14b44f68085004e1144279410b83ae0d8c3a780fd016e349c08283bb06ba0abc3b082870aee247c27987ef0ab231f47a4852f09060efa05bc37f06ba1b944f681d722ce0d8c3a785ff0ec21cc405b8321090e139c1dc820f05e23c8c3a9810b05c2078c7438615123d03f61bf835d0dca27b41ab81d7055e0d8c3a785ff0ec21cc41438f89009a247c07e80b7090e185408581e3166103f61ae86e506ae01340eb82af050e0dfc3988f8908d227b43a7865d0aee0f7408180fd075e23dc01386ed038e0ea21eec1d706fe247c1ae86e506ae013432e866513da233c1b1874f0ec21cc43f7852926a61c4c0c0861f1162171c37683a883af0d7437289ed06fe11cc86b835d0dca199432e88cf03ae1f5c9638356867b051419e41d786ba0dfc1ee847321ae0d8c3b087310dca0a1c2bb871106ae4b1c02283e12192009c0eb8c390fde2f3a1f0c6650cba093c06c93bf046231721eec65d0cca233c23990d70e621b9414385772646187c1ab81a9258e01142658f0b1159071626681c509e90f560118afe879b082424343bf80462c521ddca2d056a1e6a1dcc1c9078e0e921bfc37f0aee0d7437287390e3a3c943b08baf07721b9427391ea877341f41bfc37f175d0d8e3318362876f14a430f8f82875f11348af43a9a48e0f4c3a943838e0220221c0c74f0bfd0d763b1876107020d74243832304150abe01782b5055d0d763b1838107061d3c07982bd0ec22a44545895306ba05bc06680f3075e194c32e86650e6611cc46786d5151244dc41788290f2e21443c986a90c1e19d43eb8a8713564c9480a8a8287070e043b080f30ec62f3c54584bd12a50e063b080f30ec60e048b38bcf151612dc2528bc915062a1c09b8f2e87030e0c09c81450ec60e0419e43838ec6121c09f8381123d0d7607984bd096e2554992835c870303cc1f084b7094a4b94541437fa0d6245a1b7ca57037e28ea1b2c36d03dd0d8e0358bae8647008c545425f86461572059c5b1019501f60b280b280ab097c02a807c82e3086406d80d902e2489c7c341718c622fa47b18f4102e21fa20d2c041045209fc2d4822e830b304403c41839f6e038c3368d3e807f300c05891670c8a1ccc84c876b007d02ae0d2800107b2401a01fcc030162459c322873321320d8c1b78421180602c48b386450e66))))) (q (q (q (ReplayFast.packedGroup 6 0x2ebc11486b2842311cc0fe847101d641bc85b854d0aa60c74153862f0d86192450286eb10f2442c30288e483fb03ac239847103fa08642f88f61042208f443d83bd0e4601ac2a68553134e19248b582618c5e281211ec681047909760b18a04847b07f47b0861d08e614ca114c681134d084685b81fd81d611cc02b85ed00d6015c36482a7175e02f43598b7303eb186c36140eb800211cc235804908e201fc0fa84fb099a131c103812301d607f410e80bd00ae0d64013910b011e46820fec1f503fa081e263813d1f0d07f62398123028a0ca20fac47308d611c42ae800106d641bc035843a83e7098c13a8e8881e303c40e6c44102c106ee000924707a60ac20dbc00115b906ce0518160835f49b40d6c3070259069e435812c833f2344071419d8002425c84341978eae1d3c0c3418b857e459c2f586668217169c085417987a21d320b0c1610ec206720b0c00102f22af40cb816082f300040c581790ede067c56c417980021d7c58141779a4205e20b0c00115b200044e481770a2e0584508856503162c148a08abd033a067e4be8a82833b000458141978002065c7ad816114223c440c58b04832f000441181771e262bf41e58a82831700043a78b0282ef000457f4173a44214b40cb883e82af0004107412d825a1d3c0ce40fd800214b439383c901fa055c11c8177010a22ca096c001148a04b44d1818b02e63f3c51741738002295c09689a3033e0aac4f881c314a222f451d836f140630a41fb86731712295428a8a4f0ebe435c7ee8a4914a60fec1f98173084a166a0c5c001033e0aac4f88a5114ae291409689a3117a0acc0bc8a3b06de0fdc33982ad14a905e629681971ed61bf41e08cdf0e0e05cc0bc92a106e2151c1fc83bc825b00040cf8a51055604b40c5874f14a9062e00087d110463d6c4f8902d0756068c0e1828d148a28bc098cf9f136633844fb9076825b00040cf8a51149a04b42528a530ebe0672096c00102620004526812d1492067c15589f114a241a4413879f104a1e842b281c3035a25240c58a53035e292c0d381b324624fbc0b38a4f27ee28ba0d9c00100e2067c15589f114a241a44118f5b212203a40d18209019a052a0d3c0010a2e15942198513034e0f9c527816715a106be0009069104a1ffc2b28831149904b6000819f055627c45288565038606b4000819f0556068c104852913e2294483488231eb64244074818b025a29543a78a2f148a0a34372832d1e6221c4814412d800241a4413879f1292145c0a880710a26069c5278167145e1bac09641ad8316129c3d29122835705ac18b419f8ec206760008a54832300f40208864830f00044c9416180020f520aec54903922e120acc001041205d2078cbcf23e610bc12e403f81e2086c8b3891b1402056401f81ef068a058453088d10e1e168a0acd1eb140d03c61b2836d01e1040e09b8bc881fb1be436640ef8832172a070c0e102de120c16c40ed8b2a0d5a05bc001151d02b60008af880f70004570405380021fba005c035001617bc11686e5000200d42f7800b045a1dbc000871700a500d68b388650e6606ba005c0011806002c1a48225006a0afc39990990ede1c9403d80ab80022b9202ec00100b9020e000820b03f101ee00087171b72261c889805d841207e201ac001001617bc38b80350e6a1dbc029d16f15c900d6000800b0bde1c5c01a876f228a45bc7af847c806b1b94005cc0320de2b44601906f001600d42bb9163008217bc38b873306261b642078090806b00048b1800f0bde1bc445c85b50dee0a940db876f05d24d0a005c2bf0e6640745689334800f35741668e96800302dc003876d01da002c0008053125e0e7c80387630ed6451423e40078ed6001c02e8759010617fc02e85030eda03b4005800100a624bc1cf803500f60b3c32582ef029a0a7c93580ab0b5200643478c512829020e3b6800b01061794056822e81571db4281800103ae002c10c8035029a268401381030112125a02ec001006a1db40058083063603b4029839f04320a84055818701de1ca402e40ef8016086444340ab8eda03b4005800100a60e7c14f8083044e00d4a01831b0a06086413f88cd0276028417f81d704721ca43598b730d16125a000c035062a1db407683b3000204dc0a0800b043202ac2f2845f253a0a041658320815700d43ac83150eda03b41d98001026e002c02382190156140c6088c1714c2039426a89d7234a0bdc3b888b30c0e15341de85ef0ed63d2414e8452815700d43ac83150eda03b41d98001026e0504005821901563d840d992a324ca16bc11c876b0b5216ac47883850bfd02ae01a8759062a1db407683b300020504005804704320a5c0c382430ed641bc7fb87710bfe16bc1d2803985d20b3a005c76d006a0c540ae80ed0156002c07780fd007103be077803990ca048c5d780ed0156002c05e80ed259e0a1c01a807b0072401c4978351069e102423b8a0b0bda4874963823902b206ac1de40ef81de00e40b2c1ef01e300fc16240ef81de03b4055800b035e00e41a840ef867e00d2055c035076a4fea005c759015600d403d800b0ec60cba005c00b01571d8c554406d833a092a01ac76d01de1d8c076806d076600e43b5839f0476401c322838f015603bc3b180ed076601b41878039073e1dac0c88629035e00d47f485292202) (ReplayFast.packedGroup 6 0x335a042cf970a5a021401341a78e1a074a076c293034d000e4328baf000626dc05e83b32045000e038886500062ebc05e804901ca00241ad80390e1a03b201ccbaf00720232076c86500062ebc05e804901ca048c14e83bf015611c423590ad06a1000e1df80ab07960f440018057050e1c2c13b400387a20f2c1df80ab175e219405e82a7000605c41ab8045081203f4076427780e20d3413b83b588820982001c071069a000c98e83b487a30f4c1e58bb510ca0f443d983cb06ad0f4e1e58baf10ca02f429343d1840201e21e5c071069a06f41e5428782e20a1c08843cd839204421e5c161085a1c3413b43bf8dca0efc5d78865017a28521dfcbaf10ca02f41ddc1e90dca40621dac161085a09da1d9c14100f10d3664382c3190e0aec73b42c98882058423283b105920d321d8c92b1ded016e02d842f084e334c1648d0a80b70ec41648e751d02335c02d8daa876334542148efa875f10bc2138d0b056e33a20e6c44102c232d421784271965008601081cc8753110415c8160812f142427c8f610f9501f604b807c84571454115842d17ad0e8e768842d1dad0e3e8b38865170a3d7c3228731071d0df6210845706f90dfe05e837e874311ac44f439d9ec2013c2f8828b23961ce438f8211140905ee3f4817a87370c447b043978aa615342ad8a76838b004c1c540ff838a03fc0a8431388da036c3228861043a177c0598f8d072e23dc22c9027099108f61898275093608f21ccc28321bd0e2e39981a906a60cd446f43878c8e0bea1c2c54b053a100a1c0d14d136d0dfe22381e902e10df62ed863486e3177411943158a8e190443d8962845b1c5c7c4808d009e1dc20d6c6450cd608b447981ad06290dbe2bb81e90e710db60ab812e80bf05340c185e901ea1ac406186450cde04240f487330e6e11541b6814d0306030c23386450e2e222402f80910eea1b44610822d07362e8a1b6c42b01190dae2cc843e86cb1aec2ef8f6886c741d407284630cda0d7e500891b0e623c2a1aec83d1da90bce871893284c310b40b0401584c20052157c75f06b509863a78260850f2494157426d85e609d413684bd050d0d6e1c082da81c307bc07081aa83ef07dc95342b98406291c213842f0572342a0c1c6c305de0afa000c00103050d6600083a0868f00041e640df8002037a088c00102210d0e000835e86470004191433f80020d0a0e8c00103a10266000809884b7000412d4273800209ca0f5c00103d5039e00080e685bb000416e42bd80020af200ac00100290cc60008614865f00042fd4329800219ea18fc00112190c760008b2e8637000453e43178002284a18ac00109110526000814885e7000417943138002166a14dc00105350c3e00093c685ef00042c542db80022caa16cc00114390b2e0008398858b000492342b38002403a158c0011f5d0abe00088ec855b000449c42ab8002127a14ec00106d5082e000820a852b00041ac420980020822102c00104090836000820c851f0004564428d80022c1a143c001161909d60008b0a84db00044b74261800225e212ec001150d08f60008b1484530004591421b80022b0a107c0011639081e0008b1883fb000459341f580022c820f7c001161d06ae00089d4832b0004545417f800229d20b8c0010edd059600089f8820f00041e940eb80022a42070c4af0355023621182950259013619a8986803f241c21680ce8027056c963400980021da400485490aaa153c2ad801300d6007c239808d22ce031c0ae85b1170a072c1a1815910c6229c02681ee811b007c32d85e9002641bc7b0862f216e233c13086b10dd621e47c384151f0609fc306401f801242a403580090ed2007c04680e10d861c3400140e180022ebc05d9071039203aa046c009011a0384096806b003e2ebc009810705de0592083c08d0026221408341658a92156c02488b5175e02ec2a7821520e20ba40e5877110c6108c63b800305b64e7a083c06b003e00245d780bb0d86041c9c3839b0e1a0b12083cbaf020e0e6c0f7410791be07ba070c08d00d6007c5d780e1134e0504174829081c3007c083408d801202ec4ee401f801202ec02480dd00023d8483780090176012403580130eaa156c2a48769134e19fc00f8a4105de072c3b88c3b06be22d40468c831f0d007e0008f6120de01ac3aa8769033605040b8835e8027059435f8219043a0594009801f043600242ac89170d821ae466e830d122a0c7424880e102fe230a0b2c2a708e61c5a046c195011903ae1048078801303ac0fe80090bd2196c35f86bb0e2e059483790b704c21bac43c8f8704ba02847c1416583fa002407586bf0452274435f81f50d761afc2339131003a40ec35f816482c70004837820706d63e2202fcbfd1f050026000800903fa03ac3b48163063a017c15f879905de269a0b1c001001217c483781fd01d61da431790b702c60984389844f0a0e11f42b98f8727da22ac5bf820f025d0026075800883fb03ac7b081fd00d608a694a8865047e3e220fec06b03f9084629493c283fb03ac7b091671ef6198c3aa84ab02c907d61ce816481d711c423980eb03fa3bfc1088f61045201ac5d786b30d0207d2114cf6108e211cc77f85ed00d62ebc7fc844709560b12108c1fd08e60c7410885f10bc62ebc36182e9188108460fe831d08e211cc77f80eb0422)) (q (ReplayFast.packedGroup 6 0x5ac2b4904308ba1e9c066887480c701c4103800118620b640b081ef00c606ac03a90430f4e3cec04d91bf03e9026e2b6816100c606ac28c8071040e000461882d9009a0c74084809b051e06fc29c8673137101d60388207000230c416c80630156070c0268273017201d404dc4bf016d01d60b081ab0a3207bc0fa82cb02d61702031c0ab00e2081c0008c31009a19c4100806307560ce4139406380e2081c0008201254e15140b0867103ea144426180ab18620b64026831d0afe04248498cdf091e19cc147840b0dea063c3a1400180c60b640e18071040e0584292804d063a15fc18f80ab00023f341028075051e1bd40c787a9037e3e1433985370e2a420420583e31036383428881f480eb018c29280011f9a08140558fcf016d0006055806305b21da416d8161002a12ec026831d056607bc069800100ea405c05b407583860b2c05b8fcf051e42bc7c287fd2449000600a81ef01a6018c3b482050001018e3b482db02c2005425d8071040e044c03180ab0ef60f1c0d580e1215601dc0fa850b0a360c92031c01502c215bc0fb81ab00c63faa038c76905b60134006405180a207ba026c0b70eae013400a8755013101363ab818705b201340fe831f00e206ac81686f90a520eac055853b0e0645bc342887909d901c618f80fd015501363aa8161009a01c414783cf02c20134038828f0e0a0b6c3ab81fd0aca14542c88827207e161c18f8099002a4cac103809b09d6154c0b981ab146601d4096409b82c201343ab8099002a01c414782db0eae07f42b28673063e01d4096830702d901d61888241021501c622b875703fa0b6c25b85650a2a164441188051eb6061c16c81c3063e063c82f891d01560eac0748099112214ec00a82070ce62fb429a8ffd06c245bc07e83fd0356454c124404d8eae07f40b085650a2a16444118f5b030e0b640e1804d051e417c05583ab0a7619cc34680e6809b0f14055400d822a02dc055828f063a013400a822305b21dec0d583c7095219d406882bd001a0ee438a88d7189221cc0b0879510a2148c49481330d5603a4038860f209242aa006c01501a2088c16c83c70cea003478d881105aa0bbc6be400d853e0054068822305b21dec0d5818d078e072437a84a90cea0c7c1c6800d11ae312443981610f2a214449481331d761aac074807103de183c62990aa801b07241e3829f063e0e34006801501a227843bd81ab095215f429885370e2a21a49d581ef066a01d40b0840d0946146405a4075802a160c04d812d052a31946bb8075209e032c1c041158156013400a84a9063a19d405b81af01a249bc1e182d8809b0c7433a804d03f6040e16c81bf01560a3c022c31f016e3ccc02286a281730f04803832d016d013618e8675009a0a3c84a81ef093602ac71d806593ee02da026c31d0cea02ac9af81bf05b101164b582a10499010e16082c71cc100fe9c68466804302441de804c8023459c0088103022900465d785ab0b660c9c0088587008a045401f8641042a459c17d82fd16be0f24010875708c613d478581cf11be00640af8251112e0d3c1048a208043004410a82fd07922ebc32c80aa802304545d78643042a16ec2df85b322ce0044010835b008646ac46990930cda1d840584043822a00841ad8baf0c8616ec2df85b30b56010c032863518a202c65d78171179e06a411e4065842a02e2021c02106b6085405c80210b6616ac31a87610042004408a8baf0c8208542df91670cda093c23988d301b640443f4927306d5008608a803f042a16ec2df85b322ce2ebc4688c170042094408182fa804304540cf9166802316fc00c801100421dc40328baf0c82008400c80110b7e261c8b38541109100865d791670b6616fc2dd815b02f20454008801d007e085409a8549008602c408382c502e215b44f78021034e0c6a058c011003206640588170826b133401f8baf0c82190c09a81070b1245fa09acbaf22ce05e42d985bf0b76056c08a821505fa04dc09a41798b7616fc2d988d114c1056e0d48a60826b1adc0b84045808a056c0bc8064808716fc09a814105fa010c0834179975e459c022847514c102c608281fb05e501162d585b30b7e16ec10a8baf0c8200fc8b38045022a05e426a83c90156161c8b38baf03520c9c48980b123d505e68b38045175e16ec2df85b302f219640d4836282f304540e89167008a2ebc239817901622ed490c818083a32ebc336821522ce01142df8115086e0bec01f85b3182e09440cfc247265d05e65d7865b02e104568b3811504d62eba08ac1790b062ebc8b385bb0b6623e432082150b5611d419390c7239e093c81180ab016e0ee45e48205022a0e4c1a7411585fa045487d908082f32ebc8b3819f0b7616cc47c8641042a07440bc817084d7067c2dd85b311f219b20cfc5bb0b7e16cc0cf4065975e190432185b30b560c9c500855c807f16ec2d985ab0b7e240410a916700ca49cc09a82fb05fa09041e09167007a487c1bc8377175e08542dd85b30b560c9c500803f0a1a17fc68680b9a3e60e545e7406584d608548b3806506a2074c1ab86e3008a16fc05c84372191019692f812d16de09a45d78641042a16cc2d5916706360cec1e083b90aaa02ec0e582f9073e0bf44cc837306ea01141ed86350a524ab4081806484d71c34134c299025a09e413d826b04d2) (ReplayFast.packedGroup 6 0x201a077c02d0f4600b400280bd122a07a439c80ef1e9a012438682c881df02f448a82d1005a0c44096870d044101d60778075056a33aa077cd8f056a3af2074c02d0405039e372916281c30d248b140df86b60c44308812c81af001439c8f2510f6089c18d405b8172080c279865d0e6601461088920805b01440b0802d002a12ec02d876901a71d442ff405b80a205840168015097612e4035895c805b00b4035805106b61d84011402d80d60144016857b01a6035c1b782d701be016c626818906b5016e0358161028a050c09c80db25fe016c02985ed0741037e016857b01ae0dbc0288005019a17bc23d90c1217244d4520834904e1035e069802d00a2058401280d70512037c0a2852100a203341ce40df804a058400282b91ef6033439c40d7804a3d8421a82e50751034e016857b01a200941458aed074d0346386836e805b00b4002866500d60e5a016c733005903367c386ef20dd02d69bd844d265900b605a806b00a20d6c056876100a64dec22684f109fe13f427d802d091d02d62ac806b00a202d401282d72126032e3b08052816b02d42ac866500d6014400280cb028a3fdc3e18609130a30e41518fcd00a5032e2ac839b09e502d62ac854f0aaa001478580c709e60e6c01240ad8b06161414e80b680a302b41888051016a032c20a8c7d0c3e1bec7b0802505ae49e205ac051264a01ac1ad8761016a351c05b40cb8ec2014499280ad062202e4035835b000a06a42bd83f5086a00941dd80b68173086410e8024816f09742528194816b01ec25281b6815b014403593250e9e1d8419885fe813318ac31184cb1105025e2098f5121ca14a493340518ec20144035826c80e312a425a828c80a31d84035835b000a08f42098051028a04fc0a38f5127da4ff49ea8f611f621fd2028c06b06b608f402890a51ea2156416b82e103da01c40a1809f068e3e74a034071a14a15642ab8551082616140a587d327f90146035835b021208f2002c5450aee15c4002807100a201ac1ad823d18a2008a028c7370aea15dc02890f5000a0264056809702c202a4213809a8153244442740978aee0014028857521ea1cdc04c80a900e215142b880ad025e04ec15f85490142027c04b8209214a07c411e812906b502b639b8577000a01442ba90f5013202a40388c110282066a054c44102c202b460883af1039026603887370aea15dc02890f5000a15c494485e501320584011835b015a02a493240ad813610a4055c2f10426085a04dc09b05820b3476a40a9a512011c60880e50d6a3cd4965409980a24a242ba857721ea3ce402892890bca01c439b85750aee43d40028571253a08bc0a6804b0e6a042424a835880e31cdc2ba857700a243d40028571002a038c02b816100ca0db439a852b00e24a242f2843f08261274319941f092901c600a805702c2038c87a806506da14ac21e85070fad019614a82890516110202bc4b9095e09d2028c737000a15c42bb873500a2015c136405180ca00142b885770a8a014443282a7175e298460b8137028202f401389b700920d342148161214a08f4157406580ca1cdc03c40658e6e00142b885770a92151402880e3065202a4197405180d60d6c11e8023222a429409c87f48047058405684ad04e9001639b8023019a075c10187a305a200141449289025a001e1668814800b15d42bb8023019a1e8c87a8005059a3bdc003844104c23bf2003c023059a03343d181d704060b440038005051604b41318ee880471cdc2bb802301c601140a28064809b051438c404582fa30440284023809a0264035835b0ae215d42bb82f70caa2c2404c806b06b615d42bb855f0a1e008c39b873502ce011469c90f509c5008e01191371e6e20b441283170a7a01c204dcd750586363204cc73703ad01d66c58cab076a363a032c43918221c62031c1c11799014641d8bcc809b1cdc6c840458ae215d4022804d0046083a026c0450ae208242ba8a170ae2157c10785931046225451285750e9e035c11490af0435011639a80451b2a34a439b84d10f460e746c540458aea15dc39b886521ea1252006c06f21861c4a000c00d002a00040c382d9038607f4026831d063e018c1038045051e0b741398c2917120fdc28a81f5093201440b04063801a005400081fd0aca042403181ef00ca05846228c5105b611242b184b1104a01c63ff87ac80cb018c0f78001009a0c740fe818705b202ac0e18515187e30a4411828f1eb60f0409880b680c7003400a8001009a4d440b8400d8002013418e81fd030e0b64055831f022e082c04c825b035605dc147827307ee077406f84b3040e31cc0f74001809a1da416d800d00c607bc15980010ed20b6c29280650ce601c4793844900ea200c00a4075800214943b4806300ca01c479385450ce6013418e937f0205011602280aa80e31a1c209810905de0b8c8da818a80cb0004209806303de1da416d85251e523cac88a81090a8a155c2ac8015236a3d5c10287c9025a0c2c8cc82d505be0e9405540638002018c16c91510ed20b6c026800c80c701343b482db00c60036006820680c70754000804d212a018c102831d25d219cc0df82f5051d018e00080711fb6081a000c04d063e01c4103800118620b6405580630ade113490c81ab00ca01d40fa88ef07fa03bc1de4065986209cc032930280eb))) (q (q (ReplayFast.packedGroup 6 0x4c0a08007008a023401c82e91e3a0d6a022c01b01b2034200dc0130282001c0028045003602f40f48c1101ca1ce44db8049069a10a40b08013028206f200dc761000e2ebc02380e5008a016c1574013800e004c00d819a80f3001c5d782a7000a1c8479280e1130d016e011902b0479006e009801b00b6001c0c2405b8026016c00d80d90776004c003819a80b7006c00380db0026036403c805b06dd01e60098007000a2ebc1bd80619e4a0c6a02dd16300f1004e00d8007000a019c009805b01b2198c03f846703d2027403084cd03964aa47c6406181b2019c46688d318720224030812d000e032c7bf40a7853a13340e582530471027606c846708da00f49518ff7070a021c46682390ee21334129407f80b6198c00d866501b2004c01e8067000a00949518ff7070a2334035c4cd0e66182427a405b8036004c01e80e520ea016c9448ff7053a02ec05f80050e621ccc785807f01ed016e003800506bd004e3af801b00ce004c04e8c110c8a016c2e28161000e19ac2ef806a813b006c0338013017a07a423380070cc60d6c06d8151086e0bac26681cb04723e348ae8085815a2672033c0b91669004e04e80a7004a006c06d8005070a001c0a88ff725461974236866500b6171437290d7010a045439882310aba004c1b8838b00ce106a053c09d0036001c07280471791027600392ca80b7006c003805b08e6012496580e480b7001400d80070882177c02d821d017a1914233815120c60b9c08080750c6604b4930836508da31f446a889280eb4a8c7fb862304ce18aa02dc7310882177c00d8007000a016c10c804725463fdc180813d00ea188c14e80d91f1a1b7c4098f3f01fe071203ac13d01a901ae68e806b057632ec2168dea80d737bc15d8e1a80cb39e415d8ed680b7001c5e4401b800e006c097404d814249aa00dc007009a087c00d81f880a30274935404d800e229200dc01b000e01343908153053e17ac38b804124d6163c61788cd0ee20ccc94b814e809b0014016c7311709006e0038174801b1104085400780d600b4003805102de029c016800700a2016c03a8065008e0c3410c804d02c20014648801b06b6050c30883b1025a41bc2158f87019a09f4006857b11cd029e016800700a2016c03a804d02c20adc62580df0037014402d801b04320194026800501c6453426b80bf017616bc2f88f87019a047444140759d7a0adc77e406580a2001c074405b80a2001c016805a809b0144003804d052a0194145802501c6245a032c04d052a0144003802d000a080c0b78065014a337407180dd00360a242f8838508d602ec1db8882809b0144003802d009a080a02dc20315da05ba028c007005a029c01286651f3a03bc028805b00ea0a2c57685a51ec208bc3b0881327ae1ccc07c8319020503e6082909b005501d602880a700b6001c0128665014a03e202dc007014e00940778295051601447ce8665005a11042398469004a089402d4051800e029c0128f9d0cba199405c8075052a0a2c086805080eb0c4403a4115832e00aa03ac11506b601d40b08007014e009409692a30c22200208ac075000e029c0128f9d005a0a2c57687610b4a1d3c01581b5020501d6077829d000e029c0128f9d0036197433280b9022a0514028828b0e9e1d84485834302d210c2028c161005a01d402780cd00a104560b08007014e00947ce802d052a0a2c08680751f0e24c43b08156821b001c053802501de0a54112829d0036199453c40ef800e029c0128f9d005a4ee47fb906f0216001c0538025238641bc7ce8114814f029c077906f1f3a470c08681158e663f82086c0a701de00148e485db0bd621ec8378f9d2772006c06a8007005a042e03a816081df0014053801b2392176c2f5887b01aa3e74003802d01de013c112810b02c23efc03a410b814e3e74077804f0ec200141ad804b003647242ed85eb10f603543298007005a0c0c220860f0d5a4ff442a90fb1056040c1dc887d00f5040e1048e09056a34ea077c76101dd03f60f081e303fd03be05385eb045e0a2c002801b2392176c43d80d51f3a001c01680ef02c2101403a40ef800a029c00d91c90bb617ac43d80d5000e00b407780651eea24c40ab859e81df029c2f580f881ab011c7fb829d25c1029e003802d014e0cf40168007123d029e071891e800f03f406a8295000e0b5416982d105ae00b43a78761000a03bc10581030b5216b42f588f9014d03be2c482ab033a03bc08641038c8a087400288cf0ad6040c2c482ab021a0672081c645043a233c2b58005041638b45ff87310e662e1411a80eb11622ff447f40fd81aa0a54003864505aa0b4c10e802d000a0a2c1b385df0ec21884443887b0ba216c40ce820b0c32029a077c4ff1ac1035606a8311025a0b4401680fd01de0c9207ec0fd1c92098c73540fd84de096474740ef8286051c05340eb82ca03ac1d6817e81ab001c2f582d7062200fc2a18f610b4a470c9518f9d23fe04b416a82d305a200b40a584f304760d241aa8761068605a418c400781de001c85f8c11062210d2003c0ef05aa0b5c0168007002a0a54144828b01fa1d442ff832501aa04642b040fd81de001c14a828b05120b5416b802d002a0c9406a81191a7615841b4820a800f03bc16882d7005a0d6c188812d01fa001c2b040fd800a1794117800f03d2) (ReplayFast.packedGroup 6 0x45433540218ee21e0c010402b809e012c8d981db12121f1200fc009001a177c008800722ce19143358005252a08fc1ad87310e662e1400f82910022001c8b382e70299007e07d823f0e2e02844668093049605840e988f709420972008c0050012003400f821925463fdc35d829d1096011c0088013028204dc2ef80070e6201ac3b0862100563ec4970828523fe1302015cff7053a011c10c80d908da197408a8283110622c40e7401f8012003400f802b0d76176a015c009001a004c09b801f00563ec42ef84910c861aec335402b80561aec1ad402b80ce0024006801f0bbe001c348866b22da19143b0874f0161007e0088013028204dc004800d0bbe001c00280b901b2198c23680db004a07a41ad8861010a007c31a832703521b64189401f8c0617f41cc4011801a187c0098141001200342ef8005002202e406c84730cc611b432e80db20c6007c9518ff7109601d41c2809900d605ec0e7401f80220024331835b001a177c05c81a9000e007c012808501661742008c007001200342ef801f0056004414e8ff706ca280200fc13d064d0046004800d0bbe001c00f804706ca1aec008866a80571cc4004401f800a4b82006c009002600340a0801f0b8a11cc4f780490bd20ffc07a8501082a2cd428e8005062a4b8200fc013001a0504003802b05760aa422081610012007c33186b10066010c026842900ca304475e404d9cea304475c404382820aec1548cd7182233b2019c14105760aa42208161026e07340198427085e334c6088ce8806705043d58ceb19aa00cc6088e72805711040b0802b00860e8c67a4043884e10bc679402b888200ac0b0401f801a002400980070282007c07892a30e62001402182a9005e035414b80091fee0a742f592a30432090c0264043801a002400980070282007c0788ff7053a4a8c02387310882058400280430cba4b84634909f18c1010e00680090026001c0a0801f01e24a8c10c813723fa010c028805f11a6090c8d58f6f0292017202fcff7053a17ac035405d8e96041a028c0091fee0a742f592a3043227f4026c06b11a5010e00680090026001c0a0801f01e23fdc8fe829d008e0864398813700863fdc95182430e66430c10c806f11fd010e4698849130d007e00487330e62004c0068141026e001c002821d017a1914430801d25463fdc8ff846d014e234c121806f218623fa00ec44102c20074032801f085233dc15d8cd6803f26bc769401d8882058400e89a9085e267c1d1401d884e10b4192400d8012001c0069167252a001411f87610e622e1400e816123e2092c2138023003e05341738109020208b402f84968047010c3628d74803f004c09d8007001a092c3b0801d22ce03b4174875f06b6014c97f8022803b00340038269000e003400280090e62025404f876122ce4a5411f8b8522ce05641e381ea801b00242f5800d009a0074006813d0012001c38b8013000a1cc439980510cc602942208889029a457487a829d003e3e2c28e855d018a39f2028c0090e661cc400e800d027a17ac0038717002600140528441111205348ae829d003e058c1a5401f853a0784104852b015e177200ec00d027a00242f580070e2e004c002858303f61d9429180a50e621ccc8ae822f014208dc2208889029a3e0c00e83410352030419b88d5039d00768ae85eb0cd617743c1400d81021d8400485eb000e1c5c0098005003a2ad43f0801f001a0104935808700a2017404487830ebe19aa044c1df01f901460038761022a0172006c081003a007c0038ab500121cc40b08013000a0534483842f001a013c215834103c201163b08208803f058400485eb000e24c40288f87003d007600485eb000e0074173804500a2053200ec761003902063b0808080573b5c0158cf6808b0b9c57d401d8026002400280070e2e1cc400e8044810300140098009000e1c5c3988081003a0534173804591760a5c096402b88523b4a00ec6450bd6163c020805111f60a7410481970056007402c82a4803b071c00dc5eb0c8a47fc06486b104bd0026003801b10ca00742f78009008a02240c180a5029a02841174089800e006c0228009003a2194485835b01420afc5a882ce808b1c3400e4009800e006c432801d00120584215809b00fe1c34054401d8012001c00d82bf10ca0a9c002873903d2003c022809b003a058403f80a90bca21ec310822e80ff109c0eb401d800e006c15f80050e7207a4007871d0e3e2194153801d00b71794315822e803b001c009801b057e3f54002873903d2003c29482a710ca00240228761087a142415f80c3003a003c15381d7029a016c04f835b04121b0c176810e80f3147426f40458e3a1c7c00385f1080a3d8443d862b01424cda004c01b000a002401ccf7b0e71002600382bf10ca0a9c2e6864f08f6004c00380cd001241bc7b0800b0dc2231405085990c563e0a00dc013000e050400d8039175e10d4022807f052e1cbc0038baf1806036c070837b086a0a9c12282430482231446980790ca241ec44d81ba80ff0114009801b000e00e45d7843502820a9c99b80d6808b001c01c8baf002604dc15380050bca212c02287390e3a0e1a022c045000e00e45d7845f1096004c09b82a71a922312022c039000e2ebc00d8435054e16cc38680d68073006c06c836f00721b943f940398036)) (q (ReplayFast.packedGroup 6 0x66a006c003000e002c0c880e68017004c0088645054a031c7af800d000e002c38b8003000a1cc400b858f0bd60a740ec800e802f08fc5d1400f818e003c2c7822f04fe0a7400d4013800e002c00e91670bd6000c020822f0012004c3318765002a015c0d9801880271ccc3988007001600748b385eb00060104117858f0fc22ad40048005002618243c1855d23fa11343b080190146014a009c761000e002c00e91670bd6000c020822f0e2e00240028013004e0064136893101463c52009c0070016459c2f58003008208bc004808b003100463af80030022163c2f58041045e1c84003800b001200543b0801302c2028c04781570032008408d40138ec2002c0048015000e004c4ae84b9002e007609082c1055235a200bc761084200442f58003008208bc2c78721000e002c38b8009000a47fc00b89311e2a01f200bc01521a20164106811a8027108400180110b1e17ac020822f0e42001c00587170012005418484bb02420a7c02c807d041a434408d40118ec2002c003824b0026004400b800d23e208fc94a872122ce05747c48023084e058433280350c8a1c5c4679322802f00241ef873f0226025a009c0070016459c002829f252a08fc39086630eca00440ae83c7186a0952008c00b000e002419f400d8d760034390800b000e000c94491670c8a177c335824b252a08fc0048761067e07540ae937b02ea0cc449a8156801b002c003800325124a5411f8005071d002e0018009271e000c01e8009000e00140068663004a11cc2368385006e4a2409e802f02c20aa42aa855318c2319421384f680071d84008800b0ebe0024003800500061c84009801701c6115c05c866508e611b400e801f0052267491b829a8053224c27a86030bfa18841878c19120a23746328c2d007631c200fc0070016004400980090ebe000c0718473004a007400286650e4200542aa854f02ba16c48e785d107d2082c26e83090536386200bc01100121974071401380061c840058009000e00140918baf0876004c32783cd0ab9004e008800b000e2ebc05e8003000a3c94390875f0012004c5d78111011a07241e382e70339004e5d782ad0e060f241e681a0800700440058009000e000c430802501c5000e001831a8023001c00591670ebe002400a824b11960bbc3b0829a80171d3c008875f0012005400385ff0612002c15f8731002e004c08f801f024200a40f384a9074a06da009c0170022001c00582bf0e62004c3f08009002a1d3c3af85ff06124dec014c11f03c2007a00bc00b000e0044004801680171d8400980110ebe001c002800b0072002400a8011000e047c014875f0e9e17fc00980110012005400380c308ce044c0398331138e04941a181e521ed00a63af874f0022001c00480150bfe0c24105801f998234cc09381248033055c0fc401380260044003875f23fe2ad43f080050bd619ac3c18009002a047ca0281e1002f1d84041401380221d7c0048015000e0afc055801305de1d3c0eb8127025635ec6be86950bfd004e0088009002a001c08f40118012038c023875f00120054003801100260a7400b873101ba446c01b80bb016a04f4260816100a612ec069401780260a740088009000e00144eb80170e5e271200bc75f0012005400287390e36005c18485fe802f001439c871d0e3e011c10c801702c2016c7e582190be20edc43d40178022001c0aa875f001200542108077002e3e1c498806309761cea00bc0050e721c7438f8011000e055410c835d085a2074443929c802708647fb913523a21fcc2d480d68023002485f400d81c600263af8011001200342ef8007002e004c8b3822f1ec2169401480cf0e662ccc0ed85d90dae217c3fb83ef06fa0fc2009c0110012001c0028019047e4a540168013001200440038019001a177c322866b0e2e007c45886030bfa0bfc1c8876100160d4200fc013001200440038019001a177c322866b002e1c5c3b0800b0e9e007c31a80911e5e231c2e8814d204e49a41c882fe803f18042fe861f210201b2009c011000e006400b801302760b9c00f869901e604b40dc8307058e0caa00fc0c30022001c00c889904960024084800d0bbe191438b801f11610066004800d0bbe19143358017000e004438b8f611fc600fc693812d116206b43018019003f1d8430f805280333be40f98ec6802f001c0088717001200342ef801f251200643228031046600ac00b8321054900c6004801f003247fc322800d0022177c0098007001e013c11282a51a4e4a2c177810505d6150c022835b0e2e08041c180b701d60f5a015c009003e0064398800d251200442ef800704660534010c645018612141758239054900660048733001a007c94480110026001c002876100620064104802b00650066004800700221c5c00f8731003200c402187e1156a1ccc0068005126201240ed8021044a2892010c5df046618840104049809e1dc41c440438096271c4c34031801a007c00380110fc22ad494487110e1601a40a64019803e0c6c112803100320034944800700221c5c3ef4031803e0034944831b044a1d8403d80070022241c140835b0c1e00243298013022e00cc10481a3126218cc0b08f87096e437411580cf10520b0401888510eba01543534033800e00443f08ab50012003400f87170bbe004c00280890f06) (q (ReplayFast.packedGroup 3 0xc0c882a70012001400790b508fe447c39c8f5f22c617bc02c822f00fa0814097400f8006001c005800d10ca4a240c88009002a0014007822f002201e4051836d0e9e1d9489e85ff00e2075a008c00700160034432800301364a24054807f02c1003e0058007001a21942f7800f044e002400a812d060a002c003800d057e001439c81e900064e4c4329289015225c45d482b1034a09946ad400f80160014030400d8006001c00581910012134c3b0800500161d3c3af800700060024944800d0e723c9438e837f001e25c40dd8193129620440d8834506a60c8a007c7610ebe0014005800d0e720dfc004800702ae) (ReplayFast.packedGroup 1 0x1000e0024005800d001e001c005800d10ca00147b085f1000606444988256801f1d841b640058016001c00682bf10ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31698 : (runProg 6 (evenMask 217) (s31698,get4 s31698 0) p31698).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h64 h78 h87 h92 h104 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u29 := (R u30 (R u22 (R u14 Z1527 14) 22) 30)
  have u32 := (R u30 (R u22 (R u14 Z1533 14) 22) 30)
  have u26 := (R u30 (R u22 (R u14 Z1536 14) 22) 30)
  have u62 := (R u30 (R u22 (R u14 Z1539 14) 22) 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31698 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z821,(R Z5248 u32 32),Z821,Z821⟩,⟨Z1777,(R Z6274 u16 16),Z1777,Z1777⟩,⟨(R u113 Z2604 113),(R Z7320 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z164,(R Z4012 u32 32),Z164,Z164⟩,⟨Z1019,(R (R (R Z5606 u26 26) u29 29) u62 62),Z1019,Z1019⟩,⟨(R Z1995 u104 104),(R Z6560 u92 92),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u87 Z2820 87),Z7480,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4564 u32 32),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1200 87),(R Z5757 u32 32),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u107 Z2235 107),(R Z6844 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3041 107),(R Z7837 u104 104),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z507 u78 78),Z4872,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1410 u92 92),Z6002,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6988,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z883,(R Z5283 u62 62),Z883,Z883⟩,⟨Z1837,(R Z6328 u104 104),Z1837,Z1837⟩,⟨(R u124 Z2663 124),(R Z7341 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z186,Z4208,Z186,Z186⟩,⟨(R u87 Z1083 87),(R Z5633 u26 26),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2055,(R Z6715 u16 16),Z2055,Z2055⟩,⟨Z2853,(R Z7572 u104 104),Z2853,Z2853⟩⟩,⟨⟨Z360,Z4636,Z360,Z360⟩,⟨(R Z1253 u86 86),(R (R Z5777 u32 32) u62 62),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u107 Z2272 107),Z6897,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u107 Z558 107),(R Z4939 u26 26),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1514 u94 94),Z6046,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u49 Z2496 49),(R (R Z7058 u16 16) u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z967 87),Z5359,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R Z1886 u104 104),(R Z6410 u92 92),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u113 Z2712 113),(R Z7392 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4280,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u30 (R u22 Z1109 22) 30),(R Z5665 u32 32),(R u30 (R u22 Z1109 22) 30),(R u30 (R u22 Z1109 22) 30)⟩,⟨Z2073,(R Z6767 u16 16),Z2073,Z2073⟩,⟨(R u128 Z2884 128),Z7623,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z390,(R Z4749 u62 62),Z390,Z390⟩,⟨Z1304,(R Z5812 u62 62),Z1304,Z1304⟩,⟨(R u109 Z2313 109),(R Z6929 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z618,(R (R Z5002 u29 29) u32 32),Z618,Z618⟩,⟨(R u87 Z1609 87),Z6112,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2518 113),(R Z7174 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3849,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z996,Z5393,Z996,Z996⟩,⟨Z1965,Z6466,Z1965,Z1965⟩,⟨Z2772,Z7427,Z2772,Z2772⟩⟩,⟨⟨(R Z296 u86 86),Z4492,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u87 Z1183 87),(R (R Z5712 u29 29) u32 32),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2204,(R Z6800 u104 104),Z2204,Z2204⟩,⟨Z2979,Z7682,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z446 65),Z4845,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1367,(R Z5864 u62 62),Z1367,Z1367⟩,⟨(R u45 Z2330 45),Z6959,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨Z752,(R Z5040 u62 62),Z752,Z752⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6218,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2550 113),(R Z7293 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z826 u78 78),Z5257,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1782,(R Z6282 u16 16),Z1782,Z1782⟩,⟨(R u113 Z2616 113),(R (R Z7326 u16 16) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z174,(R Z4072 u26 26),Z174,Z174⟩,⟨Z1027,(R (R Z5611 u26 26) u32 32),Z1027,Z1027⟩,⟨Z2020,Z6620,Z2020,Z2020⟩,⟨(R u87 Z2831 87),(R Z7506 u104 104),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4574 u32 32),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u22 Z1217 22),(R Z5762 u32 32),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u107 Z2239 107),(R Z6863 u104 104),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨Z512,Z4879,Z512,Z512⟩,⟨(R (R Z1434 u26 26) u32 32),(R Z6008 u104 104),(R (R Z1434 u26 26) u32 32),(R (R Z1434 u26 26) u32 32)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7012,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3357⟩⟩,⟨⟨⟨Z35,Z3761,Z35,Z35⟩,⟨Z929,Z5303,Z929,Z929⟩,⟨Z1850,Z6340,Z1850,Z1850⟩,⟨(R u124 Z2669 124),(R (R Z7358 u16 16) u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z190,Z4220,Z190,Z190⟩,⟨(R u30 (R u22 Z1097 22) 30),(R (R Z5645 u26 26) u62 62),(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,⟨Z2059,Z6724,Z2059,Z2059⟩,⟨(R Z2864 u64 64),Z7576,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z369,Z4676,Z369,Z369⟩,⟨(R Z1278 u26 26),(R Z5782 u32 32),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6911 u104 104),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z588 u16 16),(R Z4950 u62 62),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1518,Z6056,Z1518,Z1518⟩,⟨(R u113 Z2506 113),Z7069,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z971,(R Z5373 u32 32),Z971,Z971⟩,⟨Z1890,(R Z6426 u104 104),Z1890,Z1890⟩,⟨(R u113 Z2719 113),(R Z7405 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4426 u26 26) u29 29),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 (R u22 Z1113 22) 30),(R (R Z5670 u32 32) u62 62),(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6776 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2924 113),(R Z7647 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z400,(R Z4789 u32 32),Z400,Z400⟩,⟨Z1342,(R Z5826 u62 62),Z1342,Z1342⟩,⟨(R u109 Z2317 109),Z6934,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 Z3242 128)⟩,⟨⟨(R u109 Z660 109),(R Z5012 u32 32),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u87 Z1613 87),(R Z6130 u92 92),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2522,(R (R Z7182 u16 16) u104 104),Z2522,Z2522⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1000,Z5404,Z1000,Z1000⟩,⟨Z1975,Z6474,Z1975,Z1975⟩,⟨(R Z2782 u86 86),Z7431,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z300,(R (R Z4516 u29 29) u32 32),Z300,Z300⟩,⟨(R u87 Z1187 87),(R (R Z5723 u29 29) u62 62),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2214 43),Z6811,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z2987 124),(R (R Z7755 u92 92) u104 104),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4857 u29 29) u62 62),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1384,Z5962,Z1384,Z1384⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6965 u104 104),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨Z772,(R Z5052 u62 62),Z772,Z772⟩,⟨Z1742,(R Z6240 u16 16),Z1742,Z1742⟩,⟨(R u113 Z2554 113),(R Z7299 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5268 u32 32),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1802 43),Z6296,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2647,(R Z7330 u16 16),Z2647,Z2647⟩⟩,⟨⟨Z178,Z4088,Z178,Z178⟩,⟨(R Z1036 u92 92),(R (R Z5616 u26 26) u32 32),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R Z2046 u104 104),(R Z6660 u104 104),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2840,(R Z7526 u92 92),Z2840,Z2840⟩⟩,⟨⟨(R u87 Z345 87),(R Z4586 u32 32),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1233 87),(R Z5767 u32 32),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u43 Z2244 43),(R Z6871 u104 104),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R u107 Z542 107),(R Z4887 u62 62),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1503,Z6018,Z1503,Z1503⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7023 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z933,(R Z5343 u26 26),Z933,Z933⟩,⟨Z1858,(R Z6364 u92 92),Z1858,Z1858⟩,⟨Z2673,(R Z7373 u16 16),Z2673,Z2673⟩⟩,⟨⟨Z194,(R Z4246 u62 62),Z194,Z194⟩,⟨(R u22 Z1101 22),(R (R Z5653 u29 29) u32 32),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2063,Z6736,Z2063,Z2063⟩,⟨(R u128 Z2868 128),(R Z7593 u92 92),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z378 u16 16),Z4692,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1284,Z5789,Z1284,Z1284⟩,⟨(R u45 Z2300 45),(R Z6919 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u128 Z3186 128)⟩,⟨⟨Z602,(R Z4985 u26 26),Z602,Z602⟩,⟨Z1599,Z6074,Z1599,Z1599⟩,⟨(R u113 Z2510 113),Z7103,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3488⟩⟩,⟨⟨⟨Z87,Z3829,Z87,Z87⟩,⟨Z986,(R Z5377 u32 32),Z986,Z986⟩,⟨(R u109 Z1925 109),Z6436,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2731,(R Z7413 u92 92),Z2731,Z2731⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R (R Z4432 u26 26) u32 32),(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,⟨(R u87 Z1175 87),Z5692,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2175,(R Z6783 u92 92),Z2175,Z2175⟩,⟨Z2942,(R Z7667 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R Z404 u104 104),(R Z4797 u62 62),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5839,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u109 Z2322 109),(R Z6940 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3293 128)⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R Z5016 u32 32),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨(R u87 Z1618 87),Z6154,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2526 49),Z7198,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3545⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨Z1004,Z5414,Z1004,Z1004⟩,⟨Z1987,Z6482,Z1987,Z1987⟩,⟨(R Z2786 u86 86),Z7464,(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨Z307,(R Z4536 u29 29),Z307,Z307⟩,⟨(R u87 Z1192 87),(R Z5743 u29 29),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2226 107),(R Z6819 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2997,Z7798,Z2997,Z2997⟩⟩,⟨⟨Z488,(R Z4861 u32 32),Z488,Z488⟩,⟨Z1399,Z5976,Z1399,Z1399⟩,⟨(R u109 Z2358 109),Z6969,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3317⟩,⟨⟨Z776,(R Z5198 u32 32),Z776,Z776⟩,⟨Z1756,(R Z6248 u16 16),Z1756,Z1756⟩,⟨(R u113 Z2558 113),(R Z7303 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5272 u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1827 107),Z6302,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2652 u60 60),(R (R Z7337 u16 16) u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z182,(R Z4116 u62 62),Z182,Z182⟩,⟨(R Z1041 u92 92),(R (R Z5623 u26 26) u62 62),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2051,Z6680,Z2051,Z2051⟩,⟨Z2846,Z7557,Z2846,Z2846⟩⟩,⟨⟨Z354,Z4600,Z354,Z354⟩,⟨(R u87 Z1237 87),(R (R Z5772 u32 32) u62 62),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u43 Z2251 43),Z6886,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u107 Z551 107),(R Z4899 u62 62),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1507,(R Z6038 u16 16),Z1507,Z1507⟩,⟨(R u128 Z2480 128),Z7031,(R u128 Z2480 128),(R u128 Z2480 128)⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z958 u23 23),(R Z5351 u26 26),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1873,Z6392,Z1873,Z1873⟩,⟨(R u49 Z2682 49),(R (R Z7384 u16 16) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4268,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1105 22),(R (R Z5661 u29 29) u62 62),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2067,(R Z6758 u104 104),Z2067,Z2067⟩,⟨(R u128 Z2875 128),Z7613,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z382,(R Z4716 u62 62),Z382,Z382⟩,⟨Z1292,Z5798,Z1292,Z1292⟩,⟨(R u45 Z2308 45),(R Z6925 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z614 u92 92),(R Z4992 u32 32),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1604,Z6088,Z1604,Z1604⟩,⟨(R u113 Z2514 113),(R Z7152 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3843,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z992,Z5385,Z992,Z992⟩,⟨Z1955,Z6450,Z1955,Z1955⟩,⟨Z2762,Z7419,Z2762,Z2762⟩⟩,⟨⟨Z277,(R Z4472 u29 29),Z277,Z277⟩,⟨(R u87 Z1179 87),(R (R Z5708 u29 29) u32 32),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2200,Z6789,Z2200,Z2200⟩,⟨(R u124 Z2973 124),(R Z7674 u104 104),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4833 u26 26),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,(R Z5852 u62 62),Z1360,Z1360⟩,⟨(R u109 Z2326 109),Z6946,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨(R Z747 u16 16),Z5023,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u128 Z1661 128),Z6182,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u49 Z2530 49),(R (R Z7251 u92 92) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3559⟩⟩,⟨⟨⟨Z160,(R Z3998 u26 26),Z160,Z160⟩,⟨Z1008,(R (R Z5596 u26 26) u62 62),Z1008,Z1008⟩,⟨(R Z1991 u104 104),(R Z6542 u92 92),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R Z2811 u23 23),(R Z7474 u104 104),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z328,(R Z4552 u29 29),Z328,Z328⟩,⟨(R u87 Z1196 87),(R Z5753 u32 32),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2230 107),Z6825,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7820 u104 104),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z500,(R (R Z4866 u32 32) u62 62),Z500,Z500⟩,⟨Z1404,Z5984,Z1404,Z1404⟩,⟨(R Z2381 u78 78),Z6977,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3322⟩,⟨⟨Z811,(R (R Z5237 u26 26) u32 32),Z811,Z811⟩,⟨Z1771,(R Z6266 u16 16),Z1771,Z1771⟩,⟨(R u49 Z2586 49),(R (R Z7314 u16 16) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z822,Z5251,Z822,Z822⟩,⟨Z1778,(R Z6276 u16 16),Z1778,Z1778⟩,⟨(R u113 Z2605 113),(R Z7321 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z165,Z4032,Z165,Z165⟩,⟨Z1021,(R (R Z5608 u26 26) u32 32),Z1021,Z1021⟩,⟨Z2006,(R Z6608 u104 104),Z2006,Z2006⟩,⟨(R u87 Z2823 87),Z7483,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z333,(R Z4566 u32 32),Z333,Z333⟩,⟨Z1201,(R (R Z5759 u32 32) u62 62),Z1201,Z1201⟩,⟨(R u107 Z2236 107),Z6856,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3042 107),(R Z7838 u104 104),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4874 u62 62),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1411 u92 92),(R Z6005 u104 104),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6995 u92 92) u104 104),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z907 u26 26),(R Z5290 u62 62),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1840,Z6332,Z1840,Z1840⟩,⟨Z2664,(R Z7349 u16 16),Z2664,Z2664⟩⟩,⟨⟨Z187,(R Z4212 u29 29),Z187,Z187⟩,⟨(R u87 Z1084 87),(R (R Z5636 u26 26) u62 62),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2056,Z6716,Z2056,Z2056⟩,⟨Z2856,Z7573,Z2856,Z2856⟩⟩,⟨⟨Z363,(R Z4644 u62 62),Z363,Z363⟩,⟨Z1254,(R Z5778 u32 32),Z1254,Z1254⟩,⟨(R u107 Z2273 107),(R Z6901 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u109 Z3143 109)⟩,⟨⟨Z565,(R Z4942 u32 32),Z565,Z565⟩,⟨(R Z1515 u94 94),Z6050,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u49 Z2499 49),(R (R Z7062 u16 16) u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3820,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z968 87),(R Z5361 u62 62),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1887,Z6418,Z1887,Z1887⟩,⟨(R u113 Z2713 113),Z7398,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4286,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 (R u22 Z1110 22) 30),(R Z5666 u32 32),(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6769 u16 16) u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2889 u104 104),Z7627,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z391,(R Z4774 u32 32),Z391,Z391⟩,⟨Z1305,(R Z5816 u62 62),Z1305,Z1305⟩,⟨(R u109 Z2314 109),(R Z6930 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z5003 u29 29),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1610,Z6118,Z1610,Z1610⟩,⟨(R u113 Z2519 113),(R Z7175 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z997,(R Z5395 u62 62),Z997,Z997⟩,⟨Z1966,Z6468,Z1966,Z1966⟩,⟨Z2774,(R Z7428 u104 104),Z2774,Z2774⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4508 u62 62),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u87 Z1184 87),(R (R Z5713 u29 29) u32 32),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2205,Z6801,Z2205,Z2205⟩,⟨(R u124 Z2984 124),Z7683,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4847 u62 62),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1368,(R Z5871 u62 62),Z1368,Z1368⟩,⟨(R u45 Z2331 45),(R Z6961 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨Z753,Z5043,Z753,Z753⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6226,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2551 113),(R Z7294 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3688,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z827 u78 78),(R (R Z5258 u29 29) u32 32),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1784,(R Z6284 u16 16),Z1784,Z1784⟩,⟨(R u113 Z2617 113),(R Z7327 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z175,Z4076,Z175,Z175⟩,⟨Z1028,(R (R Z5612 u26 26) u32 32),Z1028,Z1028⟩,⟨Z2021,(R Z6630 u104 104),Z2021,Z2021⟩,⟨(R u87 Z2832 87),Z7507,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4576 u32 32),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1220,(R Z5763 u32 32),Z1220,Z1220⟩,⟨(R u107 Z2240 107),Z6865,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨(R u43 Z519 43),(R Z4881 u62 62),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R (R Z1435 u26 26) u32 32) u60 60),Z6010,(R (R (R Z1435 u26 26) u32 32) u60 60),(R (R (R Z1435 u26 26) u32 32) u60 60)⟩,⟨Z2435,(R Z7016 u104 104),Z2435,Z2435⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z930 u86 86),(R Z5308 u62 62),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1851,Z6350,Z1851,Z1851⟩,⟨Z2670,(R (R Z7359 u16 16) u92 92),Z2670,Z2670⟩⟩,⟨⟨Z191,Z4232,Z191,Z191⟩,⟨(R u22 Z1098 22),(R Z5646 u26 26),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2060,(R Z6725 u104 104),Z2060,Z2060⟩,⟨(R Z2865 u64 64),(R Z7590 u92 92),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z372,Z4680,Z372,Z372⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R Z5784 u32 32) u62 62),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u107 Z2277 107),Z6913,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z590 u16 16),(R (R Z4981 u26 26) u32 32),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1572,Z6058,Z1572,Z1572⟩,⟨(R u113 Z2507 113),Z7077,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z979 87),(R Z5374 u32 32),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u45 Z1892 45),(R Z6428 u104 104),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2720 113),Z7406,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z244,(R (R Z4429 u26 26) u32 32),Z244,Z244⟩,⟨(R u22 Z1114 22),(R Z5678 u62 62),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6779,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2928 113),(R Z7648 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z401 u104 104),Z4791,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1343,Z5828,Z1343,Z1343⟩,⟨(R u109 Z2319 109),(R Z6936 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u109 Z663 109),(R Z5013 u32 32),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1614,(R Z6132 u92 92),Z1614,Z1614⟩,⟨(R u49 Z2523 49),(R Z7183 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1001,(R Z5406 u62 62),Z1001,Z1001⟩,⟨Z1976,Z6476,Z1976,Z1976⟩,⟨(R Z2783 u86 86),(R (R Z7447 u92 92) u104 104),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z302,(R Z4520 u29 29),Z302,Z302⟩,⟨(R u87 Z1188 87),(R (R Z5730 u29 29) u62 62),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u43 Z2222 43),(R Z6812 u104 104),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z2988 124),(R Z7759 u92 92),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u14 Z472 14),(R Z4858 u29 29),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1386,(R Z5966 u16 16),Z1386,Z1386⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6966,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R u128 (R u124 Z3308 124) 128)⟩,⟨⟨Z773,Z5053,Z773,Z773⟩,⟨Z1753,(R Z6242 u16 16),Z1753,Z1753⟩,⟨(R u113 Z2555 113),(R Z7300 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5269 u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1815 107),Z6298,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2649 u60 60),(R Z7332 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z179,Z4098,Z179,Z179⟩,⟨(R Z1037 u92 92),(R Z5617 u26 26),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R Z2047 u104 104),(R Z6662 u104 104),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2841,(R Z7527 u92 92),Z2841,Z2841⟩⟩,⟨⟨(R u87 Z346 87),(R Z4588 u32 32),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1234 87),(R Z5768 u32 32),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2246 43),(R Z6872 u104 104),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u124 (R Z3102 u92 92) 124)⟩,⟨⟨(R u107 Z545 107),(R Z4892 u62 62),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1504,Z6020,Z1504,Z1504⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7024 u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3773,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z934 u86 86),(R Z5346 u26 26),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1859,Z6372,Z1859,Z1859⟩,⟨(R u124 Z2674 124),(R Z7374 u16 16),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4247 u62 62),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u22 Z1102 22),(R Z5654 u29 29),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2064,Z6741,Z2064,Z2064⟩,⟨Z2870,(R Z7594 u92 92),Z2870,Z2870⟩⟩,⟨⟨(R Z379 u16 16),Z4696,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1286,Z5791,Z1286,Z1286⟩,⟨(R u45 Z2301 45),(R Z6920 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u128 Z3195 128)⟩,⟨⟨Z604,(R Z4986 u26 26),Z604,Z604⟩,⟨(R u87 Z1600 87),(R Z6078 u104 104),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2511 113),(R Z7112 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z989,(R Z5378 u32 32),Z989,Z989⟩,⟨(R u109 Z1931 109),Z6438,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2734,Z7415,Z2734,Z2734⟩⟩,⟨⟨(R u14 Z262 14),(R Z4456 u26 26),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u87 Z1176 87),(R Z5696 u62 62),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2176,Z6786,Z2176,Z2176⟩,⟨Z2946,Z7668,Z2946,Z2946⟩⟩,⟨⟨(R Z405 u104 104),(R (R Z4828 u26 26) u32 32),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5841 u62 62),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u109 Z2323 109),Z6941,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 Z3294 128)⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R Z5017 u32 32),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1621,Z6156,Z1621,Z1621⟩,⟨(R u49 Z2527 49),Z7215,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3553⟩⟩,⟨⟨⟨Z152,Z3884,Z152,Z152⟩,⟨Z1005,(R Z5417 u62 62),Z1005,Z1005⟩,⟨Z1988,Z6484,Z1988,Z1988⟩,⟨Z2787,(R Z7468 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z309,(R Z4540 u29 29),Z309,Z309⟩,⟨(R u87 Z1193 87),(R (R Z5745 u29 29) u62 62),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2227 107),Z6822,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2999,(R Z7803 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z489,(R Z4862 u32 32),Z489,Z489⟩,⟨Z1400,Z5978,Z1400,Z1400⟩,⟨(R u109 Z2360 109),(R Z6972 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3318⟩,⟨⟨Z808,Z5199,Z808,Z808⟩,⟨Z1768,(R Z6252 u16 16),Z1768,Z1768⟩,⟨Z2574,(R Z7307 u16 16),Z2574,Z2574⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5273 u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1828 107),Z6304,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u124 Z2659 124),(R Z7338 u16 16),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z183,Z4120,Z183,Z183⟩,⟨Z1042,(R Z5624 u26 26),Z1042,Z1042⟩,⟨Z2052,Z6690,Z2052,Z2052⟩,⟨Z2847,(R Z7568 u92 92),Z2847,Z2847⟩⟩,⟨⟨Z356,Z4608,Z356,Z356⟩,⟨Z1244,(R Z5773 u32 32),Z1244,Z1244⟩,⟨(R u107 Z2269 107),Z6888,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u107 Z554 107),(R Z4903 u62 62),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1509,(R Z6040 u16 16),Z1509,Z1509⟩,⟨(R Z2483 u104 104),Z7032,(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z959 u23 23),(R Z5353 u32 32),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1879,Z6402,Z1879,Z1879⟩,⟨(R u49 Z2688 49),(R (R Z7385 u16 16) u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4272 u29 29),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 (R u22 Z1106 22) 30),(R Z5662 u29 29),(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨Z2068,(R Z6764 u16 16),Z2068,Z2068⟩,⟨(R u128 Z2877 128),Z7614,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z384,(R Z4732 u62 62),Z384,Z384⟩,⟨Z1293,(R Z5805 u62 62),Z1293,Z1293⟩,⟨(R u45 Z2309 45),(R (R Z6926 u16 16) u104 104),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3211⟩,⟨⟨(R Z615 u92 92),Z4993,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u87 Z1606 87),Z6094,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2515 113),(R Z7158 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3845,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z993,Z5386,Z993,Z993⟩,⟨Z1956,(R Z6454 u92 92),Z1956,Z1956⟩,⟨Z2763,Z7420,Z2763,Z2763⟩⟩,⟨⟨Z286,(R Z4476 u32 32),Z286,Z286⟩,⟨(R u87 Z1180 87),(R (R Z5709 u29 29) u32 32),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2201,Z6793,Z2201,Z2201⟩,⟨(R u124 Z2975 124),(R Z7675 u104 104),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4836 u26 26) u62 62),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1361,(R Z5855 u62 62),Z1361,Z1361⟩,⟨(R u109 Z2327 109),Z6947,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u128 Z3299 128)⟩,⟨⟨(R Z748 u16 16),(R Z5027 u62 62),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u128 Z1671 128),(R Z6194 u92 92),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u49 Z2531 49),Z7275,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3572⟩⟩,⟨⟨⟨Z161,(R Z4006 u29 29),Z161,Z161⟩,⟨Z1009,(R Z5597 u26 26),Z1009,Z1009⟩,⟨(R Z1992 u104 104),(R Z6550 u92 92),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R Z2812 u23 23),(R Z7475 u104 104),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u87 Z329 87),(R Z4556 u32 32),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1197 87),(R Z5754 u32 32),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u107 Z2232 107),(R Z6833 u104 104),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7823,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z501,(R Z4867 u32 32),Z501,Z501⟩,⟨(R Z1407 u92 92),(R Z5990 u92 92),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6978,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3323⟩,⟨⟨Z812,(R Z5242 u26 26),Z812,Z812⟩,⟨Z1772,(R Z6268 u16 16),Z1772,Z1772⟩,⟨(R u49 Z2588 49),(R Z7315 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3680,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z824 u78 78),Z5254,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1780,(R Z6278 u16 16),Z1780,Z1780⟩,⟨(R u113 Z2613 113),(R (R Z7322 u16 16) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z172,(R Z4044 u62 62),Z172,Z172⟩,⟨Z1022,(R (R Z5609 u26 26) u32 32),Z1022,Z1022⟩,⟨Z2017,Z6612,Z2017,Z2017⟩,⟨(R u87 Z2828 87),Z7489,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4568 u32 32),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u22 Z1213 22),(R Z5760 u32 32),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨(R u107 Z2237 107),(R Z6857 u104 104),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3044 107),Z7843,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z510 u78 78),Z4876,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1412,(R Z6006 u104 104),Z1412,Z1412⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6997 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z923,(R Z5296 u62 62),Z923,Z923⟩,⟨Z1841,Z6334,Z1841,Z1841⟩,⟨(R u124 Z2665 124),(R (R (R Z7356 u16 16) u92 92) u104 104),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z188,(R Z4214 u32 32),Z188,Z188⟩,⟨(R Z1093 u86 86),(R Z5639 u26 26),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2057,Z6718,Z2057,Z2057⟩,⟨Z2859,Z7574,Z2859,Z2859⟩⟩,⟨⟨Z365,Z4648,Z365,Z365⟩,⟨(R (R Z1275 u26 26) u29 29),(R Z5779 u32 32),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6904,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u109 Z3145 109)⟩,⟨⟨Z579,Z4943,Z579,Z579⟩,⟨(R Z1516 u94 94),Z6052,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u49 Z2503 49),(R Z7064 u16 16),(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3821,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z969 87),(R (R Z5363 u29 29) u32 32),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z1888 u104 104),Z6420,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u113 Z2714 113),Z7399,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4300,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1111 22),(R Z5667 u32 32),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6773 u16 16) u104 104),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u49 Z2898 49),Z7639,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z393,(R Z4782 u62 62),Z393,Z393⟩,⟨Z1306,Z5818,Z1306,Z1306⟩,⟨(R u109 Z2315 109),Z6932,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 Z3239 128)⟩,⟨⟨(R u109 Z657 109),(R Z5006 u29 29),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1611,Z6120,Z1611,Z1611⟩,⟨(R u113 Z2520 113),(R Z7176 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z998,Z5398,Z998,Z998⟩,⟨Z1967,(R Z6470 u104 104),Z1967,Z1967⟩,⟨Z2777,Z7429,Z2777,Z2777⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4512,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u87 Z1185 87),(R (R (R Z5715 u29 29) u32 32) u62 62),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2206,Z6802,Z2206,Z2206⟩,⟨(R u124 Z2985 124),(R (R Z7742 u92 92) u104 104),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z455,Z4848,Z455,Z455⟩,⟨Z1369,Z5954,Z1369,Z1369⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6963,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R u128 Z3304 128)⟩,⟨⟨Z755,(R Z5045 u62 62),Z755,Z755⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6234 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7295 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z828,(R (R Z5266 u29 29) u62 62),Z828,Z828⟩,⟨(R u43 Z1789 43),(R Z6286 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2626,(R Z7328 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z176,(R Z4080 u29 29),Z176,Z176⟩,⟨Z1031,(R (R Z5613 u26 26) u32 32),Z1031,Z1031⟩,⟨(R Z2043 u104 104),Z6638,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u87 Z2833 87),Z7508,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4582 u32 32) u62 62),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1226 u23 23) u32 32),(R Z5764 u32 32),(R (R Z1226 u23 23) u32 32),(R (R Z1226 u23 23) u32 32)⟩,⟨(R u107 Z2241 107),(R Z6869 u104 104),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R u43 Z522 43),Z4884,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R (R Z1436 u26 26) u32 32) u60 60),Z6012,(R (R (R Z1436 u26 26) u32 32) u60 60),(R (R (R Z1436 u26 26) u32 32) u60 60)⟩,⟨(R Z2456 u64 64),Z7018,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z931 u86 86),(R Z5312 u62 62),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1853,Z6354,Z1853,Z1853⟩,⟨(R u124 Z2671 124),(R (R Z7371 u16 16) u104 104),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z192,Z4240,Z192,Z192⟩,⟨(R u22 Z1099 22),(R (R Z5648 u26 26) u62 62),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2061,Z6727,Z2061,Z2061⟩,⟨(R Z2866 u64 64),(R (R Z7591 u92 92) u104 104),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4686 u62 62),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1281,(R Z5785 u32 32),Z1281,Z1281⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6917 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3153⟩,⟨⟨Z592,(R Z4982 u26 26),Z592,Z592⟩,⟨Z1591,(R Z6062 u92 92),Z1591,Z1591⟩,⟨(R u113 Z2508 113),Z7078,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z980 87),(R Z5375 u32 32),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u109 Z1918 109),Z6430,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2725 113),Z7407,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z247,(R (R Z4430 u26 26) u32 32),Z247,Z247⟩,⟨(R u30 (R u22 Z1115 22) 30),(R Z5685 u62 62),(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6780,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2934 113),(R Z7661 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z402 u104 104),Z4794,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1353,(R Z5837 u62 62),Z1353,Z1353⟩,⟨(R u109 Z2320 109),Z6938,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3263⟩,⟨⟨(R u109 Z664 109),(R Z5014 u32 32),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1615 87),Z6140,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2524 49),(R Z7184 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1002,(R Z5410 u62 62),Z1002,Z1002⟩,⟨Z1979,Z6478,Z1979,Z1979⟩,⟨(R Z2784 u86 86),(R Z7448 u92 92),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨Z304,(R Z4524 u29 29),Z304,Z304⟩,⟨(R u87 Z1189 87),(R Z5737 u29 29),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2223 43),Z6813,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2990,(R Z7763 u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u14 Z477 14),(R Z4859 u32 32),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1397,(R Z5968 u16 16),Z1397,Z1397⟩,⟨(R u109 Z2356 109),Z6967,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨Z774,(R Z5056 u62 62),Z774,Z774⟩,⟨Z1754,(R Z6244 u16 16),Z1754,Z1754⟩,⟨(R u113 Z2556 113),(R (R Z7301 u16 16) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5270 u32 32),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1818 107),Z6300,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2650 u60 60),(R (R Z7333 u16 16) u92 92),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z180,Z4100,Z180,Z180⟩,⟨Z1038,(R Z5618 u26 26),Z1038,Z1038⟩,⟨Z2048,(R Z6664 u104 104),Z2048,Z2048⟩,⟨Z2843,(R Z7552 u104 104),Z2843,Z2843⟩⟩,⟨⟨Z348,Z4592,Z348,Z348⟩,⟨(R u87 Z1235 87),(R Z5769 u32 32),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u43 Z2247 43),Z6874,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3105⟩,⟨⟨(R u107 Z547 107),Z4894,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1505,Z6032,Z1505,Z1505⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7025 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z936,(R Z5348 u26 26),Z936,Z936⟩,⟨Z1862,Z6384,Z1862,Z1862⟩,⟨Z2677,(R (R Z7377 u16 16) u104 104),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z200 1),(R Z4248 u62 62),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u30 (R u22 Z1103 22) 30),(R Z5656 u29 29),(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨Z2065,(R Z6742 u104 104),Z2065,Z2065⟩,⟨(R u128 Z2871 128),Z7608,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z380,(R Z4704 u62 62),Z380,Z380⟩,⟨Z1287,Z5792,Z1287,Z1287⟩,⟨(R u45 Z2306 45),(R (R Z6922 u16 16) u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u128 Z3196 128)⟩,⟨⟨(R Z612 u92 92),(R (R Z4989 u26 26) u62 62),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1601,(R Z6080 u104 104),Z1601,Z1601⟩,⟨(R u113 Z2512 113),Z7114,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3831,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z990,(R (R Z5380 u32 32) u62 62),Z990,Z990⟩,⟨Z1939,Z6440,Z1939,Z1939⟩,⟨(R u22 Z2750 22),(R Z7417 u104 104),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u22 Z263 22),(R (R Z4464 u26 26) u62 62),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u87 Z1177 87),(R Z5703 u62 62),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2177,(R Z6787 u104 104),Z2177,Z2177⟩,⟨(R (R (R Z2968 u26 26) u60 60) u62 62),Z7669,(R (R (R Z2968 u26 26) u60 60) u62 62),(R (R (R Z2968 u26 26) u60 60) u62 62)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4829 u26 26),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1358 u94 94),Z5843,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2324 109),Z6942,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨Z724,(R (R Z5019 u32 32) u62 62),Z724,Z724⟩,⟨Z1659,(R Z6170 u16 16),Z1659,Z1659⟩,⟨(R u49 Z2528 49),Z7223,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3555⟩⟩,⟨⟨⟨Z158,Z3885,Z158,Z158⟩,⟨Z1006,(R (R Z5588 u26 26) u32 32),Z1006,Z1006⟩,⟨Z1989,Z6518,Z1989,Z1989⟩,⟨Z2795,Z7469,Z2795,Z2795⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z4546 u29 29) u62 62),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1194 87),(R (R Z5748 u29 29) u62 62),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2228 107),(R Z6823 u104 104),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3018 43),(R Z7804 u104 104),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z495,(R Z4863 u32 32),Z495,Z495⟩,⟨Z1401,Z5981,Z1401,Z1401⟩,⟨(R u109 Z2361 109),Z6975,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3319⟩,⟨⟨Z809,Z5204,Z809,Z809⟩,⟨Z1769,(R (R Z6256 u16 16) u92 92),Z1769,Z1769⟩,⟨(R u49 Z2576 49),(R Z7308 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5275 u32 32) u62 62),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1830 107),(R Z6312 u92 92),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2661,(R Z7339 u16 16),Z2661,Z2661⟩⟩,⟨⟨Z184,Z4192,Z184,Z184⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z5627 u26 26),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2053,Z6694,Z2053,Z2053⟩,⟨Z2850,Z7570,Z2850,Z2850⟩⟩,⟨⟨Z357,(R Z4616 u62 62),Z357,Z357⟩,⟨Z1246,(R Z5774 u32 32),Z1246,Z1246⟩,⟨(R u107 Z2270 107),Z6889,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u107 Z556 107),(R Z4927 u32 32),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1510,Z6042,Z1510,Z1510⟩,⟨(R u49 Z2490 49),(R Z7055 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3811,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z960,Z5355,Z960,Z960⟩,⟨(R Z1884 u104 104),Z6404,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u49 Z2694 49),(R Z7388 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4274 u32 32),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1107 22),(R Z5663 u32 32),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2069,(R Z6765 u16 16),Z2069,Z2069⟩,⟨Z2879,(R Z7618 u104 104),Z2879,Z2879⟩⟩,⟨⟨Z385,(R Z4741 u32 32),Z385,Z385⟩,⟨Z1301,Z5807,Z1301,Z1301⟩,⟨(R u45 Z2310 45),(R Z6927 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z616 u92 92),Z4994,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u87 Z1607 87),(R Z6106 u16 16),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2516 113),(R Z7159 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3847,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z994,(R Z5388 u62 62),Z994,Z994⟩,⟨Z1959,(R Z6456 u92 92),Z1959,Z1959⟩,⟨Z2768,(R Z7424 u92 92),Z2768,Z2768⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4480,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u87 Z1181 87),(R (R Z5710 u29 29) u32 32),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2202,Z6794,Z2202,Z2202⟩,⟨(R u124 Z2976 124),Z7678,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4838 u29 29),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,(R Z5858 u62 62),Z1362,Z1362⟩,⟨(R u109 Z2328 109),(R Z6953 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u128 Z3300 128)⟩,⟨⟨(R Z749 u16 16),(R Z5034 u62 62),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1672 u92 92) u94 94),Z6206,(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u49 Z2532 49),(R Z7279 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3575⟩⟩,⟨⟨⟨Z162,(R Z4008 u29 29),Z162,Z162⟩,⟨Z1016,(R (R (R Z5598 u26 26) u29 29) u32 32),Z1016,Z1016⟩,⟨(R Z1993 u104 104),(R Z6552 u92 92),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R Z2813 u23 23),(R Z7476 u104 104),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z330,(R Z4560 u32 32),Z330,Z330⟩,⟨(R u87 Z1198 87),(R Z5755 u32 32),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u107 Z2233 107),(R (R Z6842 u92 92) u104 104),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7833 u104 104),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z505,Z4868,Z505,Z505⟩,⟨(R Z1408 u92 92),(R Z5992 u92 92),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6979,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3324⟩,⟨⟨Z813,(R (R Z5245 u26 26) u62 62),Z813,Z813⟩,⟨Z1774,(R (R Z6270 u16 16) u104 104),Z1774,Z1774⟩,⟨(R u113 Z2602 113),(R Z7316 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3683,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z825 u78 78),(R Z5256 u62 62),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1781,(R Z6280 u16 16),Z1781,Z1781⟩,⟨(R u113 Z2614 113),(R Z7325 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z173,Z4056,Z173,Z173⟩,⟨Z1025,(R (R Z5610 u26 26) u32 32),Z1025,Z1025⟩,⟨Z2018,Z6616,Z2018,Z2018⟩,⟨(R u87 Z2829 87),(R Z7502 u92 92),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z335,(R Z4572 u32 32),Z335,Z335⟩,⟨(R u22 Z1214 22),(R Z5761 u32 32),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u107 Z2238 107),Z6858,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z511 u78 78),Z4878,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1421,(R Z6007 u104 104),Z1421,Z1421⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7010 u104 104),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z924,(R Z5301 u62 62),Z924,Z924⟩,⟨Z1849,Z6336,Z1849,Z1849⟩,⟨(R u124 Z2668 124),(R (R Z7357 u16 16) u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z189,(R Z4216 u32 32),Z189,Z189⟩,⟨(R u22 Z1096 22),(R (R Z5641 u26 26) u62 62),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2058,Z6719,Z2058,Z2058⟩,⟨(R Z2861 u64 64),Z7575,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z366,(R Z4668 u62 62),Z366,Z366⟩,⟨(R (R Z1276 u26 26) u29 29),(R (R Z5781 u32 32) u62 62),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R u107 Z2275 107),Z6905,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z587 u16 16),Z4946,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1517 u94 94),Z6054,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2505 49),(R Z7065 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z970,(R (R Z5371 u29 29) u62 62),Z970,Z970⟩,⟨(R Z1889 u104 104),Z6422,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u113 Z2718 113),(R Z7401 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4312,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 (R u22 Z1112 22) 30),(R Z5668 u32 32),(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6775 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u49 Z2902 49),(R (R Z7646 u92 92) u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z396,(R Z4786 u26 26),Z396,Z396⟩,⟨Z1341,Z5819,Z1341,Z1341⟩,⟨(R u109 Z2316 109),Z6933,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 Z3241 128)⟩,⟨⟨(R u109 Z659 109),(R (R Z5010 u29 29) u62 62),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1612 87),Z6124,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2521 113),(R Z7180 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z999,Z5399,Z999,Z999⟩,⟨Z1969,(R Z6472 u104 104),Z1969,Z1969⟩,⟨Z2781,Z7430,Z2781,Z2781⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R Z4514 u29 29) u32 32),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u87 Z1186 87),(R (R Z5716 u29 29) u32 32),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2212 43),Z6806,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z2986 124),(R (R Z7754 u92 92) u104 104),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z459,(R (R Z4849 u29 29) u32 32),Z459,Z459⟩,⟨Z1371,Z5956,Z1371,Z1371⟩,⟨(R u45 Z2334 45),Z6964,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 Z3306 128)⟩,⟨⟨Z758,Z5046,Z758,Z758⟩,⟨Z1731,(R Z6236 u16 16),Z1731,Z1731⟩,⟨(R u113 Z2553 113),(R (R Z7297 u16 16) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z829 u78 78),(R Z5267 u29 29),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u43 Z1801 43),(R Z6288 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2628,(R Z7329 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z177,(R Z4084 u32 32),Z177,Z177⟩,⟨Z1034,(R (R (R Z5615 u26 26) u32 32) u62 62),Z1034,Z1034⟩,⟨(R Z2044 u104 104),(R Z6658 u104 104),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2834,(R (R Z7525 u92 92) u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4584 u32 32) u62 62),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1232 87),(R (R Z5766 u32 32) u62 62),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u43 Z2243 43),(R Z6870 u104 104),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨(R u43 Z531 43),Z4885,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R (R Z1439 u26 26) u32 32) u60 60),Z6014,(R (R (R Z1439 u26 26) u32 32) u60 60),(R (R (R Z1439 u26 26) u32 32) u60 60)⟩,⟨(R Z2457 u16 16),(R Z7022 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z932 u86 86),(R (R Z5342 u26 26) u32 32),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1856,Z6356,Z1856,Z1856⟩,⟨(R u124 Z2672 124),(R Z7372 u16 16),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z193,(R Z4245 u62 62),Z193,Z193⟩,⟨(R u30 (R u22 Z1100 22) 30),(R (R Z5652 u26 26) u62 62),(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨Z2062,(R Z6732 u16 16),Z2062,Z2062⟩,⟨Z2867,(R Z7592 u92 92),Z2867,Z2867⟩⟩,⟨⟨(R Z377 u16 16),(R Z4688 u62 62),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1283,(R (R Z5788 u32 32) u62 62),Z1283,Z1283⟩,⟨(R u45 Z2299 45),(R Z6918 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 Z3185 128)⟩,⟨⟨Z596,(R Z4983 u26 26),Z596,Z596⟩,⟨(R (R (R Z1593 u23 23) u29 29) u32 32),Z6072,(R (R (R Z1593 u23 23) u29 29) u32 32),(R (R (R Z1593 u23 23) u29 29) u32 32)⟩,⟨(R u113 Z2509 113),(R Z7097 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3828,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z981 87),(R Z5376 u32 32),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u109 Z1924 109),Z6434,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2726 113),Z7411,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u22 (R u14 Z255 14) 22),(R (R Z4431 u26 26) u32 32),(R u22 (R u14 Z255 14) 22),(R u22 (R u14 Z255 14) 22)⟩,⟨(R u22 Z1118 22),(R Z5691 u62 62),(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨Z2155,Z6781,Z2155,Z2155⟩,⟨(R u113 Z2937 113),Z7663,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z403 u104 104),Z4795,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5838,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u109 Z2321 109),Z6939,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨(R Z665 u78 78),(R Z5015 u32 32),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u87 Z1616 87),(R Z6148 u104 104),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2525 49),(R Z7185 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3528⟩⟩,⟨⟨⟨Z139,Z3881,Z139,Z139⟩,⟨Z1003,(R Z5413 u62 62),Z1003,Z1003⟩,⟨Z1986,Z6480,Z1986,Z1986⟩,⟨(R Z2785 u86 86),(R Z7449 u92 92),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z305,(R Z4532 u29 29),Z305,Z305⟩,⟨(R u87 Z1190 87),(R (R Z5741 u29 29) u62 62),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2225 43),Z6814,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2991,(R Z7797 u104 104),Z2991,Z2991⟩⟩,⟨⟨(R Z483 u26 26),(R Z4860 u32 32),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1398,Z5972,Z1398,Z1398⟩,⟨(R u109 Z2357 109),Z6968,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 Z3314 128)⟩,⟨⟨Z775,Z5196,Z775,Z775⟩,⟨Z1755,(R Z6246 u16 16),Z1755,Z1755⟩,⟨(R u113 Z2557 113),(R Z7302 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3712,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5271 u32 32),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1819 107),Z6301,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2651,(R Z7336 u16 16),Z2651,Z2651⟩⟩,⟨⟨Z181,Z4108,Z181,Z181⟩,⟨(R Z1040 u92 92),(R Z5620 u26 26),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2050,Z6674,Z2050,Z2050⟩,⟨Z2844,(R Z7553 u104 104),Z2844,Z2844⟩⟩,⟨⟨Z353,Z4596,Z353,Z353⟩,⟨(R u87 Z1236 87),(R Z5770 u32 32),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2249 43),(R Z6885 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u107 Z548 107),(R Z4896 u62 62),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1506,Z6034,Z1506,Z1506⟩,⟨(R u128 Z2477 128),Z7027,(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z957 u23 23),(R (R Z5350 u26 26) u62 62),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1863,Z6386,Z1863,Z1863⟩,⟨Z2681,(R Z7379 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z206 1),Z4252,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u30 (R u22 Z1104 22) 30),(R Z5658 u29 29),(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨Z2066,(R Z6748 u16 16),Z2066,Z2066⟩,⟨Z2873,(R Z7612 u104 104),Z2873,Z2873⟩⟩,⟨⟨Z381,Z4708,Z381,Z381⟩,⟨Z1290,Z5797,Z1290,Z1290⟩,⟨(R u45 Z2307 45),(R Z6924 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u128 Z3198 128)⟩,⟨⟨Z613,(R Z4990 u26 26),Z613,Z613⟩,⟨(R u87 Z1603 87),Z6086,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2513 113),(R Z7133 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3842,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z991,(R Z5381 u32 32),Z991,Z991⟩,⟨Z1943,Z6442,Z1943,Z1943⟩,⟨(R Z2755 u62 62),Z7418,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R Z4468 u26 26),(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,⟨(R u87 Z1178 87),(R Z5707 u62 62),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2178,Z6788,Z2178,Z2178⟩,⟨(R (R (R Z2972 u26 26) u60 60) u62 62),(R Z7673 u104 104),(R (R (R Z2972 u26 26) u60 60) u62 62),(R (R (R Z2972 u26 26) u60 60) u62 62)⟩⟩,⟨⟨Z429,(R Z4831 u26 26),Z429,Z429⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5845 u62 62),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 Z2325 109),Z6943,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨(R Z746 u16 16),(R Z5020 u32 32),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u128 Z1660 128),(R Z6172 u16 16),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u49 Z2529 49),Z7234,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3557⟩⟩,⟨⟨⟨Z159,Z3886,Z159,Z159⟩,⟨Z1007,(R Z5593 u26 26),Z1007,Z1007⟩,⟨(R Z1990 u104 104),(R Z6540 u92 92),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R Z2810 u23 23),Z7470,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z324 u23 23),(R (R Z4548 u29 29) u62 62),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u87 Z1195 87),(R (R Z5752 u29 29) u62 62),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u107 Z2229 107),Z6824,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7819 u104 104),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z499,(R Z4864 u32 32),Z499,Z499⟩,⟨Z1403,Z5982,Z1403,Z1403⟩,⟨(R u109 Z2363 109),(R Z6976 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3320⟩,⟨⟨Z810,(R Z5206 u62 62),Z810,Z810⟩,⟨Z1770,(R Z6264 u16 16),Z1770,Z1770⟩,⟨(R u49 Z2579 49),(R (R Z7310 u16 16) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3724,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5276 u32 32),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1833,Z6320,Z1833,Z1833⟩,⟨(R u124 Z2662 124),(R Z7340 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z185,Z4206,Z185,Z185⟩,⟨(R u87 Z1082 87),(R (R Z5630 u26 26) u62 62),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2054,Z6713,Z2054,Z2054⟩,⟨Z2852,Z7571,Z2852,Z2852⟩⟩,⟨⟨Z359,Z4624,Z359,Z359⟩,⟨Z1247,(R Z5775 u32 32),Z1247,Z1247⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6895 u104 104),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u107 Z557 107),(R Z4935 u62 62),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1513 u94 94),Z6044,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u49 Z2495 49),(R Z7056 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z962 u23 23),Z5356,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R Z1885 u104 104),Z6406,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u113 Z2708 113),(R Z7389 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4276 u32 32),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1108 22),(R Z5664 u32 32),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2072,(R Z6766 u16 16),Z2072,Z2072⟩,⟨(R u128 Z2881 128),(R Z7619 u104 104),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z387,Z4743,Z387,Z387⟩,⟨Z1302,(R Z5809 u62 62),Z1302,Z1302⟩,⟨(R u45 Z2311 45),(R Z6928 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z617 u92 92),(R Z5000 u62 62),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1608,(R Z6108 u16 16),Z1608,Z1608⟩,⟨(R u113 Z2517 113),(R Z7160 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3848,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z995,Z5392,Z995,Z995⟩,⟨Z1962,Z6464,Z1962,Z1962⟩,⟨Z2771,Z7426,Z2771,Z2771⟩⟩,⟨⟨(R Z295 u78 78),Z4484,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1182 87),(R (R Z5711 u29 29) u32 32),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2203,(R Z6796 u92 92),Z2203,Z2203⟩,⟨Z2978,Z7679,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z443 65),(R Z4839 u32 32),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1365,(R Z5862 u62 62),Z1365,Z1365⟩,⟨Z2329,Z6955,Z2329,Z2329⟩,(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨Z751,Z5036,Z751,Z751⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6214,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2549 113),(R Z7280 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3578⟩⟩,⟨⟨⟨Z163,(R Z4010 u32 32),Z163,Z163⟩,⟨Z1018,(R (R Z5602 u26 26) u29 29),Z1018,Z1018⟩,⟨Z1994,(R Z6554 u92 92),Z1994,Z1994⟩,⟨(R u87 Z2817 87),Z7479,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z331,(R Z4562 u32 32),Z331,Z331⟩,⟨(R u87 Z1199 87),(R Z5756 u32 32),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u107 Z2234 107),(R Z6843 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3037 107),(R Z7834 u104 104),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z506 u78 78),Z4871,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1409 u92 92),Z6000,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6980,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3325⟩,⟨⟨Z820,(R Z5247 u29 29),Z820,Z820⟩,⟨Z1775,(R (R Z6272 u16 16) u104 104),Z1775,Z1775⟩,⟨(R u113 Z2603 113),(R Z7317 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3672⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31698 ok31698)
