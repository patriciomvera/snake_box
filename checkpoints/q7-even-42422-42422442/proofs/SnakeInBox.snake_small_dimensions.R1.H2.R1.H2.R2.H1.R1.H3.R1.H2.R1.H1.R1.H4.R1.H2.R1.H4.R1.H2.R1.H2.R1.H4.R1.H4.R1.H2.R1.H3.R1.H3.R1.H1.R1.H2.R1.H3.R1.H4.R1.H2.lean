import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s28497 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139651064250494) (lf 57349) (lf 57349)) (node (lf 1433647) (lf 1144026466142371916) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 936823494652559368) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 9003074050948594499626) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7379382255801213173892) (lf 92369581113384) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 64324987297813) (lf 105565196877876) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002143725928598) (lf 93462246801420) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9445854497302812360920) (lf 9003056057440805912656) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10268893331) (lf 810740302104395816) (lf 10268893331) (lf 10268893331)) (node (lf 499765) (lf 116009482878988) (lf 499765) (lf 499765)) (node (lf 7852564549) (lf 9002758786880050085908) (lf 7852564549) (lf 7852564549)) (lf 3277077)) (node (node (lf 100617059360903) (lf 1144030863786229844) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259970569) (lf 1044951123167608870) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 1062939679261130788) (lf 16040943787) (lf 16040943787)) (lf 3408249))) (node (node (node (lf 1597587) (lf 1080971124630487086) (lf 1597587) (lf 1597587)) (node (lf 96218744414351) (lf 864786797241417768) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178579145) (lf 9445480638052814864392) (lf 132505178579145) (lf 132505178579145)) (node (lf 68727597867093) (lf 8707908135768241799218) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1215997189164187654) (lf 1116985076229275688) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1098977826827436180) (lf 1116992771468492854) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1007691) (lf 1153019369732063244) (lf 1007691) (lf 1007691)) (lf 14020102025499227619436)) (node (node (lf 118757524684936) (lf 1144009973065302062) (lf 118757524684936) (lf 118757524684936)) (node (lf 140200686117039) (lf 140752454680588) (lf 140200686117039) (lf 140200686117039)) (node (lf 16577798375) (lf 9002812830075578630164) (lf 16577798375) (lf 16577798375)) (lf 3424565)) (node (node (lf 7046766631) (lf 1116985077168799784) (lf 7046766631) (lf 7046766631)) (node (lf 8560262138234951729288) (lf 950363986925699122) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131957302001868) (lf 9003056033251550101540) (lf 131957302001868) (lf 131957302001868)) (lf 3473791))) (node (node (node (lf 1105927) (lf 136352529645688) (lf 1105927) (lf 1105927)) (node (lf 925737) (lf 1144019869743693864) (lf 925737) (lf 925737)) (node (lf 12544308436063486623812) (lf 8781496930589865377800) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1117027413064843444) (lf 1098992666072973368) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 7600842271574581174410) (lf 113262583742542) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 9076653868811560468630) (lf 113262583578702) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804045) (lf 1153029265336860684) (lf 14832804045) (lf 14832804045)) (lf 9445881518900173848766)) (node (node (lf 999903581552459918) (lf 1080963976328511542) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441922748) (lf 1062972117538930708) (lf 140750441922748) (lf 140750441922748)) (node (lf 108807456308923179341512744) (lf 9445795896623801139220) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3490125)) (node (node (lf 128104447402121) (lf 918833290633904180) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912724082885) (lf 1044951124644003900) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773485231) (lf 9445579733737291612198) (lf 140203773485231) (lf 140203773485231)) (lf 112163273506892))) (node (node (node (lf 1188989886728839174) (lf 136352529088632) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 31339638579221) (lf 9372026945722454507560) (lf 31339638579221) (lf 31339638579221)) (node (lf 729111) (lf 1098959680723648524) (lf 729111) (lf 729111)) (node (lf 70926621122665) (lf 8707908141265799938108) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5704687637) (lf 1144050654458658936) (lf 5704687637) (lf 5704687637)) (node (lf 16845873331) (lf 1144030862041382996) (lf 16845873331) (lf 16845873331)) (node (lf 1925351) (lf 6936741461720796839950) (lf 1925351) (lf 1925351)) (lf 141303956250817)) (node (node (lf 1026919682362613922) (lf 109961364340808) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 117111747289221) (lf 1044951123033391140) (lf 117111747289221) (lf 117111747289221)) (node (lf 136904835670185) (lf 9002776810074652622884) (lf 136904835670185) (lf 136904835670185)) (lf 3473761)) (node (node (lf 4093992997) (lf 112163072229452) (lf 4093992997) (lf 4093992997)) (node (lf 12322785372643846045710) (lf 1062977069569114216) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 8657969263) (lf 1098971775351849002) (lf 8657969263) (lf 8657969263)) (lf 107214464598068)))) (node (node (node (node (lf 1138821) (lf 900827139132686376) (lf 1138821) (lf 1138821)) (node (lf 7449468971) (lf 1144027565653999694) (lf 7449468971) (lf 7449468971)) (node (lf 5436465225) (lf 7674512142180183867400) (lf 5436465225) (lf 5436465225)) (node (lf 1153054011731837160) (lf 9445831937515448074282) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7379454317793767399556) (lf 12886196368) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 103915996995733) (lf 8855392017465150701620) (lf 103915996995733) (lf 103915996995733)) (node (lf 8120901717) (lf 1044928579017981964) (lf 8120901717) (lf 8120901717)) (node (lf 1153058410315186392) (lf 8781713156148537688168) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10671546515) (lf 1080956279747117096) (lf 10671546515) (lf 10671546515)) (node (lf 12953559221) (lf 122606955347980) (lf 12953559221) (lf 12953559221)) (node (lf 15638241445) (lf 6936741465019331723284) (lf 15638241445) (lf 15638241445)) (lf 3260711)) (node (node (lf 6715398561535624495238) (lf 136349643407480) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 110514274869385) (lf 1098994318696153126) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 7231970443788607258660) (lf 1941613) (lf 1941613)) (lf 3187075))) (node (node (node (lf 2483101701) (lf 918841538581725238) (lf 2483101701) (lf 2483101701)) (node (lf 131403384971407) (lf 864790095776350248) (lf 131403384971407) (lf 131403384971407)) (node (lf 1080978823360118984) (lf 7231925392399170682888) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 136905641320661) (lf 8781713126461723738162) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 113809185431691) (lf 1116988374764159022) (lf 113809185431691) (lf 113809185431691)) (node (lf 31339772796967) (lf 1080973874617516104) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810635) (lf 134148203675660) (lf 1810635) (lf 1810635)) (lf 2089087)) (node (node (lf 1302683) (lf 918833290231250996) (lf 1302683) (lf 1302683)) (node (lf 17114325175) (lf 950362884998135822) (lf 17114325175) (lf 17114325175)) (node (lf 16040911047) (lf 1062930883168108564) (lf 16040911047) (lf 16040911047)) (lf 3227961)) (node (node (lf 3825541157) (lf 819750800296689710) (lf 3825541157) (lf 3825541157)) (node (lf 5302231115) (lf 1153044112099770418) (lf 5302231115) (lf 5302231115)) (node (lf 62129856700463) (lf 9003083054849314373668) (lf 62129856700463) (lf 62129856700463)) (lf 12886237328))) (node (node (node (lf 9597689991) (lf 139651064529022) (lf 9597689991) (lf 9597689991)) (node (lf 92487031301390908245950482) (lf 7600977385056530694184) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704738771141) (lf 9003074032256896827400) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523800631) (lf 1099008059235991608) (lf 8523800631) (lf 8523800631))) (node (node (lf 9731948680) (lf 12886081660) (lf 9731948680) (lf 9731948680)) (node (lf 66524279119913) (lf 116561118462036) (lf 66524279119913) (lf 66524279119913)) (node (lf 1826975) (lf 1062977062656868364) (lf 1826975) (lf 1826975)) (lf 70927023841393)) (node (node (lf 352291) (lf 109964048924744) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 950352990869733412) (lf 1614019) (lf 1614019)) (node (lf 132506789404873) (lf 6936723459416915230756) (lf 132506789404873) (lf 132506789404873)) (lf 3457359)) (node (node (lf 1044928033423917192) (lf 1116991674238566452) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306155323589) (lf 1071979319478042684) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773255855) (lf 8707908129171172032550) (lf 140203773255855) (lf 140203773255855)) (lf 131952335323248))) (node (node (node (lf 110510650499207) (lf 95667713343534) (lf 110510650499207) (lf 110510650499207)) (node (lf 64325524299827) (lf 864790096179003438) (lf 64325524299827) (lf 64325524299827)) (node (lf 1827033) (lf 801730896981164044) (lf 1827033) (lf 1827033)) (node (lf 113643749955258445950943320) (lf 9003074060844199149628) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 117110136283283) (lf 98966650945588) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819259547) (lf 1144050653250683000) (lf 12819259547) (lf 12819259547)) (node (lf 1990891) (lf 8707709957593427836942) (lf 1990891) (lf 1990891)) (lf 141303889133760)) (node (node (lf 1368103) (lf 1080976070956417100) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 1071972720797663268) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9150634525732254580904) (lf 7010564478907416199204) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3178857)) (node (node (lf 7315365931) (lf 136352328040568) (lf 7315365931) (lf 7315365931)) (node (lf 114912858300559) (lf 1071986467847127148) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194641) (lf 8560136020396645777450) (lf 7584194641) (lf 7584194641)) (lf 13087801502)))) (node (node (node (node (lf 1138823) (lf 1144006675268616232) (lf 1138823) (lf 1138823)) (node (lf 4228243471) (lf 1144030864188883028) (lf 4228243471) (lf 4228243471)) (node (lf 7583965257) (lf 6936714436824497684488) (lf 7583965257) (lf 7583965257)) (node (lf 1153054011597586640) (lf 1062947375842525234) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10403045515) (lf 116558836924500) (lf 10403045515) (lf 10403045515)) (node (lf 134702322573461) (lf 1116991671956865076) (lf 134702322573461) (lf 134702322573461)) (node (lf 14564368585) (lf 1153014971685486604) (lf 14564368585) (lf 14564368585)) (node (lf 17114816747) (lf 9445831974898843418734) (lf 17114816747) (lf 17114816747))) (node (node (lf 12282159239) (lf 810743600639279150) (lf 12282159239) (lf 12282159239)) (node (lf 174826577117230) (lf 116011093688332) (lf 174826577117230) (lf 174826577117230)) (node (lf 16443547845) (lf 9002776801278559600660) (lf 16443547845) (lf 16443547845)) (lf 3506477)) (node (node (lf 8486322024707295297670) (lf 810740302507049000) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455598217) (lf 950362886877184042) (lf 114912455598217) (lf 114912455598217)) (node (lf 8389501005) (lf 8781496945983028166692) (lf 8389501005) (lf 8389501005)) (lf 3416479))) (node (node (node (lf 4630618117) (lf 109964049014856) (lf 4630618117) (lf 4630618117)) (node (lf 131404458745999) (lf 7527091329569755938856) (lf 131404458745999) (lf 131404458745999)) (node (lf 1080978823225868432) (lf 8781451894593591590920) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 136905641205941) (lf 1044938474622779448) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 96217938927759) (lf 918833289694380084) (lf 96217938927759) (lf 96217938927759)) (node (lf 93696104730989123407757334) (lf 954875284074168396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826971) (lf 1044938474622779404) (lf 1826971) (lf 1826971)) (lf 14093889002893577404478)) (node (node (lf 499733) (lf 1116991673835913268) (lf 499733) (lf 499733)) (node (lf 140200551833775) (lf 950350790772703252) (lf 140200551833775) (lf 140200551833775)) (node (lf 9076870068535266164902) (lf 8707718968091217477652) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3547567)) (node (node (lf 57728185999397) (lf 954858789118050350) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893197963) (lf 127557509644344) (lf 13893197963) (lf 13893197963)) (node (lf 140203907735787) (lf 846767993437749286) (lf 140203907735787) (lf 140203907735787)) (lf 107214061895726))) (node (node (node (lf 10134610055) (lf 109964250021960) (lf 10134610055) (lf 10134610055)) (node (lf 16308936883) (lf 7822347321140702724136) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 738671705165299724) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130743) (lf 9445588753031174275132) (lf 16712130743) (lf 16712130743))) (node (node (lf 13959831688) (lf 109960827469896) (lf 13959831688) (lf 13959831688)) (node (lf 1405189058262908968) (lf 1144046259633373296) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 843877) (lf 1153051255569743884) (lf 843877) (lf 843877)) (lf 8658083953)) (node (node (lf 1400995) (lf 131954281480304) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 116009483042852) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608430249) (lf 8781397866791225835556) (lf 128108608430249) (lf 128108608430249)) (lf 3424597)) (node (node (lf 11745452171) (lf 900819991636017206) (lf 11745452171) (lf 11745452171)) (node (lf 990906280989769924) (lf 1153044112770859068) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9372026984762365821102) (lf 801734195918815274) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 13087473788))) (node (node (node (lf 92918464454789) (lf 109961364504648) (lf 92918464454789) (lf 92918464454789)) (node (lf 33538930286629) (lf 927847088032170030) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728711) (lf 1044925280483049484) (lf 1728711) (lf 1728711)) (node (lf 113643749955257345633878072) (lf 8781587032269226901566) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 117110136283269) (lf 112160790478924) (lf 117110136283269) (lf 117110136283269)) (node (lf 16845791403) (lf 950352988990685192) (lf 16845791403) (lf 16845791403)) (node (lf 1990819) (lf 6272631656766815633428) (lf 1990819) (lf 1990819)) (lf 3178761)) (node (node (lf 88859811084653856798556166) (lf 954876380901441614) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512007) (lf 950352991003951142) (lf 13490512007) (lf 13490512007)) (node (lf 7449976939) (lf 8707664933691781955620) (lf 7449976939) (lf 7449976939)) (lf 3342697)) (node (node (lf 892965) (lf 1080973872335814728) (lf 892965) (lf 892965)) (node (lf 131405532717255) (lf 1153051261139943532) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279995991999184976) (lf 9445579735936314867754) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 116561320067156)))) (node (node (node (node (lf 1204363) (lf 105564794544174) (lf 1204363) (lf 1204363)) (node (lf 61026049810471) (lf 136350046060664) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858316945) (lf 9445471630853560107016) (lf 114912858316945) (lf 114912858316945)) (node (lf 16443662515) (lf 9002857882564526833714) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624500363) (lf 139648581107838) (lf 13624500363) (lf 13624500363)) (node (lf 134702322458773) (lf 1080969475899916342) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564270233) (lf 936846584397053964) (lf 14564270233) (lf 14564270233)) (lf 70926889558125)) (node (node (lf 84122707067016) (lf 954858788715397166) (lf 84122707067016) (lf 84122707067016)) (node (lf 17114341567) (lf 129756532932620) (lf 17114341567) (lf 17114341567)) (node (lf 7449944167) (lf 7231925398996240449556) (lf 7449944167) (lf 7449944167)) (lf 3162419)) (node (node (lf 22542605918217) (lf 918826693564137512) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035209) (lf 1062965521945559082) (lf 128107132035209) (lf 128107132035209)) (node (lf 131957302051044) (lf 9002893903664964468772) (lf 131957302051044) (lf 131957302051044)) (lf 3359103))) (node (node (node (lf 11074183301) (lf 113262785462350) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664260750) (lf 954868685393788968) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1990867) (lf 7231970428395444469768) (lf 1990867) (lf 1990867)) (node (lf 1117027414004498612) (lf 1062953972912341048) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 113810124955783) (lf 918834389206007862) (lf 113810124955783) (lf 113810124955783)) (node (lf 1107989974220161190) (lf 1144026468424073292) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056395) (lf 1153024867290284044) (lf 2056395) (lf 2056395)) (lf 140204310388927)) (node (node (lf 87421577519247) (lf 900819991233364022) (lf 87421577519247) (lf 87421577519247)) (node (lf 141300197744829) (lf 1004410478975811604) (lf 141300197744829) (lf 141300197744829)) (node (lf 62129453998121) (lf 8707908119275567382548) (lf 62129453998121) (lf 62129453998121)) (lf 3342661)) (node (node (lf 7046766601) (lf 1144009973467955246) (lf 7046766601) (lf 7046766601)) (node (lf 44535388872717) (lf 134154579509304) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192058031) (lf 1153012772662345766) (lf 132507192058031) (lf 132507192058031)) (lf 107214598766646))) (node (node (node (lf 13356032135) (lf 1144026468625399884) (lf 13356032135) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 9150539916047970631720) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9002984002601856041108) (lf 846758097832804364) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783927) (lf 9445615774628938547260) (lf 17114783927) (lf 17114783927))) (node (node (lf 10403094675) (lf 1117024658647875696) (lf 10403094675) (lf 10403094675)) (node (lf 12819341467) (lf 9150666041026793046100) (lf 12819341467) (lf 12819341467)) (node (lf 1925349) (lf 6567779558648170446862) (lf 1925349) (lf 1925349)) (lf 8658034801)) (node (node (lf 99517145063557) (lf 927851484602286152) (lf 99517145063557) (lf 99517145063557)) (node (lf 125907840344261) (lf 950363985986175012) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108474212521) (lf 765702100364902436) (lf 128108474212521) (lf 128108474212521)) (lf 3318163)) (node (node (lf 352293) (lf 1116992773750194230) (lf 352293) (lf 352293)) (node (lf 1062970472298815684) (lf 1153037515835310142) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 62129856946281) (lf 8707664936990316838954) (lf 62129856946281) (lf 62129856946281)) (lf 107213659291688))) (node (node (node (lf 110511187435657) (lf 131951597060208) (lf 110511187435657) (lf 110511187435657)) (node (lf 64325255864357) (lf 105564794224686) (lf 64325255864357) (lf 64325255864357)) (node (lf 1826967) (lf 846767993437601804) (lf 1826967) (lf 1826967)) (node (lf 141303956283625) (lf 9002947964452679057476) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7822230218758660702340) (lf 136350046290040) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1126004373065121946) (lf 1004406080123928584) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 7315726437) (lf 7674584206371291693076) (lf 7315726437) (lf 7315726437)) (lf 3162383)) (node (node (lf 127005338443943) (lf 1144027565251346510) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486430125394151096454) (lf 950362886608748582) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726091) (lf 846766893926121508) (lf 15906726091) (lf 15906726091)) (lf 3375473)) (node (node (lf 4093943821) (lf 954875281792467020) (lf 4093943821) (lf 4093943821)) (node (lf 8191291231262545068174) (lf 666607512983797768) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303419363561) (lf 9445615764733333897258) (lf 141303419363561) (lf 141303419363561)) (lf 136352529367160))))) (node (node (node (node (node (lf 155655) (lf 810740302842593320) (lf 155655) (lf 155655)) (node (lf 3154468903) (lf 954876381304094798) (lf 3154468903) (lf 3154468903)) (node (lf 44535523156041) (lf 1062924286097981448) (lf 44535523156041) (lf 44535523156041)) (node (lf 141303419347153) (lf 9445795908718429044778) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7379454313395251101828) (lf 95668115996718) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 93091568025196665124454420) (lf 1144019870549000244) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777753) (lf 846770192460890124) (lf 1777753) (lf 1777753)) (node (lf 1153058410315284712) (lf 8781713142954398154832) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10671562903) (lf 819747501359153192) (lf 10671562903) (lf 10671562903)) (node (lf 8389107765) (lf 122606552645644) (lf 8389107765) (lf 8389107765)) (node (lf 15906709733) (lf 9445480644649884631060) (lf 15906709733) (lf 15906709733)) (lf 3522845)) (node (node (lf 127005875364007) (lf 1117024659184746608) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874249) (lf 1044957720237375526) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846250155) (lf 1071946878650089508) (lf 16846250155) (lf 16846250155)) (lf 3424633))) (node (node (node (lf 7158066364012550996100) (lf 819754099167117364) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384971431) (lf 7600842277067709333544) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724066449) (lf 6567806576947399835656) (lf 114912724066449) (lf 114912724066449)) (node (lf 68727597867061) (lf 8781695112063214223410) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1216014783430647818) (lf 92368641425448) (lf 1216014783430647818) (lf 1216014783430647818)) (node (lf 1098981675319459988) (lf 918844288031883336) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1007643) (lf 103358120001548) (lf 1007643) (lf 1007643)) (lf 14020102025499227619388)) (node (node (lf 118757524668552) (lf 819754098428919860) (lf 118757524668552) (lf 118757524668552)) (node (lf 140200686117023) (lf 950349690858405902) (lf 140200686117023) (lf 140200686117023)) (node (lf 15638257863) (lf 9445534687845413175316) (lf 15638257863) (lf 15638257863)) (lf 3522869)) (node (node (lf 31338833174537) (lf 92369580949544) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262142083443769480) (lf 1062965522482430002) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1957999) (lf 9445777891021384646692) (lf 1957999) (lf 1957999)) (lf 3506559))) (node (node (node (lf 1006706695) (lf 12886237308) (lf 1006706695) (lf 1006706695)) (node (lf 167133283991592) (lf 7527172394363048755240) (lf 167133283991592) (lf 167133283991592)) (node (lf 12544182333624451366932) (lf 9445579717244617195528) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023543) (lf 1062977062656868408) (lf 2023543) (lf 2023543))) (node (node (lf 7600842271574581174406) (lf 116561118625876) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 31339772813353) (lf 1144027567935701070) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832795852) (lf 1062963868517138444) (lf 14832795852) (lf 14832795852)) (lf 9408965512754617893054)) (node (node (lf 999903581552427150) (lf 1116992773347541046) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17181450430) (lf 1098994317488193556) (lf 17181450430) (lf 17181450430)) (node (lf 108807751488355205487591464) (lf 6272640672762163413028) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3359055)) (node (node (lf 128104447385737) (lf 927840489888661556) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306155323595) (lf 1062965523153518652) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773452495) (lf 8781505954281794551846) (lf 140203773452495) (lf 140203773452495)) (lf 113262785134670))) (node (node (node (lf 1188989886728839172) (lf 1144050657881211000) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 64325255864371) (lf 1116985074887098408) (lf 64325255864371) (lf 64325255864371)) (node (lf 974919) (lf 1153002877057400844) (lf 974919) (lf 974919)) (node (lf 70926621122617) (lf 8781695117560772362300) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10182981059645083369476) (lf 139647641436284) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12684976283) (lf 1117024657305698416) (lf 12684976283) (lf 12684976283)) (node (lf 1990887) (lf 8707664921597154050062) (lf 1990887) (lf 1990887)) (lf 141304291852528)) (node (node (lf 1026913085091496068) (lf 1144024266716463176) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7822338331541218279556) (lf 1044957720103157796) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9150666052579048063176) (lf 9445498667844487168036) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3490145)) (node (node (lf 2885984269) (lf 113262583857230) (lf 2885984269) (lf 2885984269)) (node (lf 12322920481182758551566) (lf 1099005866588143720) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584211025) (lf 1153014971685601322) (lf 7584211025) (lf 7584211025)) (lf 100066498166838)))) (node (node (node (node (lf 1204357) (lf 1080971124227833896) (lf 1204357) (lf 1204357)) (node (lf 4228243495) (lf 1080980469405581396) (lf 4228243495) (lf 4228243495)) (node (lf 7583965263) (lf 8707529810309797806088) (lf 7583965263) (lf 7583965263)) (node (lf 1085498367919587536) (lf 846774590507515954) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1138699) (lf 109961767157832) (lf 1138699) (lf 1138699)) (node (lf 134702859460787) (lf 9150666023434607001652) (lf 134702859460787) (lf 134702859460787)) (node (lf 729161) (lf 1062942977795899404) (lf 729161) (lf 729161)) (node (lf 1153058410180968664) (lf 9003074085033454960744) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 12282159251) (lf 1116985076766146600) (lf 12282159251) (lf 12282159251)) (node (lf 12886450356) (lf 116010422517772) (lf 12886450356) (lf 12886450356)) (node (lf 16443613413) (lf 7231889370199221420052) (lf 16443613413) (lf 16443613413)) (lf 3309863)) (node (node (lf 8486322024707362447522) (lf 1144050654995529848) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128107132035271) (lf 1153037514224697382) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930637) (lf 7674692301558441803812) (lf 68727060930637) (lf 68727060930637)) (lf 3219847))) (node (node (node (lf 4630585349) (lf 1116992774085738550) (lf 4630585349) (lf 4630585349)) (node (lf 105015105872015) (lf 810740300225347624) (lf 105015105872015) (lf 105015105872015)) (node (lf 941365585509941392) (lf 7674647250169005228040) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 136905641320629) (lf 9003074055346641010738) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 87420906365063) (lf 95667176308782) (lf 87420906365063) (lf 87420906365063)) (node (lf 65424767508531) (lf 1117002671636545608) (lf 65424767508531) (lf 65424767508531)) (node (lf 2056413) (lf 140746078748684) (lf 2056413) (lf 2056413)) (lf 70927023726655)) (node (node (lf 1269907) (lf 927840489486008372) (lf 1269907) (lf 1269907)) (node (lf 12819226783) (lf 950363984509779982) (lf 12819226783) (lf 12819226783)) (node (lf 16040911015) (lf 1098959680723943444) (lf 16040911015) (lf 16040911015)) (lf 3244351)) (node (node (lf 2751766537) (lf 105564794503214) (lf 2751766537) (lf 2751766537)) (node (lf 13893214411) (lf 116011093688376) (lf 13893214411) (lf 13893214411)) (node (lf 69826438324303) (lf 9445831934216913190948) (lf 69826438324303) (lf 69826438324303)) (lf 13087801488))) (node (node (node (lf 10134560903) (lf 918844288233209928) (lf 10134560903) (lf 10134560903)) (node (lf 11289920813158002606098) (lf 7822338313941447966760) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134704738771093) (lf 9445795890026731372552) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712130803) (lf 1153051255569743928) (lf 16712130803) (lf 16712130803))) (node (node (lf 114358941237384) (lf 139650862809214) (lf 114358941237384) (lf 114358941237384)) (node (lf 1405154423445291048) (lf 1144030866470584404) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 729169) (lf 1153049056546455564) (lf 729169) (lf 729169)) (lf 8658083965)) (node (node (lf 417827) (lf 112163072180300) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 1004396186398179364) (lf 1630403) (lf 1630403)) (node (lf 132506789404841) (lf 7674593222366639472676) (lf 132506789404841) (lf 132506789404841)) (lf 3490127)) (node (node (lf 127554691580040) (lf 98966650716212) (lf 127554691580040) (lf 127554691580040)) (node (lf 130306960662733) (lf 1098994320172548156) (lf 130306960662733) (lf 130306960662733)) (node (lf 9372026984762366017742) (lf 9003074048749571244070) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 131954482806896))) (node (node (node (lf 92919001325703) (lf 98966248226868) (lf 92919001325703) (lf 92919001325703)) (node (lf 29140480991253) (lf 7527082325669036064814) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777863) (lf 90163711868940) (lf 1777863) (lf 1777863)) (node (lf 113643749955258445950943288) (lf 9445795918614033694780) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 99516071190661) (lf 100066162573366) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819194011) (lf 1004384089891045384) (lf 12819194011) (lf 12819194011)) (node (lf 1925315) (lf 8781496933888400261134) (lf 1925315) (lf 1925315)) (lf 3285391)) (node (node (lf 30239724216359) (lf 1117004867975446604) (lf 30239724216359) (lf 30239724216359)) (node (lf 5302198343) (lf 1098994318561935396) (lf 5302198343) (lf 5302198343)) (node (lf 9150666052579047833768) (lf 7231925407792333471780) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3211625)) (node (node (lf 7315218445) (lf 12886196348) (lf 7315218445) (lf 7315218445)) (node (lf 131405666967751) (lf 1071986468652433516) (lf 131405666967751) (lf 131405666967751)) (node (lf 8657969257) (lf 8707709972986590625834) (lf 8657969257) (lf 8657969257)) (lf 109964250300488)))) (node (node (node (node (lf 1204359) (lf 819750800632234030) (lf 1204359) (lf 1204359)) (node (lf 7449600047) (lf 1117024659587399792) (lf 7449600047) (lf 7449600047)) (node (lf 12396716465226540220488) (lf 7674584199774221926408) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7852679219) (lf 1098976173398360114) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476787339) (lf 131951999713392) (lf 11476787339) (lf 11476787339)) (node (lf 103915996881045) (lf 9372062981116543303732) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711885013) (lf 97860293378060) (lf 16711885013) (lf 16711885013)) (lf 2089211)) (node (node (lf 6715326495144419672198) (lf 819750799894036526) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953575607) (lf 122608163454988) (lf 12953575607) (lf 12953575607)) (node (lf 16443547813) (lf 9445498659048394145812) (lf 16443547813) (lf 16443547813)) (lf 3178801)) (node (node (lf 1384489) (lf 819747501761806376) (lf 1384489) (lf 1384489)) (node (lf 128107668906181) (lf 1004406082405629994) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057873101) (lf 9002857874867945439268) (lf 132507057873101) (lf 132507057873101)) (lf 3441021))) (node (node (node (lf 10000343173) (lf 109964250579016) (lf 10000343173) (lf 10000343173)) (node (lf 855780147877691534) (lf 9150404808059149271080) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 696403) (lf 846751500763332616) (lf 696403) (lf 696403)) (node (lf 136905641074869) (lf 1062952873400696888) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 113810124972175) (lf 1116991673299042356) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015642742935) (lf 1080976073640771660) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728715) (lf 1062952873400696844) (lf 1728715) (lf 1728715)) (lf 14093889002893308969022)) (node (node (lf 499725) (lf 98966248063028) (lf 499725) (lf 499725)) (node (lf 140200551833759) (lf 950352989795991572) (lf 140200551833759) (lf 140200551833759)) (node (lf 1908841) (lf 9002866873271107174420) (lf 1908841) (lf 1908841)) (lf 3195205)) (node (node (lf 57727112224777) (lf 1080959578684653614) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634004080183119200394) (lf 127558314950712) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507192090799) (lf 936839987327336486) (lf 132507192090799) (lf 132507192090799)) (lf 98966986489908))) (node (node (node (lf 11208351879) (lf 927853686511222860) (lf 11208351879) (lf 11208351879)) (node (lf 133602810945683) (lf 8855364989270316662824) (lf 133602810945683) (lf 133602810945683)) (node (lf 9003002018649834406084) (lf 765693303332175884) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783987) (lf 7674728343549600366652) (lf 17114783987) (lf 17114783987))) (node (node (lf 1204243) (lf 1080976070419546188) (lf 1204243) (lf 1204243)) (node (lf 1405189058262892584) (lf 136352327762040) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 942183) (lf 1153052355081388044) (lf 942183) (lf 942183)) (lf 70926889590897)) (node (node (lf 1466531) (lf 136352327991416) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 122606552809508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136905372803301) (lf 9002758795676143108132) (lf 136905372803301) (lf 136905372803301)) (lf 3490133)) (node (node (lf 15772016811) (lf 918834390145531958) (lf 15772016811) (lf 15772016811)) (node (lf 1062963875027697860) (lf 1044951124778221630) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9372026984762097385646) (lf 7231925411090868355114) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 139648916717694))) (node (node (node (lf 110510650499205) (lf 112160387760204) (lf 110510650499205) (lf 110510650499205)) (node (lf 33538930286613) (lf 954868685796442158) (lf 33538930286613) (lf 33538930286613)) (node (lf 2023635) (lf 1062939679260966924) (lf 2023635) (lf 2023635)) (node (lf 141303956300021) (lf 9003074061943710777406) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 810731505810817156) (lf 113260302106702) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 855787295240175770) (lf 116007603994632) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1597603) (lf 6567779561946705330196) (lf 1597603) (lf 1597603)) (lf 3227913)) (node (node (lf 88859811120682653817520134) (lf 1080977170468044878) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503843527) (lf 950357389050527782) (lf 15503843527) (lf 15503843527)) (node (lf 7449960491) (lf 8781451909986754379812) (lf 7449960491) (lf 7449960491)) (lf 3162479)) (node (node (lf 499725) (lf 1117002669354844232) (lf 499725) (lf 499725)) (node (lf 131405532717199) (lf 1153051261945249900) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192107241) (lf 8707718980185845383210) (lf 132507192107241) (lf 132507192107241)) (lf 131952335372400)))) (node (node (node (node (lf 1335435) (lf 107215270035502) (lf 1335435) (lf 1335435)) (node (lf 34637770711055) (lf 1144050655398183032) (lf 34637770711055) (lf 34637770711055)) (node (lf 132505178595529) (lf 747672308692598792) (lf 132505178595529) (lf 132505178595529)) (node (lf 16846315699) (lf 8707718984583891894322) (lf 16846315699) (lf 16846315699))) (node (node (lf 909820593553129611) (lf 783718703803252776) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 846776247694688404) (lf 1116998272918945846) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16711884953) (lf 1044932977064558604) (lf 16711884953) (lf 16711884953)) (lf 70926889558077)) (node (node (lf 972861642219094152) (lf 1080959578282000430) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115691372719) (lf 130856849883148) (lf 106115691372719) (lf 106115691372719)) (node (lf 7047274535) (lf 7674647256766074994708) (lf 7047274535) (lf 7047274535)) (lf 3195187)) (node (node (lf 57727112241189) (lf 927833892818894888) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769540) (lf 1098994318964588586) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080994218402152652) (lf 9002947946860493013028) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3383707))) (node (node (node (lf 13221666949) (lf 116561320345684) (lf 13221666949) (lf 13221666949)) (node (lf 385065) (lf 1080969474960392232) (lf 385065) (lf 385065)) (node (lf 1728659) (lf 7674692286165279014920) (lf 1728659) (lf 1728659)) (node (lf 1117027414004367540) (lf 1062957271447273528) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 113811198828687) (lf 1116992772810670134) (lf 113811198828687) (lf 113811198828687)) (node (lf 1107989974220161174) (lf 954876383585796174) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1663131) (lf 936853181466918924) (lf 1663131) (lf 1663131)) (lf 9445881521099734106334)) (node (node (lf 105014032031887) (lf 918834389742878774) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953567420) (lf 1004417076045676564) (lf 12953567420) (lf 12953567420)) (node (lf 66527500509225) (lf 8781695095570539806740) (lf 66527500509225) (lf 66527500509225)) (lf 3424585)) (node (node (lf 57728185999369) (lf 819754098831573044) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162573) (lf 140752454680632) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203907735759) (lf 7010609516003201613862) (lf 140203907735759) (lf 140203907735759)) (lf 12886237336))) (node (node (node (lf 1122313) (lf 1117024662070427760) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 9371900844932887904296) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 882786895388639244) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 8560226102284798001212) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 131951060025456) (lf 12013707411) (lf 12013707411)) (node (lf 16845889725) (lf 1080980467123880020) (lf 16845889725) (lf 16845889725)) (node (lf 1990885) (lf 6936714440123032567822) (lf 1990885) (lf 1990885)) (lf 141304358969585)) (node (node (lf 125906229469349) (lf 954873082366558280) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377215173) (lf 950367284521107492) (lf 125908377215173) (lf 125908377215173)) (node (lf 136905372803273) (lf 6936741473815424745508) (lf 136905372803273) (lf 136905372803273)) (lf 3375457)) (node (node (lf 499755) (lf 100066162343990) (lf 499755) (lf 499755)) (node (lf 1695823) (lf 1153044112905076798) (lf 1695823) (lf 1695823)) (node (lf 7584211053) (lf 9002812842170206535722) (lf 7584211053) (lf 7584211053)) (lf 95668451655726))) (node (node (node (lf 110512261177481) (lf 136349643571320) (lf 110512261177481) (lf 110512261177481)) (node (lf 64325255864341) (lf 1144019870146347054) (lf 64325255864341) (lf 64325255864341)) (node (lf 2023623) (lf 1044926379994693644) (lf 2023623) (lf 2023623)) (node (lf 141303956283609) (lf 9003074065242245660740) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 954862087049461892) (lf 10604445820) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1126003272882405530) (lf 1044951121154342920) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 7852597349) (lf 8707601874500905631764) (lf 7852597349) (lf 7852597349)) (lf 3260687)) (node (node (lf 100616656707719) (lf 1080980469002928212) (lf 100616656707719) (lf 100616656707719)) (node (lf 1646665) (lf 1004406082137194534) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 882795691481956388) (lf 15906726059) (lf 15906726059)) (lf 3457393)) (node (node (lf 7315169293) (lf 1080976071359070284) (lf 7315169293) (lf 7315169293)) (node (lf 8781650092566125297806) (lf 738665108095467528) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192074449) (lf 8707800044979138199594) (lf 132507192074449) (lf 132507192074449)) (lf 10940039292))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 819747502097350696) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228243499) (lf 1117005967889727566) (lf 4228243499) (lf 4228243499)) (node (lf 5436465229) (lf 6936615357632695353352) (lf 5436465229) (lf 5436465229)) (node (lf 141303419314385) (lf 9003083058147849257002) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7379454317793297612932) (lf 98966650880052) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 93091568025198314593222676) (lf 918833288352202804) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 729173) (lf 855777391849848844) (lf 729173) (lf 729173)) (node (lf 1153058410315284696) (lf 9003074071839315427408) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10268893319) (lf 105564391800872) (lf 10268893319) (lf 10268893319)) (node (lf 8389107765) (lf 116009617113100) (lf 8389107765) (lf 8389107765)) (node (lf 16443580645) (lf 6567806583544469602324) (lf 16443580645) (lf 16443580645)) (lf 3162407)) (node (node (lf 127005338427527) (lf 131951596896368) (lf 127005338427527) (lf 127005338427527)) (node (lf 99135754527527676485877768) (lf 1062965521677123622) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15772246187) (lf 1098968476816965668) (lf 15772246187) (lf 15772246187)) (lf 3449251))) (node (node (node (lf 1089541) (lf 105565331415094) (lf 1089541) (lf 1089541)) (node (lf 105015105904783) (lf 8855220874082240544808) (lf 105015105904783) (lf 105015105904783)) (node (lf 132505178579089) (lf 6936741458422261956616) (lf 132505178579089) (lf 132505178579089)) (node (lf 66528305913909) (lf 9003056040948131495986) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 87420906365067) (lf 1144006673993547816) (lf 87420906365067) (lf 87420906365067)) (node (lf 1499191) (lf 927851487286640712) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 114354578456588) (lf 1827037) (lf 1827037)) (lf 14020102025499227553852)) (node (node (lf 10671579283) (lf 105565197107252) (lf 10671579283) (lf 10671579283)) (node (lf 12819292335) (lf 950350790370050062) (lf 12819292335) (lf 12819292335)) (node (lf 15638257831) (lf 846758097833099284) (lf 15638257831) (lf 15638257831)) (lf 3424567)) (node (node (lf 57728185999399) (lf 1144006674933071912) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262142083443753096) (lf 1062972119552196658) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 69826572574799) (lf 9003074047650059616292) (lf 69826572574799) (lf 69826572574799)) (lf 13087473808))) (node (node (node (lf 2617319431) (lf 13087801468) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 7822320299542938452008) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623764) (lf 9002893888271801679880) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523817079) (lf 1071984262045827128) (lf 8523817079) (lf 8523817079))) (node (node (lf 7600842271574514024582) (lf 131954281414768) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 66524279136309) (lf 1080980471687282772) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827023) (lf 1098992666072973324) (lf 1827023) (lf 1827023)) (lf 2105473)) (node (node (lf 8191210140077751713934) (lf 100065759690806) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17181450428) (lf 950350791846445092) (lf 17181450428) (lf 17181450428)) (node (lf 108807751488355205353373736) (lf 6567788577942053109796) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3408207)) (node (node (lf 92919873962120) (lf 954862087652933684) (lf 92919873962120) (lf 92919873962120)) (node (lf 130305886871749) (lf 1062972120223285308) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773452463) (lf 9445588740936546369574) (lf 140203773452463) (lf 140203773452463)) (lf 116559172534356))) (node (node (node (lf 84122371432583) (lf 139651063988348) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538661834789) (lf 9372062974519473537064) (lf 33538661834789) (lf 33538661834789)) (node (lf 12618104419557378146326) (lf 747687700647411724) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 66528306077753) (lf 9445777904215524180028) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 99516071190675) (lf 92369581178920) (lf 99516071190675) (lf 99516071190675)) (node (lf 16845873323) (lf 9372063014101892137072) (lf 16845873323) (lf 16845873323)) (node (lf 1892547) (lf 7231970431693979353102) (lf 1892547) (lf 1892547)) (lf 141304291852480)) (node (node (lf 8412526037914533249156) (lf 927853683625541708) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412634141899923931268) (lf 1062965521542905892) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9150666052579048063144) (lf 801730897383931940) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3514795)) (node (node (lf 7315218469) (lf 116561118740564) (lf 7315218469) (lf 7315218469)) (node (lf 12322920481182758518798) (lf 1153049062116687976) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7584194665) (lf 7231970447087142141994) (lf 7584194665) (lf 7584194665)) (lf 107214598815798)))) (node (node (node (node (lf 1335429) (lf 1116985077504344104) (lf 1335429) (lf 1335429)) (node (lf 3154436111) (lf 1117009266424610900) (lf 3154436111) (lf 3154436111)) (node (lf 5436448841) (lf 6125057697579801018376) (lf 5436448841) (lf 5436448841)) (node (lf 1153054011731837136) (lf 936846584397103154) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1006739467) (lf 112160790413388) (lf 1006739467) (lf 1006739467)) (node (lf 99517816152213) (lf 1080962874937835572) (lf 99517816152213) (lf 99517816152213)) (node (lf 991321) (lf 1071950177184858124) (lf 991321) (lf 991321)) (node (lf 8523849851) (lf 9445795942803289505896) (lf 8523849851) (lf 8523849851))) (node (node (lf 10671546503) (lf 92369178296360) (lf 10671546503) (lf 10671546503)) (node (lf 1564735) (lf 14160429068) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 8560054943508725055508) (lf 15906676933) (lf 15906676933)) (lf 3326247)) (node (node (lf 8486285992611741450374) (lf 139648178307196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128106595147913) (lf 950357389318963242) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389533805) (lf 8560136017098110894116) (lf 8389533805) (lf 8389533805)) (lf 3375485))) (node (node (node (lf 1409392645) (lf 100066497888310) (lf 1409392645) (lf 1409392645)) (node (lf 131404458746023) (lf 9371756729744811786280) (lf 131404458746023) (lf 131404458746023)) (node (lf 1080978823360118928) (lf 8560090965708674318344) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 134706483601589) (lf 9445795913116475555890) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 96216999387271) (lf 1144009972528431150) (lf 96216999387271) (lf 96216999387271)) (node (lf 34638441930791) (lf 109964048695368) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810587) (lf 882808885621522444) (lf 1810587) (lf 1810587)) (lf 14093889002893577470062)) (node (node (lf 1269899) (lf 954862087250280500) (lf 1269899) (lf 1269899)) (node (lf 17114325167) (lf 1062965520066510862) (lf 17114325167) (lf 17114325167)) (node (lf 16577781927) (lf 1153002877057695764) (lf 16577781927) (lf 16577781927)) (lf 3277119)) (node (node (lf 7046766629) (lf 900815593589506094) (lf 7046766629) (lf 7046766629)) (node (lf 15772262603) (lf 116011227922488) (lf 15772262603) (lf 15772262603)) (node (lf 69826438094895) (lf 6936741474914936373286) (lf 69826438094895) (lf 69826438094895)) (lf 10940039320))) (node (node (node (lf 11208302727) (lf 927851487487967304) (lf 11208302727) (lf 11208302727)) (node (lf 12282405043) (lf 918826691282436136) (lf 12282405043) (lf 12282405043)) (node (lf 121510330671253) (lf 846754799297871884) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114800375) (lf 1153055653616320568) (lf 17114800375) (lf 17114800375))) (node (node (lf 13959831694) (lf 918844284810657864) (lf 13959831694) (lf 13959831694)) (node (lf 11511308765289750364200) (lf 1117024661869101168) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1056849) (lf 1071986461069115404) (lf 1056849) (lf 1056849)) (lf 70927023808625)) (node (node (lf 1351843) (lf 113262583808078) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 950357388916310052) (lf 1663171) (lf 1663171)) (node (lf 136904835915977) (lf 8560036937906308562980) (lf 136904835915977) (lf 136904835915977)) (lf 3211601)) (node (node (lf 127554691563656) (lf 1144013272002838580) (lf 127554691563656) (lf 127554691563656)) (node (lf 130306960629957) (lf 1099000917242314812) (lf 130306960629957) (lf 130306960629957)) (node (lf 9372026984762366017710) (lf 9445795906519405789222) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 136352529318008))) (node (node (node (lf 110511187370119) (lf 100065759854646) (lf 110511187370119) (lf 110511187370119)) (node (lf 64324987412517) (lf 864791195690647598) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023641) (lf 846766893925957644) (lf 2023641) (lf 2023641)) (node (lf 113643749955258445950812216) (lf 9445804925813288452156) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 117108257235077) (lf 12886196376) (lf 117108257235077) (lf 117108257235077)) (node (lf 16845889707) (lf 950349690455752712) (lf 16845889707) (lf 16845889707)) (node (lf 1925283) (lf 9445579720543152078862) (lf 1925283) (lf 1925283)) (lf 3293443)) (node (node (lf 88858040197222780681601030) (lf 112160387596364) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893181639) (lf 1153037514090479652) (lf 13893181639) (lf 13893181639)) (node (lf 9150666052578913616040) (lf 7674647265562168016932) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3228009)) (node (node (lf 499749) (lf 139650862923902) (lf 499749) (lf 499749)) (node (lf 114912858267791) (lf 1099008065611399276) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584161873) (lf 8781496949281563050026) (lf 7584161873) (lf 7584161873)) (lf 112163273556044)))) (node (node (node (node (lf 1335431) (lf 819750794189783086) (lf 1335431) (lf 1335431)) (node (lf 7449468943) (lf 131951999549552) (lf 7449468943) (lf 7449468943)) (node (lf 114912858317001) (lf 8560027915313891016712) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577896691) (lf 1153019369732112434) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624270987) (lf 136350046224504) (lf 13624270987) (lf 13624270987)) (node (lf 134702859460773) (lf 1144013269855338548) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564368537) (lf 846774590507466764) (lf 14564368537) (lf 14564368537)) (lf 2056435)) (node (node (lf 84122774184073) (lf 105564794454062) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575599) (lf 116011630624780) (lf 12953575599) (lf 12953575599)) (node (lf 15369543845) (lf 801722101290909716) (lf 15369543845) (lf 15369543845)) (lf 3244337)) (node (node (lf 2751782949) (lf 105564391850024) (lf 2751782949) (lf 2751782949)) (node (lf 128106595131529) (lf 950367284923760682) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057823949) (lf 9445579732637779984420) (lf 132507057823949) (lf 132507057823949)) (lf 3473789))) (node (node (node (lf 11074084997) (lf 112163273834572) (lf 11074084997) (lf 11074084997)) (node (lf 1071961176664260774) (lf 900825489865244712) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1745107) (lf 1044909887320424456) (lf 1745107) (lf 1745107)) (node (lf 134705544077493) (lf 1098981670956531768) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 113811198713999) (lf 98965711192116) (lf 113811198713999) (lf 113811198713999)) (node (lf 135802505322663) (lf 1117004870659801164) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056403) (lf 1071960072789655564) (lf 2056403) (lf 2056403)) (lf 141304358887615)) (node (node (lf 4093812749) (lf 1144013271600185396) (lf 4093812749) (lf 4093812749)) (node (lf 140200551768223) (lf 116008409301012) (lf 140200551768223) (lf 140200551768223)) (node (lf 66528037642313) (lf 8707745989688981749780) (lf 66528037642313) (lf 66528037642313)) (lf 3260741)) (node (node (lf 3825541129) (lf 1116988375703683118) (lf 3825541129) (lf 3825541129)) (node (lf 1679437) (lf 129756532932664) (lf 1679437) (lf 1679437)) (node (lf 140203907735783) (lf 1044926379994841126) (lf 140203907735783) (lf 140203907735783)) (lf 107214464548916))) (node (node (node (lf 13355835527) (lf 1080976073842098252) (lf 13355835527) (lf 13355835527)) (node (lf 12282388627) (lf 9371873823335123632168) (lf 12282388627) (lf 12282388627)) (node (lf 8117540287063797563540) (lf 801722100888010764) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880247) (lf 8560172059089269456956) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422724115) (lf 1117004867438575692) (lf 3422724115) (lf 3422724115)) (node (lf 12819341491) (lf 1144050657679884408) (lf 12819341491) (lf 12819341491)) (node (lf 106994141370981130044981282) (lf 1153055653616320524) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8658067577)) (node (node (lf 1351717) (lf 12886147196) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 950362886474530852) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132506789388457) (lf 9445480653445977653284) (lf 132506789388457) (lf 132506789388457)) (lf 3539285)) (node (node (lf 15771984011) (lf 954863187164561462) (lf 15771984011) (lf 15771984011)) (node (lf 1062970472298815690) (lf 1062965523287736382) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 9372022478413690945710) (lf 7674647268860702900266) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 139651064201342))) (node (node (node (lf 92919001325701) (lf 113259899387982) (lf 92919001325701) (lf 92919001325701)) (node (lf 64325524332597) (lf 1080969475363045422) (lf 64325524332597) (lf 64325524332597)) (node (lf 1728663) (lf 1098968476816801804) (lf 1728663) (lf 1728663)) (node (lf 136905775554793) (lf 9003083069142965534782) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 954846693886673028) (lf 116558836990036) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1126004373065187498) (lf 122604673761288) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8929278100447367282850) (lf 738671706507608084) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293449)) (node (node (lf 100617059377319) (lf 1117005967487074382) (lf 100617059377319) (lf 100617059377319)) (node (lf 13893165191) (lf 116009617260582) (lf 13893165191) (lf 13893165191)) (node (lf 16040960235) (lf 9002812838871671652388) (lf 16040960235) (lf 16040960235)) (lf 3285391)) (node (node (lf 892989) (lf 109961766993992) (lf 892989) (lf 892989)) (node (lf 131405532684431) (lf 1153055659186454644) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419363565) (lf 9002866885365735079978) (lf 141303419363565) (lf 141303419363565)) (lf 131954482856048)))) (node (node (node (node (lf 1597579) (lf 900827139535339566) (lf 1597579) (lf 1597579)) (node (lf 61026049777679) (lf 139648580960380) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858284177) (lf 6936723444023752441864) (lf 114912858284177) (lf 114912858284177)) (node (lf 9224480056519836713138) (lf 8707746006181656166450) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 630797) (lf 105564391735336) (lf 630797) (lf 630797)) (node (lf 1098981675319574692) (lf 1144019870683217974) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1117012018828214424) (lf 1062947375842476044) (lf 1117012018828214424) (lf 1117012018828214424)) (lf 70926889492541)) (node (node (lf 118757524684948) (lf 1116988375301029934) (lf 118757524684948) (lf 118757524684948)) (node (lf 140200686117047) (lf 134154579509260) (lf 140200686117047) (lf 140200686117047)) (node (lf 7449927719) (lf 8560090972305744085012) (lf 7449927719) (lf 7449927719)) (lf 3277107)) (node (node (lf 3825541159) (lf 954855490583167016) (lf 3825541159) (lf 3825541159)) (node (lf 7969930299079227113608) (lf 116010422566962) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 131957302051020) (lf 9445669804630327558180) (lf 131957302051020) (lf 131957302051020)) (lf 3408255))) (node (node (node (lf 13221798021) (lf 131954281570416) (lf 13221798021) (lf 13221798021)) (node (lf 925743) (lf 1116998271979421736) (lf 925743) (lf 925743)) (node (lf 1744981) (lf 8560136001704948105224) (lf 1744981) (lf 1744981)) (node (lf 9150688575524852891828) (lf 1044949469739221048) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 6420178585566483398790) (lf 109964048859208) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1107986125593821334) (lf 1080977173152399438) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056347) (lf 1062953972912341004) (lf 2056347) (lf 2056347)) (lf 9445881521099733975230)) (node (node (lf 999886538786652302) (lf 927841588997636150) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140750441922748) (lf 1044957719029415956) (lf 140750441922748) (lf 140750441922748)) (node (lf 108807751488355205487820872) (lf 8781713109969049321492) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3375437)) (node (node (lf 92919941079177) (lf 105565197156404) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551661581) (lf 950363987596787772) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203907735727) (lf 8560136018197622521894) (lf 140203907735727) (lf 140203907735727)) (lf 13087801496))) (node (node (node (lf 1188972292462395396) (lf 131954482577520) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 33538930286643) (lf 9150666016837537234984) (lf 33538930286643) (lf 33538930286643)) (node (lf 729159) (lf 1044916484389896204) (lf 729159) (lf 729159)) (node (lf 9372063017957968363702) (lf 8707800054874742849596) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 7748434236364146507923) (lf 1144046256412147824) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685041835) (lf 9372026969911710318676) (lf 12685041835) (lf 12685041835)) (node (lf 1876163) (lf 8707601871202370748430) (lf 1876163) (lf 1876163)) (lf 141304358969537)) (node (node (lf 125906229436549) (lf 1080973871933161544) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111478853765) (lf 950373881590972452) (lf 117111478853765) (lf 117111478853765)) (node (lf 136905372803241) (lf 7010528450110397169700) (lf 136905372803241) (lf 136905372803241)) (lf 3408225)) (node (node (lf 352269) (lf 1144014371514466358) (lf 352269) (lf 352269)) (node (lf 61028331806735) (lf 1062965523690389572) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856913489) (lf 846770192461004842) (lf 62129856913489) (lf 62129856913489)) (lf 107214061944878))) (node (node (node (lf 110512261243017) (lf 10201727100) (lf 110512261243017) (lf 110512261243017)) (node (lf 33538661720085) (lf 7527091336166825705524) (lf 33538661720085) (lf 33538661720085)) (node (lf 1630359) (lf 1062940778772611084) (lf 1630359) (lf 1630359)) (node (lf 136905641238745) (lf 8707908152260916215888) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 954862087250813060) (lf 139648581173374) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1126004372394033306) (lf 1062965519663857672) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 7047258181) (lf 9002749779680795328532) (lf 7047258181) (lf 7047258181)) (lf 3293455)) (node (node (lf 127005875314855) (lf 1117009266021957716) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874309) (lf 950363986120392742) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846282987) (lf 936838887815708708) (lf 16846282987) (lf 16846282987)) (lf 3482023)) (node (node (lf 7315365901) (lf 1117004868378099788) (lf 7315365901) (lf 7315365901)) (node (lf 8781650092566125265038) (lf 801715503818178568) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419363537) (lf 9003056036550084984874) (lf 141303419363537) (lf 141303419363537)) (lf 13087522940))))) (node (node (node (node (node (lf 1106053) (lf 107215269986344) (lf 1106053) (lf 1106053)) (node (lf 3154468879) (lf 113260301877326) (lf 3154468879) (lf 3154468879)) (node (lf 62127843434573) (lf 6272559592575707807752) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445818464107210014928) (lf 9445804915917683802154) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7379454317793767399558) (lf 100066162507830) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 103915996995749) (lf 8855364995867386429492) (lf 103915996995749) (lf 103915996995749)) (node (lf 5973385289) (lf 882798990016725004) (lf 5973385289) (lf 5973385289)) (node (lf 1121531563521933528) (lf 9445804936808404729936) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12282175639) (lf 954855490180513832) (lf 12282175639) (lf 12282175639)) (node (lf 1024061) (lf 116009885581324) (lf 1024061) (lf 1024061)) (node (lf 15638241477) (lf 765693304271880212) (lf 15638241477) (lf 15638241477)) (lf 3211559)) (node (node (lf 127005875298439) (lf 1144046256949018736) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595147973) (lf 1062972118746890278) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224444023324234301610) (lf 1153011673150717988) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506553))) (node (node (node (lf 872488965) (lf 107215270101046) (lf 872488965) (lf 872488965)) (node (lf 131404458746027) (lf 9371729708147047514152) (lf 131404458746027) (lf 131404458746027)) (node (lf 132505178546321) (lf 7674611221371986198536) (lf 132505178546321) (lf 132505178546321)) (node (lf 68727329169461) (lf 9445777898717966041138) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 96216999387275) (lf 105564794388526) (lf 96216999387275) (lf 96216999387275)) (node (lf 34638441930803) (lf 954873085050912840) (lf 34638441930803) (lf 34638441930803)) (node (lf 1810643) (lf 129749620293644) (lf 1810643) (lf 1810643)) (lf 14020102025498824900668)) (node (node (lf 10671579275) (lf 900818891721736244) (lf 10671579275) (lf 10671579275)) (node (lf 12819292319) (lf 116008006647822) (lf 12819292319) (lf 12819292319)) (node (lf 16577847527) (lf 936830091722686484) (lf 16577847527) (lf 16577847527)) (lf 3178809)) (node (node (lf 57727112241161) (lf 810743601041932334) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 1098994319501459506) (lf 1663051) (lf 1663051)) (node (lf 69826572574767) (lf 9445795905419894161444) (lf 69826572574767) (lf 69826572574767)) (lf 13087522960))) (node (node (node (lf 2617368583) (lf 139650862964862) (lf 2617368583) (lf 2617368583)) (node (lf 11289920813158069854242) (lf 8855337967672552390696) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 134705007239381) (lf 8707800026287440527368) (lf 134705007239381) (lf 134705007239381)) (node (lf 8121147447) (lf 1071986461069115448) (lf 8121147447) (lf 8121147447))) (node (node (lf 114908697059465) (lf 136352327925880) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524279136297) (lf 1117009268706312276) (lf 66524279136297) (lf 66524279136297)) (node (lf 2089183) (lf 1153035862406725644) (lf 2089183) (lf 2089183)) (lf 70927023841401)) (node (node (lf 319523) (lf 1144014371111813174) (lf 319523) (lf 319523)) (node (lf 565315) (lf 1004393987374891044) (lf 565315) (lf 565315)) (node (lf 136905372803303) (lf 747687701855387684) (lf 136905372803303) (lf 136905372803303)) (lf 3440975)) (node (node (lf 127554691580068) (lf 1080962877219536948) (lf 127554691580068) (lf 127554691580068)) (node (lf 121510062301381) (lf 1071972722408276028) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407143362735) (lf 8560226090190170095654) (lf 131407143362735) (lf 131407143362735)) (lf 116561320018004))) (node (node (node (lf 92918464454791) (lf 10604445840) (lf 92918464454791) (lf 92918464454791)) (node (lf 33538661834773) (lf 1144006672785571880) (lf 33538661834773) (lf 33538661834773)) (node (lf 1777875) (lf 765702099425329164) (lf 1777875) (lf 1777875)) (node (lf 70926621024313) (lf 8781713131959281877052) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 117108257235091) (lf 95668116062254) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819259563) (lf 1144046255204171888) (lf 12819259563) (lf 12819259563)) (node (lf 1892515) (lf 8560136005003482988558) (lf 1892515) (lf 1892515)) (lf 141304291786944)) (node (node (lf 1026919682161262724) (lf 954875281389813836) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670170696942895236) (lf 1062972118612672548) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8855486620552901755048) (lf 6936777502612443775012) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3309923)) (node (node (lf 4093992973) (lf 131954281529456) (lf 4093992973) (lf 4093992973)) (node (lf 131405666967755) (lf 1153049062921994344) (lf 131405666967755) (lf 131405666967755)) (node (lf 8657969261) (lf 7674692304856976687146) (lf 8657969261) (lf 8657969261)) (lf 12886237342)))) (node (node (node (node (lf 1597573) (lf 92369916493864) (lf 1597573) (lf 1597573)) (node (lf 7449468967) (lf 116558836760660) (lf 7449468967) (lf 7449468967)) (node (lf 7583965261) (lf 6567779555349635563528) (lf 7583965261) (lf 7583965261)) (node (lf 1153054011731804368) (lf 1044932977064607794) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 2885804043) (lf 113260302041166) (lf 2885804043) (lf 2885804043)) (node (lf 134702322573477) (lf 9372026952319524274228) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120901705) (lf 1098971775351734284) (lf 8120901705) (lf 8120901705)) (node (lf 17114816755) (lf 9445831973799331790956) (lf 17114816755) (lf 17114816755))) (node (node (lf 12282224791) (lf 1144006674530418728) (lf 12282224791) (lf 12282224791)) (node (lf 69823216672815) (lf 14965735436) (lf 69823216672815) (lf 69823216672815)) (node (lf 15906676901) (lf 8707628896098669903892) (lf 15906676901) (lf 15906676901)) (lf 3457325)) (node (node (lf 8486322021408760414342) (lf 783718704742776872) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107132035269) (lf 116009885696042) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584194637) (lf 8707709969688055742500) (lf 7584194637) (lf 7584194637)) (lf 3391869))) (node (node (node (lf 2483134469) (lf 1144014371850010678) (lf 2483134469) (lf 2483134469)) (node (lf 131403384938639) (lf 864791195287994408) (lf 131403384938639) (lf 131403384938639)) (node (lf 1080978823360086160) (lf 8707664918298619166728) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 136905641205973) (lf 9445831941913494585394) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 113809185431687) (lf 105565197041716) (lf 113809185431687) (lf 113809185431687)) (node (lf 34638307680295) (lf 1144024269400817736) (lf 34638307680295) (lf 34638307680295)) (node (lf 2056415) (lf 936852081955274764) (lf 2056415) (lf 2056415)) (lf 14093889002893577470014)) (node (node (lf 172045) (lf 1080962876816883764) (lf 172045) (lf 172045)) (node (lf 17114325151) (lf 950349691261059092) (lf 17114325151) (lf 17114325151)) (node (lf 15503777959) (lf 8707709960891962720276) (lf 15503777959) (lf 15503777959)) (lf 3350935)) (node (node (lf 31338833158153) (lf 927837191353778222) (lf 31338833158153) (lf 31338833158153)) (node (lf 13758980235) (lf 122609505796152) (lf 13758980235) (lf 13758980235)) (node (lf 110621361578709332567834670) (lf 8707664934791293583398) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 13087522968))) (node (node (node (lf 13355786375) (lf 1080973874818842696) (lf 13355786375) (lf 13355786375)) (node (lf 12148170899) (lf 9371864816135868874792) (lf 12148170899) (lf 12148170899)) (node (lf 134705007206549) (lf 1062927584632881164) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130791) (lf 7674701321951836094524) (lf 16712130791) (lf 16712130791))) (node (node (lf 114358941237384) (lf 1080973871396290632) (lf 114358941237384) (lf 114358941237384)) (node (lf 1405189058262908980) (lf 131954281250928) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 193522637144144) (lf 1099008059235991564) (lf 193522637144144) (lf 193522637144144)) (lf 8658083961)) (node (node (lf 1368227) (lf 116561118691412) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 1004400584444756004) (lf 1613893) (lf 1613893)) (node (lf 136904835915945) (lf 8707610890496253411364) (lf 136904835915945) (lf 136904835915945)) (lf 3391829)) (node (node (lf 1400875) (lf 105565331374134) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 1153037515701092412) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855513644349823500462) (lf 9445804913718660546598) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 10939990140))) (node (node (node (lf 84122371432581) (lf 12886147216) (lf 84122371432581) (lf 84122371432581)) (node (lf 64324987412501) (lf 9150404811357684154414) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777815) (lf 855774093314916364) (lf 1777815) (lf 1777815)) (node (lf 113643749955258445145505848) (lf 9445831947411052724284) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 117110136316053) (lf 109961767223368) (lf 117110136316053) (lf 117110136316053)) (node (lf 12013887643) (lf 1004392885984198664) (lf 12013887643) (lf 12013887643)) (node (lf 1990851) (lf 6125057704176870785044) (lf 1990851) (lf 1990851)) (lf 3514795)) (node (node (lf 88859811120685952419553314) (lf 1144026465739718732) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15503794375) (lf 1153044111160246308) (lf 15503794375) (lf 15503794375)) (node (lf 1925227) (lf 8560090981101837107236) (lf 1925227) (lf 1925227)) (lf 3309929)) (node (node (lf 303117) (lf 954873082769211464) (lf 303117) (lf 303117)) (node (lf 131405666967695) (lf 1099008066416705644) (lf 131405666967695) (lf 131405666967695)) (node (lf 8657969233) (lf 9002857878166480322602) (lf 8657969233) (lf 8657969233)) (lf 113262785183822)))) (node (node (node (node (lf 1597575) (lf 878301994572759086) (lf 1597575) (lf 1597575)) (node (lf 25841409253391) (lf 1144046257351671920) (lf 25841409253391) (lf 25841409253391)) (node (lf 132505178595533) (lf 8707601867903835865096) (lf 132505178595533) (lf 132505178595533)) (node (lf 16846332147) (lf 8707709977384637136946) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476885643) (lf 10604380284) (lf 11476885643) (lf 11476885643)) (node (lf 134702859460757) (lf 954868686333313078) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711885001) (lf 882803388063301644) (lf 16711885001) (lf 16711885001)) (lf 2056427)) (node (node (lf 119307280490633) (lf 927837190951125038) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953575583) (lf 127557509644300) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 6936777493816350752788) (lf 1892455) (lf 1892455)) (lf 3309873)) (node (node (lf 31338833174565) (lf 900812295054622760) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668971721) (lf 1044951123436044330) (lf 128107668971721) (lf 128107668971721)) (node (lf 1080994218402152652) (lf 8707718976887310499876) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3506557))) (node (node (node (lf 13221568645) (lf 113262583898190) (lf 13221568645) (lf 13221568645)) (node (lf 1071952929991475342) (lf 927847087629516840) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1728707) (lf 1152996279987929096) (lf 1728707) (lf 1728707)) (node (lf 1117027414004498644) (lf 1153024867290284088) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 113810124955787) (lf 105565331259446) (lf 113810124955787) (lf 113810124955787)) (node (lf 855784546461073558) (lf 112163071950924) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728667) (lf 1098981670956531724) (lf 1728667) (lf 1728667)) (lf 140204578824383)) (node (node (lf 1279055281267048460) (lf 105565331324982) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 9371810785588483047582) (lf 950362885400789012) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 66528037642281) (lf 9002947938064399990804) (lf 66528037642281) (lf 66528037642281)) (lf 3293509)) (node (node (lf 7046897705) (lf 95668115832878) (lf 7046897705) (lf 7046897705)) (node (lf 59928820162629) (lf 129757338239032) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192058063) (lf 1062940778772758566) (lf 132507192058063) (lf 132507192058063)) (lf 100066498117686))) (node (node (node (lf 11208417415) (lf 112163273277516) (lf 11208417415) (lf 11208417415)) (node (lf 16308953267) (lf 8855392010868080934952) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834406036) (lf 81367618715660) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783975) (lf 8707746011679214305340) (lf 17114783975) (lf 17114783975))) (node (node (lf 10134659219) (lf 1117009265485086804) (lf 10134659219) (lf 10134659219)) (node (lf 12819341483) (lf 139650862661756) (lf 12819341483) (lf 12819341483)) (node (lf 1892581) (lf 8707529813608332689422) (lf 1892581) (lf 1892581)) (lf 8658067569)) (node (node (lf 3557105701) (lf 139650862874750) (lf 3557105701) (lf 3557105701)) (node (lf 117111747322053) (lf 1004406082002976804) (lf 117111747322053) (lf 117111747322053)) (node (lf 136904835899561) (lf 6567806592340562624548) (lf 136904835899561) (lf 136904835899561)) (lf 3424599)) (node (node (lf 1053937981793255562) (lf 1080963976731164726) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1062970472097464516) (lf 1098994320306765886) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1974385) (lf 8560090984400371990570) (lf 1974385) (lf 1974385)) (lf 92369916772392))) (node (node (node (lf 92919001391241) (lf 116558434271316) (lf 92919001391241) (lf 92919001391241)) (node (lf 31339638464533) (lf 1116998272382074926) (lf 31339638464533) (lf 31339638464533)) (node (lf 2023647) (lf 1153011673150554124) (lf 2023647) (lf 2023647)) (node (lf 141303956300009) (lf 9445804926912800079934) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 954862087250813074) (lf 131951999778928) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1126004373065187482) (lf 950362884595482632) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1876069) (lf 6936714443421567451156) (lf 1876069) (lf 1876069)) (lf 3326217)) (node (node (lf 96218610196615) (lf 113259899224142) (lf 96218610196615) (lf 96218610196615)) (node (lf 15503777927) (lf 122606687027238) (lf 15503777927) (lf 15503777927)) (node (lf 16846266603) (lf 9445534696641506197540) (lf 16846266603) (lf 16846266603)) (lf 3342703)) (node (node (lf 892941) (lf 1144024267119116360) (lf 892941) (lf 892941)) (node (lf 8781650092566125297862) (lf 1153055659991761012) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192107217) (lf 8707746001783609655338) (lf 132507192107217) (lf 132507192107217)) (lf 136350381883512)))) (node (node (node (node (lf 1335443) (lf 918841538044854318) (lf 1335443) (lf 1335443)) (node (lf 105015105904807) (lf 6715398561528040243240) (lf 105015105904807) (lf 105015105904807)) (node (lf 132505178595473) (lf 8560036922513145774088) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007157) (lf 9002947954557074407474) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 918826692624613416) (lf 1171471) (lf 1171471)) (node (lf 1098981675319574676) (lf 918834387863830582) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1007699) (lf 1098976173398310924) (lf 1007699) (lf 1007699)) (lf 68727329366077)) (node (node (lf 972861642219094152) (lf 95667713179694) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115691307167) (lf 140751649374220) (lf 106115691307167) (lf 106115691307167)) (node (lf 16040927463) (lf 8707664924895688933396) (lf 16040927463) (lf 16040927463)) (lf 3391797)) (node (node (lf 2751782921) (lf 1080956280149770280) (lf 2751782921) (lf 2751782921)) (node (lf 8560226109437932765320) (lf 950362887414054962) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307833233612) (lf 8707908128071660404772) (lf 130307833233612) (lf 130307833233612)) (lf 3441023))) (node (node (node (lf 882795696851320965) (lf 131954483134576) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 7583686697) (lf 105564391571496) (lf 7583686697) (lf 7583686697)) (node (lf 64327135043605) (lf 8707709954294892953608) (lf 64327135043605) (lf 64327135043605)) (node (lf 1103514964915290292) (lf 1062963868517138488) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7600842263877932630150) (lf 112163072114764) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1107989974220062870) (lf 1117005970171428942) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9224371956932425629850) (lf 1062957271447273484) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445881521099197104318)) (node (node (lf 999903581552459926) (lf 954863186761908278) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441922748) (lf 1062965520469164052) (lf 140750441922748) (lf 140750441922748)) (node (lf 108807751488355205487820840) (lf 9003074038853966594068) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3391821)) (node (node (lf 128104447402149) (lf 900818892124389428) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249124497688531386380) (lf 950367286131720252) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132507191861423) (lf 8707709970787567370278) (lf 132507191861423) (lf 132507191861423)) (lf 109964250251336))) (node (node (node (lf 9740205152082650513412) (lf 1144046259834699888) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339638579237) (lf 1080956277868068904) (lf 31339638579237) (lf 31339638579237)) (node (lf 974937) (lf 1062930883167813644) (lf 974937) (lf 974937)) (node (lf 2039929) (lf 9445669817824467091516) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 136349106536568) (lf 1220629) (lf 1220629)) (node (lf 12685041819) (lf 1117009264142909524) (lf 12685041819) (lf 12685041819)) (node (lf 1876131) (lf 6936723447322287325198) (lf 1876131) (lf 1876131)) (lf 141304358904001)) (node (node (lf 810740302977712260) (lf 1117002668952191048) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 125908377247941) (lf 1004417077119418404) (lf 125908377247941) (lf 125908377247941)) (node (lf 132506789159081) (lf 8707628904894762926116) (lf 132506789159081) (lf 132506789159081)) (lf 3440993)) (node (node (lf 892971) (lf 109964048973896) (lf 892971) (lf 892971)) (node (lf 12322920481182758551622) (lf 1098994320709419076) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584211049) (lf 1062942977796014122) (lf 7584211049) (lf 7584211049)) (lf 98966986539060))) (node (node (node (lf 6198790635083801870468) (lf 139648178454654) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 64325524299813) (lf 819754096549871668) (lf 64325524299813) (lf 64325524299813)) (node (lf 2023575) (lf 801734195516096524) (lf 2023575) (lf 2023575)) (node (lf 141303956185305) (lf 8781695128555888640080) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1237015) (lf 783718704340123688) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 116008409006092) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 9445471637450629873684) (lf 7047258149) (lf 7047258149)) (lf 3178773)) (node (node (lf 127004935774343) (lf 116558434107476) (lf 127004935774343) (lf 127004935774343)) (node (lf 44535120437257) (lf 950367284655325222) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 1044925280483213348) (lf 16040943819) (lf 16040943819)) (lf 3252619)) (node (node (lf 11068532865973654683660) (lf 112160790249548) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 8781650092016033906830) (lf 846751500762972168) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419347177) (lf 8781713122063677227050) (lf 141303419347177) (lf 141303419347177)) (lf 139648916766846))))))
set_option maxRecDepth 524288 in
private def p28497 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aa434686e70d46156c30f86869f932ffc63c81a719613f1e34286890c523c7a7e2c11d0242039c7bf4f4389923d0a7e1c38d09013f061a78fbf8b120f62796c6271e593ef603c876582063a9a3a0c7650e813cb621983051e593eee3a987969f7314242b34fb7820e047a796c6a301c23cb27dac64d0d0a1a243158f1e9f67029405580229f63109c03c811b1f5f11f41d14f99858e191c3364f758c8a1b1c34683050c463e64351478f8f0219a23a7c6450d8e1a3424486210cda1e043c8874f0f1e3dd27b4c0ef1f191e6e0a68f688e771e1439d47038e621c0a3ccc79b0f321aba7d6c6510d113eae16386470cdd3c2e26483331e15110e2198442870b0dac1c24fa7829a0a72376c29d1f4e0a7a002c0050eb21bb27d0c3291f413ea628184f49e1b131c7864fa78072058a79ec47d02351d4e3b287528e871e6c3a1477982a23cf2230cf390ef10ac6230845f05613e96219848901c218942224453886a114a788c4351e211dee3be877a9f4711bc23f86849f43093478c4f15865e131c78a4f9f89923c5274cc4c91d313e7608184c9027a048408e80a501ca3dfa7cdc41b1d41115e21a84569f3319b415cc2b90f1d3e5e7c0866c81d303c407480229f2b1324087812902893e4e1d584be9f2316f437442b98f221e0215bc2b708fe0ae27c7c6df067d3e360838f8b892a04727c4c4ab095a0bda7c3c4330c421112786c3291e193e161948f349f0701e47534f818a861e027bfc06f00ca008a7bec6250cd93cae2648f2a8b8317047bdc6530cae13d27bcc7a10e931df43a44f7789123dd621986210d4604c42224f7382063d927b8c4c9065e3a6222bc0ef08ad3dbe2458411099d3a8e0598ea29edb10e425f43fd883e0ff27b5c6510d093da628481609ecb13247b243d388661214267844308020d3c1e94f6788ee11fc7b2c3171d313d8e05a8ea28e4b1e143924f618c9e192c27a4f5f898e0c8c35e84bd027d3d76348868f09e93d6e21c868f0c393d662638693065e1b0a7abc4350982115a7aac43508ad114e1ab84529ea7140c2cc4763886a114a044c7650ec5021e043800701113c7e2a98f1e9ea317042e284f49e9f18ac31884f49e9b09341794f4b849a0bda7a4c5b10b6a13d27a3c49b02393d1624d8f1c9e87049c052813c9e83125c2ad86889e4f3c9c3a74f3f820a008a79ec57b03ad3cee3ad8f398f361e6279bc651021e3cd612682ba9e6704a42648e9905ee042408782588583060c1604f318e961a8a797c7910f1d3cb63c9875108893c8e24d8f228ea31e143a84f2b864e043c74c4f298f1e3c9e3c8879c9e4b1a4c32684c70dba0c6435e4f2382060472790c51f0d751d2e3a5878e9e3f1934263854709ea1a442d886ba9e3b041c08e4f1b886a18bc2be84f48f0f1d8c3b287869e33041c32c82ba9e2f1a343514f1582063a62789c4930d093c46260835708a91c1602f87050f121bc2297c52f0a5a1202787c5810b993c363498f0b8cb21af2345c14f0a5e1a2a600cc09182607bc6004f098a061592763c5030b35309e6048c131d8e309c16e81ed18753c062928f009e0f142c2cf4f05892e1202781c49b023d3aee29585811d760642780c05303213bfe28886389dfb01442404efb8ca23be624b85610d0d1cde3ac87369def0dbc1d14ef58a4213d21b8c37100453bce24884809de314142b34eef8076114407d468b80b2063a2bfc03b0afd1a0e341846d0d151db638a877f0ed93bb62ba85989dd704b409580229dd30c742e64ee78442014c0eb84e103213b9609582f6988f143c2cc4c09988e302461d81f318013b8e2ef853e981330246004ecf9d9e090a604cee1025e3022770c14d00720a4c0b346eb879a0f1425f4355868e167c280843f076a1bac1aa47198f121c6276fc4b907a93b7633f867709010da61a483689db7016424047358a3e159a380c51f0ac91bae06a87350dd61c040714ed980a6063276bc7890e093b560a6803d0a2a0592623cc010a1e07dc6234ed3869601541fa852906f13b462bb8579097d3b3e38287890e25061e27a8023030e13d4011865b1d9b044415f4ecb829a144c30c816700160962764c6790c713b1e0ee8c009d8b001c004818d09c2075a38ec6eb0e393b0e1a4803d0a2a0d92760c349007a14541b34ebf8af6166a75ec7070e371e2c38d4003829606941548002874b12540904003874a000c1244ebb8022075a1ecc3d909520f4a2d0c3af07a916760a6803d0a2a058a0a4c59d09b21682061c149008e085c0b840c18182004406148d79166235c31388de9d73011428d81709d6f072c0e285090ac53ad604c84be8adb14ac2ba85d48ad715b426b856a9d431314750439384463aca1c3c393070e1202759c5810b9d160e2c181d69d6317b42f48e429d5f0bec756c6970d2a13d2755c12700450e9628d8172873f0e94235839e8aff0d24228851106d115f62bf857d097d3aa624c811e9d4f126409045458eba150e3c8874e89a3151426885428e971e443ae46ef8dde1d2a752c0ef023d3a8e262836d075610541fc4ea186da0ff274fc6930d7d174e19589148ba3174c27085d08e9b126c09041238b0a12fa08cc12308de046217ac7330f161d32179c2f5097a0bca74ec109024a051274dc22f03213a66094813e9d2f11ec236807d07413a5627684d90072059a749c0db04b1) (ReplayFast.packedGroup 6 0x1af2885c31702520bda884c1290281441e237847d074144161ba80af07f1440e0f88d5ca1cf01ec8734109824a042409f51018d96262a87fc591057143f621380d08cdb04247b242b98cda0ae435350fb8a82017c87cc6f50edd1e2e213878aa1ef1a4c7b386bca1eb0fbc21650f387520f8a30dc61b04b13fbe0868feea1e302c40a050ef863e02c40a150ed86461af2875c0bb028143a62c886a4a1cf157c213839ea1c7438c0ec81ef03da320a871d0e318ce07cc6ad50e583b207c40f68deaa1c707740ed8c6ca1c307640f78c8ea1bf035c08950dd8072436e2898166a1b300ec1b450d7816a033a86ac64912853cee35983979e76133a1c5c39707161202291c5230a42120207ec0fd099d434e287816697ef02cc09e4bf397e61a7c5fb4fbb9f763c5a45ac6251169434633690cf8f0e133a866c6450c8e251a865c2f70b060bca864c00903ad431e24486211f2d4316312862312fd106e1b6841b0745430e03e81071d4d43062de86c0a17f0c4c184824d1f111e662de86be81fb1e643ad40f781fa002c07b50bda05a0f9285dc4970ab60e6a85cc525032142de21280caa16b095c126863e8103002404050b386360cf2858c09300451dde0498776a15f024c2c150ad8d1a3cb2843c3130612421a855c561086142a62c0822303ad429e2bd8c46a10f1944843824d0d0e0adc14f829d007214240df8162a14b105c1fd50a38a2618da850c319213f16f4615509d869e0f4284dc6e11e81426618a833ca12f16ec1fb50958642172436050938a3e3d72848c47f0289423e0ba8ecd056e0954011508d8a3e141427a508b9eba1aea844c09303ad421e237846d06263cd2842c175038d420e28590818aea13d283fc1750395135626a873706a5170e32c85c320ed41f6126907b8d260bda83cc22f0b9d41de18e8f5d0d7941d62868364824f049c05b813ca0e70de424050719f0219a2837c4e30c7141b61d783d6a0d7185c31c5069820a020a833c2c50cd9419634986c2a0c711ec1d1506186da0fda82fc107024141767a18784a0b712841df505984523aca82bc07d0231415603581051e05414e03c8118a0a3192c30e504f89363f34824504d89760f52825c36b1f89412624d90478aba1a227f8c485081a0d447f85045815e008a821c55d0d0511160298444a08314ec7d5503f8db619343444c0986fa14cc1c08c08a07b01dc08c503b8c9a1aea81cc077024140de12b861c9e7b11ac79e50358c923faa819c55709e940c628a8368a05f11fc090502d8e921d82815c103024140a62998668a04f0db421650258aea166a811c47b07fd4086199813e9f2f3e5c219501f9f761a8280ecea50399406e23f813ea03305f432d8530a02f0124040500f8da61a34322900ea02b0cbc809c6930d79404634686aca01f1694356500d88f61a22805c3ad09e9402625086aca00f074417c500586ba0e72801c68d0c8a1ab2800c01901e51bbe377879687e715f41f983b29fff0db41fc4ffd875e0f42604cc0903993fee01b83629ff3142c2cc4ff7875a12fa3c5c07b01a10446088878a9feb15142204ff380f6125c2b08fd49ef30f947bc86b09fe3110c2a1875d099d3fbe08480229fdb19147f5c68d0d5d3ec6094813c984f3ec41d04c13984e097c609464187560fda31dc64109b618ea7f4c3a907c13f9e36a8621099e3f962a284329fc7196435e4fe182ea0afa766c17b1d993f7e01e851502cd3f161d483de9f6b093415b4fb188f61a1a7d6c3ab07f13c7e2d3830f0d653c6e0ba82b69dcf0f0c25f4ec58ac20e7a75dc15b02b20da275cc6510d0d3a96019803708a93a6e02784808f230d7c3b1478b8216008a1aac26306a91e263148f1a8f0b12547e2478389363ed23bfc4991f611df636d8f1e87fb13141fe477782a23b9a3bac1511d751dce0d38eb88ee305447624731892a3a920b6c14702d911160a78e9a8497052c125424982960922123c14b048d05c60a3817082df051c0b74353868e0d4a219c4330889110621984408e471cc439146f38efe1bca394c77f0e511cce3c587328e1f1df438744658f0a11923b3c7850f051c863c287208e7f1e4439f471f8f221c7a397c72f0eed1d6639787708e731cbc39c46fd8eb21bf237ac7590de91cb63ba872c8eaf1e243b946f98f121be226ac76709a911963ab846482e7051c0b94ec98a0a3b22229c4910982114a790c4c71e413c0624d8fac9db3053c7804ecb829e3b6274fc28f1d950e4e29583928b0705442c14c2b898e3a7a0b3c14d02cd05960a6816486cf0d241b3461d8872187206ec43b01b905860a6816082c705340b1415f829a057a0c7c14f031d06460a78190831b053c0c6418b829e062a0c4c14f0311116e21a845a88ab10d422a4459886a11621d9c34d07650d8e1a4836286cb0d241b243f9898a0fe21bcc34b06f1075e0a881d687f713141fd43f7898a0fda1ffc4c507fd1b0e26386c28d77131c35d46bf898e1afa609cc091825309e6138c2a84b3054c12c4e9382a63a4a7eec1070e99050e2648142827b132409e413f899204fa35ec4c70d791b0626386c09f2b0c9c7ca4f5b8ca63d6a74ec4c91d393f6e080811a9fb3125c2ad8686828b13240a24fd786de12027eac36d083a0e8a7e9c3ab07a93f460588fcf82520cac0a0c4c902813c8632b8f209f9b11fc08e4fcb8d8a)) (q (ReplayFast.packedGroup 6 0x33f28fac5cd07fd47ce21391e6a3e30c5419d51ef86920d2c24c83a0a3db441c75351eb8aba072a8f4c2eb097d3d7e0ec81f11bbd339632c8f5e90a733941038de4909b214c202840d1099214e42984091095479e1a4834b00f212641ce51e5883e476a8f1c8410d9e21228f0cca703be32028edc34d0696425a85dc349069642ea430c6d109ea1b6443091daa3bf124c22a51dd893610dc1a586511ebf041c24048618da21b5c362886110ca19343fe87d102063d7a8edc84110921ef426384370c9a0d2c24d848102061fa28ecc31d1e31475e15b817b02fa3bac75682f6876302a41d883f8a3a71b6c81d501f890a133a3b0d01f086507ae0f58760a38705d419282bea37311441b351b5865a404a819c54f20653f9e2468fe69a2b024c2c08d14a33f1b141a24be7862a1de234cc69916ad16ce2dc85b309e92ece1e48ec28d331a648dc91d317651a6623c84690d32470c0b1469988ee11a428785130a12467c3428699147e46d45f351c38072470a8eac007001203128e9c47908d240e28d8d1b114cd47465718ae58d962b923b9c4c50992223a0a3c1470ee5473e026807ea39b13840eb51cb83ee2eda8e4c52503152d5e5ab8b1303da2c0a5abc1ef03e62d5a5f3cbbb036e2f9a8e3c509038647128cfc477098e11a48cf51c5806a058a8dec1c123791d5e3ab8768976713244444af995f206ac5ab4b838a56063a5bbcb8316ee06845d94b83833a06dc5c151c3823a46e28e0c525031d46fe0268049046d46e626488eca32327941a889de96a746448dc4b4796a62d1c0d48b7696a706740ca8b52a37b14948ddc04d031d46e626489eaa36f0c4c19d51b5898e2b5c3678ad2a36714ac0c551af80a606228d0c2510c39464636b91909e970a3c17b4bf3896212bc7a54b7b8d9629ea57acb57032a2dea577c525234129565b18af516c6064c5a9819d036a2d1c52a8aee95eb064c0ca81a903562ddc52a8af497df01340c64bcd809a062252ac04d0d3b14940c646998d3a2f345e8869917891a765f9869d0d362fba513c4c5098e46bc52a8a26a3631b2c3678a6294ab131426391af0b5229528d7c5a70b4a288a8d6c4c5098e298451285ad14a52f260998bc8a357010c02e51a9934a0c3c4c94a658d9629928d3c30d0675469633c8636a347122c55351a1831a005c27a518d808a46328cfc6870dc94676295818ca3370ab40b75199808a05ca8cbc049018946562ef85190a81464e029822b01890876023821d231946462638ad1231f1b2c567518d8a3a05c28c5c5fd0ba11c5634486850a8e3d3a379c6f30e2946263ac870c9ceb14ac7654e0580a603125b1cb63176606b45a94df589361a225b1c1a9036e2d8a102c2051cea08246fa4205840a084c7025187892e126c0425185812608840eb518380b2014c1fc50798aea14ac2fb83ef20f10d967618365006e07328c0c3911d85345611481d684fb1ce437b426784ce345413e8d6484cf099c1328cf4a1e30c7c878517f8b5a1ac28bec36b08120f82706c5a908160f8a693c6450d9a1ab268dc61904b133e667c8d271afa09ac7064cf999f2346c13b8d6c99f3097c1308cf8a2f745ec13b82611ae145ee6c0826b1c2116de2db837307ed45e626083ab082e16541af83ce9fdb1b1c7f65177872a141c01b8366984f125c613517588fa0e3408d51738a06142c340517189161024267516f81b20244011516d8916133a8b5c94908a6252a8b4c053225d459e20585a522ca1ab422f8463099e40b41ef51658f421e8c3a4808907be11742675163892a01bc076811a9c7f122c20880fc9c7b155c3434d5b806e141c1ca836498e338fc2f28e3c982b15ec287859a920724c4161890a8ef70b2416289028ec31d846bf8d4d034630523b0c761032e06bc60f4761986a06646da41f98ef61d820f5c1ad034206e460641e783ce36340f78cb083cf07cc0f68c7083cb16ec215861083c7078c0f38c8303ca31b20f3c1eb1ab5078e6598d8f03c637aa0f0c1e103ce07e46af41e19916078463951618012006407a515f800e004c07a515d8be63c228adc03522b3143c0b151579946199c65c51558446062a8a9c51302c1454604e88b89ab707ec6ad514f83ba324a8a6cd6103be36928a5cc7503ee36928a4cc7703ee369a867d0cf0cdd389e03a8e2580d6008a690cd2103be07646b84d57803203ea690cdd903e2355a140c2811a4235d413d8cf29a4309e413b8d208503384c68a82811ac9383e7078e151c5e19947134e0fa29238943318e0ea293199c3308e12a28f07740ec8c68a28b31fc0f78d56a1ab143c0b044458a561112866c6a9219a43528a1c879081e21ca8a0c03b00452a4e54886cb152544fe35f86c10cae3d7220dc55f083544f61918fb2a277103c26751398c3e114a89bc03908b544d64e48647137544ce01c803d08a944c627284eb0b9d44be0c886570a561b0a896c07101a12a162c6858f150944ae248841aa253152c2dc860ea24f172461550afa15e0bda892c6192247142c31c511d8ec644747aa51218982116a88fcf550ec6036c88ec03b01e5446e25584ad05f1446638982429e2312447884fb382123eca88bc50303913ece7d98eab8212050c0a0810d1d5539de2d68e76a22b3dec3605113814e02b4011511180e2019c011510f9eba170635e85c10d7d443634983190dbe) (ReplayFast.packedGroup 6 0x45e621a84c50756105c2db91789f2713147c9532186c2115298fc179038d4c762a083530ed71ccc3b550618756105483052af865a17028bcd179255d3db627a8ead1ed94c6e32c831d0d81425e1d58417212d4c6620b8640a62f107c84b531586da0ff2989c12d097d3e063128fa51f0219aa8dcc41123714c4688980c8a0e341c42194aa588162a92987c37309014c3681684cea00f3bac80380229f5714dc7d5530b8202039408d42c1864a0b02779cef30d794c261b0845a954710442078aa2a373102455e43698a1a0da2817c03b23711cbe236902e8e1b1cbc38653078072057a911c0e5244500fe24c80ed007d0f8606480d1013e10041f0518d833e4632982c15302a20bca981c09f019d0ff605a85bf07f94c0626283ab22f216dc75684bf25ff441477552fd8f3a150c7978f76a5f70b247ba52f9858a0ae297bc1071f054bd611a92f384724bc6029818ea5df3f6c01152ed8a1a142c3b152eb8c46419a94ac47b08da157c94a4fad88323eb2974c4e10b314b9e03b80d0a13b02243a984cf0882100484e52c785924b1a7c3c40d154d3c9e7f68f271f0d4b9618e8342a55716349558f6ea5c702248b852e18b1207dc8f052df86c20f4296ec30320954b6e211835707a13aee03d855f1d76439a77ec0551df94b663cb80891edd41060378118891f123c82052d7884a0342911c12b24454b5603a92d381d60462968c42507b10d7e31a835f08b54b3e316861c9f833f0435352cd875610641ea52aba5561d72825c58d0d4d00fe1ae8ea5226600fa201c40320954a9e7a892a6a59705d432c8331057d4b2606f8f8ca58f14ec33552c586ae0e7a958c7930ece4ac2961c49524394b0627a8593075a074c2c350d1891a434295fc5bd254d0fae1f584809dff115477f8f54a57b109c3084fe9880a3fa295dc5f520c94ae62dd92b4a5630b2495852b780fa106a95ac659065241927bec36d083a3df2959c07d1d514ac629b866a876716141d952af9d5a12fa956ce53077a32ba84fc32d213d4a3e5e581f517d92a269478a8915190dc61a58370a5573cbc353522b82ea48aa954c50d0a060e6a953c65906621b0a952c65906624302951c58f077d4a8632c86baa53f157c305529d83b2365294dc5030ac54a6631086a2a52f195c3614005800a1c2a1bbc3770a613a8620e8ea0a52b01ec1d1506f81a20fbc0644d2589ae41ba133c2671af2382c1358d24a52713742778638a523441c08d528f9512189456d528d83220dcc29583fea5171394277865d24494a2626e84e50ac54a1e0e28ed9039947d6272834b09d60d348fa4f9789123e5a942c21f038d4a0e02480bca5030c8486050fd80f243f2818c03d206149fe2fb86baa4fb00e40b250d7883a435a93dc03921a549e628181cca4ef0c4c12c52759b0249ce0f78ca6a4e306240c580570a5d49be033817b038949b61a2833b06321b8a935c34506760c743714f8789123e1a934c935058a251a933c50f02c94996236846f0575498e26c84e90c714976346925c9fc70c747f1526189b213a431b4e479c86177c723517ba2f634a467d825f1a3d497e32c86c0a4bb48147f6525b8c3248da92cc3a9080a16b492bd1650d65495620284cea1431b7c850504581524112929c6df06853b5676a839ea4a3144c0b2524f82ae0a12926cdf103da358a87fc62321fd0fce262836d07e5492e18c8c2aa4930dbc29852478dbe3c32922c30d1fd907960f286089f1f0c747c752438632404a920c6df06320cf291fc3230dc5409e1d09027073d48f634680fca477143486c523986da0ec2833c64720cd3fd620683511fea133a91bc5130c7148d61fd83ff06da10c275ac4c70d263ad417c4a898c42188c5445233829a0a6a467c40d119d48c649782c5128148be236846f238548b6311858b0d4d48ae1928fb4a453152c2aa8f5ca44f377c3328e00a44b0d2c21b84809fb712540738fda9d773aec0e65223849e487a910c46708ea046a8a6d14d03e207647004dfd9d16077c6fe4df783ee07746fb521f820203727e6c46d1f99482662f81f118a147be0a9814f05793e4603c920923dd3df61d1839d0a0e0da2338c32d236a3e44832406389123df2030c0ef20790006030800100c519ae335845f0ce1487608390389fc30cc432c81071fc1486e3f187e5004548663fd87fd004546b6082806d0235459e1958e989fff02d420e8ffe95df053c5774eb18da2459a638ceb118e11e0e36d8782944f289c8d64f1f8c923c7a8bac46b22e943de19790f6a42f12344be507d865241f28dcc5112371457628f915ca2ab14ac8aa5021821e40823bac2230ee9437614c90dca42b09447ad51d78c8a1aba7c2c24d02b605648eb4ef38cae194c7ae8f490d7d0fce21a8ef287bf10241b583de812b12fc04a83f2871319647c2404f809e0e241bc5213820604847a18f7ea4230ea48be520f908a1b5442051ff86920d2c27284dd092247fa906c6e1068936966d2920d04ea09fc6c0520d9c6639a413c8d8ea41738cc1318e689b4b39246d282711cd1482627284dd0ad247cc2b2520780ee159a902c79d1e5e1a82901c79d24033cbc78b51ff87360e7403d8564a3fb0c341a151fb8c9a1b746fa51e78846479a8fcc34909de137424a84550ec603bc31c51f7822a120273fc07d23dd39f673e85db1cfd33f61408d2b04be))) (q (q (ReplayFast.packedGroup 6 0x46260b891890a7d4a5e0c591b3252d503e2608357079d181e9f286068c4b18947cb48e18d962382a06c6cb1195502e328849b1e021a142829372a81301f47535407820203947a35347a68e1b5436c8acea80b07340e5815902ee401aa01c42d08a610ba9fdc25f1c5549869fd9260a803054c0a882fca7ff040c09e53fda7f62722930d26113954fee9fd8a190c4e28329fdc6230c4a283a930c621138933962638ce49e6f041474d4ae389ae4ba246bd2611ff1148e46b852310ed2a263108623138922d65448ae31516189c56c45238c4222d2031c64500c514861938f36870f1484291838706ce124c2b54f058ace15943288f048ec3121c3b053f9835e068c6a453f784fe35929fac26904c9382e705826304f2359a705cd7904da382a9f9c3131d253b56213855b1daa07aa1fac3f501814fc63a18f391f8a118c35653ef8da219149d753ed8ca20aea99ec1070575230e183933c91230c248db433f86120cfa43bc8c310ee3dcc44853eb9e8a3f7401980faa16b194418981070576126c7b58f010a0a42d29f4c4d70a4a18fc3434dc586360d0a5eccbd924e237129d6c5ad075245948bf50219e1612f48104ff79fee13d29c4d3ad27113cd63288f34a7cf01640c653e58efa1a3c8e953e3a74e1d6a036c10500da3a9a9f0c59509e94f7e281868289ab1a3436486ac868f0d1c26a53dd862a075a9edc64d0d814f6611085251d954eee2838366a68b4d1436c93baa7af1494345818f00ae12029e4c39527914f5653c86d514ed4f4e008800901054f4636a86cf131907a636786d511c501fe008800900fd07860f181e103fa07a463340e381aa038a124c61304914f3e004816289a70aa426953cd897a05129e5c5bb1ef6422a9e4c5070ad10dc624c8371004601b41ce50eb863e43aa9e0d3c112154f1e06f9378a78326847b98a3ca0d3031c092813c81570414055813c807f01e424c84c106ae3c44211803f073a039c7fe83709a5b047483481189a47348c13b826b1c29348e696825f1a45409e9e0902708614f1662183811cb14f0e1b783a085230a4474953c1892e10c29dfc5050cea18e29dec013003202fa9ddc6cf15a1298e075911294bb297436c86d514bd297652e86d714c54ee650d86cb14314ede36a93b68fcb05340a781c48cdf1ff43f087e50ff20b1433746f38de60002867c48d219d434636a86230c8e4342337c48d0daa133c3af87670cde19ac3119134a76f188c86853b58db228529d9c1cd038e01340c85199865e04a48098c2b08fe34540a244d39dae1c648cc84d3049109f627e8381000209f41a953b18646494a9d6d3ad027d4ebe24685351ede1e1c33453ad82420474024803322dd4eae01a81658a1205929ccd03d00ee3b840e25369887610d407d4a958d9e1b5454a4be397ca2ec43318be2a4fb130c25f5169a2d204628cdd03d00ee45a677081cca25f0a6493e509180861cce013805e828f13f40a383530e661c1a7c2d39926d138d604a90909c3344bc8b4810d0289115e24a845682f70c4c70c824d05e60adc14d829d02fa05ec07486350c5a075427a4e1986263e12709c19d233509961328d751c3209c4709426584ca364c12f8e3484cb09741328d84a75338cc1548e16a74f1d0c79c938ea74b00440c653a389361a129d0c63f23be18e29cfc047041a05c29cec04d037a02129cdcd7f0342351a67accf504de36129ccc1f103da07bc6595369a73207d49b4539998e607cc6c753978a5e41ca9cac435087218fa9c9c1031f614e4632c86c2a71f0f941f1846320114e362818568a71716fc99153898206050a6e1c30f02d6370a9c3c6930d754e161c083529f3b3e740929212a707193436d9048a70316140eb50898af64222851d0a3053d4dfe41291ef820e19448f752a79eba4a9a9becac90d962b2a9bdcaad0d962aba86fc05121bd1e4631784930f211e661908798a6f31214219532782564c9a94ac427252940de32a9036a35b12648d6508f864a423a1aac03106a93e160a68f849c7f1b4471f50778cb241da799d3051e654a0632686dd25014dde30783c90c114dd614793738c3218fa806c46b20194dc646586d111894dbe30285ff07b115362a6836f07352b96572898ca6db0cb4832536b8a2618fa9b1d36322e14da60fb8c6ca6cf193c34453658c4e4b729b1d2010eb94d86010800f01f128de2d28a36a6bf14249aec03902cd4d6e0bc81caa6b3153434453578af616629aac2d5057d4d4e285863ea6a31a5434b90331d5a193c343534f869a0d241eb534d8d1a1a929a5c43b087209629a4c1d101354d1e56986d715994d1656a86d11599463e8c78ad70dae2b428c7c6d1231d4d0e3658954a6832b543658ad2a373236436b88de951f46e454a86d7151d46e636886cb15192ba657289870dae2632572c6d10d962612554caa90dae2b92554cae30da22ba2552caa523722aa2552c41115494cfe20c80ca8f331b7c3cc533d8b1a1a927e5cf41092e3f2a99dc4931ead4ce688980caa66f24941628936a66b11f415f5333881e416a91cc41d24714a4624c9290a57f1a4c95f43bf8b220efa851d0a305354cc62d183dea6534ca445e532f8a6a17c2996c3d707b20eac217532b8812230293fc60324fd4ca620888c4a64f095490f53258b761ba2919c15324654c8e05a841907560fea852c3ab2149) (ReplayFast.packedGroup 6 0x19a430f862119fa1fc2231c0ff0cbe1ba437183190f861fd420584eb0db21234267875f0ece139426e87a708c6173c232810711221d147c88d5d1fc24a4c111928924c220242cc8dfc88cb1fd436c848d0cbe003c010801d09ba005c90d8fab0fb201dc936830922d214cc33744638632003c010801d002e4ad4832921b08da11fc7d590390fb1100e29985371cfe1f621c2c79d1e5e230a07fc7cd0f4a100c07f94951fa244c207fc7cd070a1e9420187c10f8603fc36286a928c6524207fc40507521ee440b864924ae19242d287b908c61efc245836b080a133c07e875b0ebe127c3a1921108ca027c07f939302860cac3d847bf903a3fec3e5946b0f7d20763d8882123e6207240bc4631e563f4440b47b9861a118c7e88f9f0f61118e20285ad1d621a34231925920120c341878851092e48947cf87b888c7101422f8463099e40b47e247c18f8621547958fd1105244c440f88590b5a0c3c32488570d661e843d187490112133c22e83e50f82027c9c948578d96215a42ac7c308162134a35885488070e143e684030f861fb43fa87e91e4a200442787fc88071e941c287cd0f8639c42019165100216b43ee89d70fd14fc637091fd86260d0a3eac1150191100e8b2946b0fda1fac40084030e861d6c3ea91709ce351ac3e185a30fda1fac20187430eb639c48b851658c9a1b6c9c34eb1875245949f886ad0eb6117c26747a58f561e9c7b987a4909f0ea43468eb0870b1f341c287a7070a007400b884f0f491cee324873aa3cf193436d91b493af1b84a3447d18b4a1924356473b8b4a275a1c2c7d1293247f43e187af06920d3424d91e723ba3f7490e87eb094a016c3ec848b081245c41e8875f084a1cec3fa8539070947f6a4b94990fa21f0c0078021003a005c400921b0c921fa43fe868d293a1fd4370946b0fd6122c20491fd01f952762d284d50f4602247b787af23ce1faaa4dc4c123bd525e3e89496a9331f44738ce71292f3c943f44e7190021f5636587fc8fa31f0c27584e51fa244c42ea8e7129223dcc3e886cb0fa939c67958e71104e3dcc3dc4e719fa239c4a4ac8491ee61f52a49c309067539c6738881b21773dcc3d84e718c920c3c2d690091ce2479c7b988329ce31ef43df83172176108c73851318c9a523c8988f58a92321143658848a91f193436d90148f9b1fe44208f730f99213e9c98ffb017d202e12c82fc9013202429a853b10152026427853710113e4624c921d1f21523689d902d0805439605893fe9feb13048fc4d5d886e0d2c24a8ce48f1f1a8c797878e99eb0ccc785810f27990a062428ff484d709ac140826304da33d20f0d0e503c132166428d5d03ba31ba9fbc26529164fdc705548b84ca09d47055485801e008400e80170fd648642049484a913003c010801d002e486aa43cfa31e8d521636580fca177100420590bb0f9551ae21390ba907318cc67e47c38f8620e23f7c49508a91f0e3f78f730f8533f624a946a84d70a0467e826104d636129d5c1c32755489632884c9021e4892a41c07301a132160f781d9190952062bd91848b532b0c2d48a7aa8ff4d0436a8ad6a8fb142c27a547b80720a4c0af4faf9d4e12647d753758a264dd2a3cc03902c53e9e63581d919013e2e0778f8a8ddb3e9c37650cba196075ca3bc4e904b151d601a8084a173071485c81cca8e7040ca1d50bda2e20dac85e53e3881616949f154718aba1842a37c30f24b1411e3289046a8db195412b82baa16b1b8485a45c78b8e1e22a35c0ef08b109569f5825527d950a607794289ff7040c8b34fcf81763f3a1b1c3631ff604629cbd13321b53b6e76d93968247048c17e5469862a0d0a148c6190521371608381211b8a2fbaa33c1050241519632785470d1136ce14a91529a97352c6d981951af9352e0d4819d1a95420e30890830c1d518e18b8342a28301e47c1806d023204048a0538580564e1283bc31d24be16d483b54618d8a43daa2fc6c525c951762498688a8b7183ca2cc4250b3d515e0d68db4890f121c2195455a7f23072929c31924a5424e32693db21261af2a29c22d23650d8e01d8362a2f313048bc5451831646bc0c484e5000e3aaaa19c4010c1d1dae28185f30b31085e021838100be43e426840c3842e011c06180a10dfa1c2a29ec4fd06fa17741a9876b0a792a06a198a80a89f12543b144d381aa134a0b9c0450a36069c0b9544d898244da01bc03720e9512e04e88d2a8930ee44665447813a21caa22c4e90c7d510e931859e91ab027446a54418ed61342a1fc4e90b3d11267708295287a18fc9d08449226550f614a90daa87701dc3a654398b3a11628e1c107238550de3628342a86b1b841a15137807a44da3a3cfef09011d1632c82be87c30dac1d483e08e4b01dc06442b18e8a1d1c2a18725056210ca7bcc5ad1ef14f8e9f1901ea8671b2c54154318c8a4022874c30721d140268b885ad0eb61d0c79c89d7a0120f7a4a0c9d7128150be3269012a85b02c47d98ea5019150ae3269014a85318cc99d54278656050aa12c561282d508e24d8f9ca84301d408f4a99806a04624ebc9d71ee62a62834c1031e8641a47bf541f83ee30faa0ec4970d114eb620293aca83704047a35419897612b496d5417892e0e8a897c513225d5056240838d0241504e0a9814f056d4e1627e9384a82304a4349832f05f1)) (q (ReplayFast.packedGroup 6 0x2e6c5c58b851c2717d48534b9b88e611d45cd420b8416384a50fc1dd01f216040a8847308ea345477182dd0542287c5cdc77505ae0aea50fcb9b038e21940f791db143e2c8c1068b44943f2d1421c843708e611d4145850b169a0af47fc85b30552287a771c1ef03e62d525cdc439086e42325ccc5751ff100be017802d165d2e5e0db8b50972b0a3c1438bca972314640db86651dc52e3e295822d03212c1e2c48575160d2dc60de8bee96930674154851d02dd2cce0ce82a902dd2c1e21c8437029e14ac0c684f502b60a842858b6495e32de45c482951689086e21c84350a0a469207cc21b169203e48e3821b16922e4407c8b7117362bc45ca8b97086a11cc2338b8f0d0e06dc3328b0717320a4c599843f10ee296403b897c960f086c5a48b070a1e48b25ccc21b169203e45c6c03502cd2dc621c84350a260a5431f4af1886a086c5a48ec101f214545cb8035172211cc23a84671fbe058ca1e8287037a01ec5cd8687171e2e3415e8b711177199415488ba81f303e45c7427d877a09f207ccb0724ae086c5a48fdf15e2495c9128b9704362d245c880f91666119c23a811f036a11c45ca83a104fa0e041de8927173209ec8988b9aa4af48945cb821b16922e4407c8b3308ce11d408f843508e211cc14a8b9b0d0e19944be843f172a40c476083a3160e0f24916c1f717314896578821b16922e4407c8b3308ce11d408f81b5086a2c1c91281bf120e48b414a8b9b087e16745ca522d84361e6c5a440f9886a10ec23a846700720a4c07c522596e2011401381b5172201743789225245a2e3413084d2a45b10e421d847308ea4d5412c5225836a2e4410d8b4904b60a1c2698b8ca4373b5c8c64b91972207cc583521188ea119c09040f9824203e22a0c51b273d13fe27f819b0a3615028fcc5030c02159a8c6c20f2319420628f9080a3eb141c1ce4bf597ea4d020a3c381028d420621c84370a0642028f9c04300bd104e0198120843707bc583416d808e086c0b642f586a60bd420951e986fe0ee444f855f119947960ed8cb2a3c707d40ef8c831dc2314a8f0d2e123c207746ef4d5fa3c607bc0fb81dd1abd478e6338c7303b2322a633c1df03e2319a8edc1ef03ee2d928d5c27927f544c62859394a177135c26c85cc97eb197c85d4be397c62fd43338bb8a1771b3ca3f46b988f61ae41fb4e0b86fe512205ec0930179099685d8e0b04c942ee9fa93f6a0f70bb48f44ef58caa3bd27d3cfa703de07746ac481b825241ea1cbc48d072e400a3eec81b21761f7284ec693255d051e015814684fb00ac13e50718db24eba81bc027235540b621194828e8b041c3a2476b8aea1daa801c6c72005406e01a939c9fc318549df4fcba3ea03fa1d9c09907653f1604c93808f2313043c84faba3b603fa7c8d1e501fd3dd61108ecb09c2461275ad09b1f953a46242909c830f504c0c34e7f891241c22e1c5c3263539d60968eb49ce31b1c92e46d38da648b22e9c3170ba539063658f168583196c1604e1f89824b6a6fec293007203ca6dac64f0a4a37d26a6c4d709c6193c2a7945d0c7d34de0c182be98c31a5481b4c57845e39d262ac2df0af930d62609320983f36040fb8c6a983738441578e38914b229460d81b7036a307a60dc8a5183606e46da48a5833a067c0d08c3490cb21940ca819d2735219643281a928ad21966a381b71a99216626484bf08ea04fa42bc4d92889215662881f719f521460a88009003a024c755484d9c3e34dc1308e409097315c630826318a920ee32886e29053229436588a2904327ac40fc9e50c4227a240ec3170166442240bc49b205520262428f2c900303ec01181050f091ff6184800f09d613bc00e84dd062642fc12691f905e618dc14e81632456075a3ecc30924d9100e18c8342867f1b54367886481ff0cfc2018f7301fd1f2e2508f768f871d8c14c84548f830a34147845a81ff0c5c07f865f1eca11bc3e083171e5603fca4984ef0cbe137431b800f004209649b0816704d61ed23e0d4930f7f0d24007802101e64a4c22c47b1861219c618b833a88070cfc07f84c90cbe19c420187bd02061254795928a880703fc3df84ef0cbe137431b86710dca100c41d88450c421ec440d8ffb0f791efe33888488f631f0c27584e5040216b42ea8e908ce304a420180ff0cbe0d241a5801d002e0cbc7b8814108de11fc04f90151eb219c437485a30bfa02fc2fc85f507364b4407f848d0f62213498647b9865e04a480d867088c7118c7ac47b18f86213487983e506d6212a201c0ff0cbe1b1420191e30cdf4054231c47f1ee1100e07f86cf0daa5184432433f81fe0cfc36a87fc867f1ff43e184030f5e1ec433788010042003c00b801d08c6486c07f848d099e1d7c3b392eb0fc21fa436f8319067d1ec620487a723e61faa337c0ff0042003c00b801d08c6486c32387af080612343e187fd0d1a19bc3ee830f290a47cc3d3466f88c603fc010800f002e007490d87e90ffa123423287e1093f0b147ba4465862a524a231c7e901fe100c92388010d9e1ebc24687fd0d1a46dc18487e11eea3cb416487f10f4e4b0c3ec44038f5e118c3e187f5081603fc36c848d080620043fe8397201d100e3fa8403091a003c010801d002e3c3490d8647099e1d7c3b3846488c7118c3d744038a6a100c3f544658ffa123432f83490cde) (ReplayFast.packedGroup 6 0x2fe04980be94af131c26285d094a313047c94a4b89261202524c4c11fa5291624b839c948703fc2e7910f0b9528960df8c569447143c770490b8c6a3d52483c485242d205611080c88ee31a3c3488f5122291dbe9058e168ed3188c47c4757a3ea15aa383c14f02a208d237fc68f0d223d2488a46aba086144c9d945719b0e09846bb417d82fa0afa2a4c0e1129d145e0049000886f1b741a14369a5da182428385050ec50a8627c85710a7e1d5c2d74249808e146c1069188835b144c7ae40e3892a3bfa017c03902c900b62879116800b0b9c19d4003800600bc0d6800503ba03e40f791db16d215ec016850302da09245ad80e30a961662124c16d0a4a2d1421a917715da05168c680450e161bd402e40e382da140c2bd834f102a16642598471094e18042a483f716ba0f445248409148500b60ee80f90006476c2bd800503de2da459781ad02a212cc21c843708e211cc2538b610bbe00b4071824909ea047c29883d11eea05145918215144a109444d424983de000c0ee80f9000a06b48ed802d01c62d6c5b48b610bbe2cbc21a850b16d610fc52b8595013a292a0a2c0e316b62da45b085df0af6054425a84b3087210dc21a847108e63dd410f83ff16461b0c5ac814509ea142c5b5843f14ae294452d83dd0d562d743018b6c828b11d47ba84b7043e0514591857b09ae266c1ee8b5d023e1664301842510522db208fc57b0b3d038e2bd8b6902a212dc2598439086e11c423984750a1a13d42988f7507fe2c8c10a80e3043e05144cd83dd16ba0f242cf40e39eea2c8c21a877114460da41ee83c916b900b60f7800303ba03e48ed8ee3000a0b742bd8151087210dc016947d054100b65b481c729022c8c10a8b5108e205e480c830905ae0b745ac8b4d054e29b2001c00503ba03e4238847308ce038c001811f005a07cc5198bc717821af42ef853102f252040de8b2924420854434891d1236032c3019464805b047c00180e3035a00140ee80f908e211cc0f98a330b3a2cdc5e38bc10a1e1af45df802d0bbe058c29880351eea2bdc10b8b28823f000c07181ad000a077407c84b7096a10d4238847308ce047c0f98a330b3a2cdc5e0850f0d7a2efc0b18531006a1dc457b93c3043e0e0417b8a45087e2e5208fc15b0cbe10e421a86370006038c0f98bc1175619945e5400381c600140ee80f9096e11c4239847508ce0a540fb80030a2e1af437f8531290206f408f830905ae092228bc51717c11bfe25b847108e611d4233850f0d7a058c29880350ee23dd408f821f061209260a288ec800707dc23380e3052a11cc34381ad086a11d4001859d14b203542878163006a047c48540d5967e2fb421f8bdc800707dc14a81dd01f20b7407181ad000a096c37f8be1167e2fa45d18bed176a035430984fb17221da43b78ed70e321bd41248003054a2e143bb81bd165a40dc57e46ff82b6119c071829508e61a1c0ee80f9000a11c423a857b0d7a14c4a4081bd023e429c2cf90b710f5145e5f686651769038e0d681dd01f2096c28b8a6f05ba0a548e381f708ce11d408f8707086a2cfc57e8bdd17462fb45da802d087e038c48386ff037e134c5c24af1841e2d22537c517146707cc53745178a12077407c84b3094e15ec35e85170a9618042ce83d10b3d145e0ee8355a14e03e20d6c1ad033a07dc5da81ad033e06540ce819316a2456c57941ad835a064c0ee80f91662145c0aa81f303ee16745bc8af1170a2dfc16e857b0a1e2dcc1aa8b748a2f06b45a281a916e906b60ee80f90a2e06b429291db02db054421c843702d920561da83b9077a2d745b286010af63b1a0d6c517035a2e5c5b041ad835206b45d845178326077407c85170d7a07cc40a8b71009a087c0c78a3314df07dc5e14a3388e611d450fc2dd057520560ee80f90a2e1af440a81f715f920560ee80f90a2e1af40da871b83ee2ed2383c4b3086a129c8188ec1071e0f5235ec151087210dc2bd850f09e9145e2928517036a06e45d845178a4a145c57d81b715e5145e0c982cd89ae47120b6c57b1f5105a61118bee811706842a04005811600140f78b508117077407c81510b02145c002825b166a2ec40458bad03e62eac16e82951a2a2e6c5ce8bb9164e2dd406a82af0342150475e82488117077407c800505ae07cc5d5400583ba03e42c0815108e611d450f815503e607dc68a851702d2089c0eb82d705ce00440458b3717862ca45e08b9f160e00b40db814b01aa2de415e820d008e15041548815000905a650f84b7096a05a414a8f4a82d3077407c81510b02287c28b8d1503ee07cc12d847308ce29bc35e8687033a0b340b681688a2f10e421b851f0a1213d20b6c2cd02a2145c5198bc3165a2cfc5f682dd02da2e8c38380d50e360922519c151210228cc3328e1317c528ce0a890811c262f9228bcbd717aa19948408bd2859b0aa41568bbd05ba2e820b4c47308ea05a415f819d04b610e421b8a33059a056c39384f51dae145c105939f16551af6239847503ba03e450f81f303ee29bc0b482bf08ce1b1434286bd17962ef419e8663055a2a6a35ec4b508e61b1435e84670d0a0c245fa4a6f9a2a05540a88439086e11cc23a8467211a0b745c58b9b05761b145788b7316fa2e143428663054e42042878b810bd6250459282110b6629ba846c29f16f209343ba4b8b85ba)))) (q (q (q (ReplayFast.packedGroup 6 0xc14311878ea0db01e47d7502386364fb2785c4c923de4774a114add895612e41e846ff80f2481a199c3330dfe3c2a56dcadd0da21b2c56d4255820e09527b1cda710c9267618e84368ce31b4478f4655875e04b4053934882bb19c40ae899d0ca92ac62c993e0933b3fec4f246558caa3cac4f246558caa29cc4f2899d1e2a2b2a4cec877158e1b3c54b8647272602cc55d90091f7a2a9a32aca7313ca195443b47f19362169c5054655a8e608ec51c41818a12144c343415d8ce2259c7b98f63020e0c4ca099023133a1fc4558824d0612488c7a6818105760b040e881d30caa13d401180eb02ba0a6a558cf73141a27147d48a0f24c20c1443b92f713de2ac497b89ef248e4e2c5089363140540de1ff80fe933b259c33890231ec63dcc4d888911ee6283c7d48a0d10ee3dcc54489c525ee27bc4ce8a11248e2ac65058f6f0eba3cbc96e499d938a0c14544848d25f639044ce878d243a3ce42358ab12005408e7b1900186263dae0838f3504a93d8e7b98f632002284418c94931ee6283c4ea8a0d0c8e12347b589c515120b1418282b924a61634505501d87561724811936ca0033dac7b9900113a94066210929ea0033dcc506848d141e127c80089b1062a524c4e2500190ee3dcc507868d141a1234324830f01fa100411d92e713393d8e7b98f2514221aac7b58f7313aa283c505838513621a3443b88c30f1a1e5c79c80890fa23dbc5018f6313dd0e1634683851e3d3f4e184920c8d571b8424d94651ee6275c43b89b1241a08ec4ce855d00ee1aac8b44f6b9ee63dac7d4ca0f0daa28327b5cf731e4a28447b986cb141d2b862d6900295bf102c9d34ab18b46169c2d68a0b2632280a338c6710f8b3cac47a46718ce21f124bec64d0d85256e23f846f0aba1a1a496c47d02851f1e8168fb28ce3253c184867111e91f1607b89671562253c496897f127e1f144c08f250c7625f431182c51a5604bc65447c58c921f1c3e288f502520c5c43b8fb321e2207448c902d12e240244ad4ab18d8a2ac44fc866f26f927e655889f90d8a43dc4c04ab193f22ac256ccadf0dae1b5456c4adf95b61b6456f4add95ba1b5c5704ab191fa23b4792925311f21b5436c8ada93f31b2c4bf4967956227e47b9896694df1a4c09484c9065e40545378c2a964b01e45924f5fa5c61e8a7a5c3b320f53bce07690409dcb44cc80e4ebd876612fa753c865114a00d49334e73a686255a726c6cb148138e6059841f019938d625682fa9c5f191c8674e159c2a07b40f78cb69c2b364c0f98c749b0f35dc6b881f1235535de12f826322952bce5798e151aee09e47174b81970231426b8cc6903ee35c2579caf31b0e09b47264e27a28e451270dcd21173a09845b04e179f4e097c1318ba09c2706842a0c20d1d9e15026f9c0450a3643ea330c4fb0cc209226f7c46b08da14c26f5cded042a338210bc02b042d323e1a68c8e8edb1db41214de38cce37726f0c1dd03e637a26dcc1bf1b71376e6ed8df103e632426edc1dd03b632e26dcc52525e1369e6ed8da7237a06a40ca8db89bb7361c0da819d183246f46aa4dd19b4e361c0da8c189b4f06ac0d48c369b2b49340ed929c9ac70d2c1a683f701fd35866b081f303ea329a6b0cca303ee38ca6acc24f1dc916fe1a5834d01fe107c1fb8d150b7e3f141fc4d5781260332691c6090eea071a647c34b18de03fa63bcc8f03da07cc63b4c8f997207bc6ca4b93972632dc0ee8dee972707cc0ed8c8e96272c4c5c981f316112c4e0ee81db162533fe67f8d2303ba4792691ccff1bd607cc6454cff83ea07dc0ef8c82972f33fc8694b6196c207645cb4d05841a36b267fc035019131be20f83f8982f040407d4c03822e4da48fb4bfb8026001c07d4be98072357a5f2cd6503e238425f1c15f28f641025f0c6d122752f7601a91c721b61a0a5ebc035037a057a5eacbd51a0e37841378dd097ab2f5468882611bb52f5613d82631a092f4e1318bbc978307dc6294bbd991e07dc7004bb983ba077c62f4bb7a1a647825dad3970ec52ec670d8e3904c639ca5d6c1d903be369a5d1c1d903de32425cecf5f17392e8663a81dd1ac12e766ac81df1b012e5e5b081df19f507ee0fd8b97160515c6691857119fd2e6e0f88c9d04be329a5cbc1f1174a097c5db41fba39607ec0fb8b6683f7097c0fd8ba4972b00246ab4b4d84c62d325c8cc7703ba358a5c5c1f71b012e060ee8cf096ff14247704b7d96fa365c0ec8df296fb077c8814b759bc607746554b73837e1e6a5b4c03502bd2d9624d8f6a96c3343c0f88cf096b72d6c0f881f717f52d6e60b81ef18052d6665e81f118dd1c068a481f103de334232bc64720e1159679283190aca1c0432b906496a314242b245c58b8a195c9b64b458a4a2fbc5a24745863a1d125a4c64d28392d160838fdd1d4e15aa59ac0ef02311a3e34786150d852cc62978bee95cb1b5c572461b8d1a480c8eb42f985e6186c17c4a678dae299a597d1a9131d06061268181056d2cb626084930ec52cae0708432965313048364b278d263bca592c4991fa92c8e03b9399038a14240e54b078dbe183430885b527912bf60038159217117c6713811888c3135423085f095f71a4c17e4af79db60af2579c25f04c636aa576c1d71f8a4c4a2acc5591d2d29be2398e3494b740cc341481b865e206a52cc28f24a1) (ReplayFast.packedGroup 6 0x38de0da8e369f7314947dc46c187de416219ac3350b7a1b029d3d3c51cc94e7e44588950a6a224a9cec34511d94e6e26d84e90b3146468c889e0a733265416389cea22b253c3108952875b0eb49ee9114a72f02c43bc5391813a32ca9c0d32313c14d8e260911ca6c3113c7685355943642b450c5349a5da42526aac19f1aa92e2e0f78b8aa6872da40af80390231295652a8f30a683136ca1f533d9f8a41ea997c1010f094c9e0ab82c905094c8624a8fdf272e513a69bc65b1a6d4c661879034a5ff10641d592ff1f254c4e98989850b2225a2989c58d0b1e25b2862c627218a2622987c8e9215a23ea986c6511d25042e88f911d02164fb2071c49501c63d52984c2d905be0aea97cd14107394bbe03c80c8957b2af42d385a514e12af655e85ad14e94b8e1d5940ea5c31b8482351a5886a4692543c5a70b5a2a1a96dc30f0c35189616286249f9707bc6bc417d8cb605f2386cbef019516be07f80b3191e3f2a2b9c573008a147410c817182e21c342d752c5a2c64bba960c4c108ad4ade7ab8ec2a55f1a344614adf8b4a2b7a1c5c38b0ac54a8e374866f11d94a7e2fe80ca81e303c426093089f2f037c7cb529d891218845635293861a3e7a1e7cab1079d3c661948f188c4b03843124eb1880a3ac2303c6db0c0d495e92b93fc9c7b18c471e4c6783ee319a1cbc6d5072d134e13084d293f31a4c4fc49198dba24628d0c69523412e662fa8b98a4b70a3c92d51f7892a47da945c5b50b6216ec07f84f4a5131f94a025267893250525edc4e327d10e1e26b838697b32f6c5ec4ed583263b52803d305200d1cee368873aa2830d248a046079ac6181a930c48b2919134e0d184d28893144c224525d829e5142061c08f018549662859442a0ef1b7c83b52578cbe4982071c61901c516ce75685b32581493609683af1ed949160818f8aa46b0cd42e050d78162435ca16522d81e230d2847c175211e3a9489981c4a44b039c99345a1884a168290fc4c50cb64c3a1f6c3ed09010dc61d78f1106ae10840738370a42f3d74361505d820641723b8c34b069a40da2e0c7710b813d261ab83d88d031b6c32686810c523d248b252159dd64622762c07b1d8946a68228ea09f8f193436d8fc69073126c31980ef285220e408c8fcd2351482e30080d0a40f03fc20f8d628d03124c31785530d01356e3198d5a9f77156c7dd52039efe4c428fbc0ed186947d62609396a3cb38f48eb4d5b9f46356a8ebd215136326c49b651d39e9e410a8e1c2230ba93a769de8e9c9ab718cc077883928523c0c6ad8682a35716ec8e951a99ab61a1a8d2c52f231310d43c884c11fef3ab47fb51038842440a8b4c35d08b1452e0588ea0a2934a5477c514780f650928a2d1ef23ba1e1288bc0e7243d444e1fc80fe9837306c6db435b86b61162881c55b2589435e0a7815104651536211854ca16b114c2b350959da21662839c0ff2225402e24c92b69f7701e4213941692b701dc4ad874c943f0b5c50f47159ec21c527d6c50f27652fde2688001a1f2000257bc0b32725049608184c90936484c57b812517ed3ea6328933c9f3703844974f7d820a0194090435987b20f541ac900a9ea319448e14f31890214bc9f340bb81761fc2785c0e112692bde081849b0ca23c2c7a293eb1f7a10ec06d8af69de31a14778868895b705ac6e74ad99e5623b2563cfbb08652b16328810728160aea544c55f257929be1438d5e942316ec7cd455589ae15549d9438981d65082087c10f0711283e9e781d6941b03844884a0394063d62360c6c10d7e11fc9e64a0ba02a280e197847f028527e6197812905f927be27e824893ab004c0809072938b131c8f791dd0f0514f628c853c9363172407f8f5093033d7481d413d896e04f24bfcb4505792576204895c91eb02cc7d6409589860252427c5c926d9049e09380b900451b36366813f15891b3609f86cd158d1fc608194268d9b04fc3f88acb0d9a0574246913b0eb63ce44278a7313ca19c47958a96909f07e47fd84608fe307e409f8f1513c91aae197910888c304fc4f241f9929e04fe0fc813f08c242d4355446190ee04fc7b9846113aa28342468fa9141e07e4881896721fa27bc206916d0eb61d7c79c876725d627141849253067649145084461827e07e48818967248e21dc7b98a0f14221a341898fa9141a4bdc448833b13de2a2417f840d1e6245b212ac49900f23df20fcc87711ea04fc7b9910312ce11840fc8a0b141e27144ea858b060a09547928a11109e1a343248a030d4a1e343cb8f39011213547b787f1127e27ba12ac9c5141e2834930848d0c8e4be20fcd10312ce04fc23088f51ee60c4c97b825512f61a4c9c885a31416283c4f78a0d0b16103c7b781f9265d118647a8f73061222448f88a0b141e27544d8858b081e25fc508884f0d1a1fc4324830f140638fc23089ef0a662c924bfc30906320cea4bdc6e323f925c603792d2927f01e486b49198c9a425209fc9f9027d23d656c8f2515b51f16324946e885b48d4216413fa206259c26188f50f8a25fc49f813f123225ea09fc877062e04a42648967221204fc40e847512e2213c4c08693012a118a48cca6f1302192488b891928de25c440e8876a22f04a4878887694df1b7c5375115897212ec17b510f813a4a8a881c3b502b943ee18b9434a1ef1a0c325863ea11b)) (q (ReplayFast.packedGroup 6 0x17547814b53a09239ca51ec1470ad217ec29585bd1e1a062a2fdc1470ad205a43088cff147a107c682416982d2051c0df8f8482d315a42fd814718ae33fc0b49155019634122b4c1470c12183467f8f85037e14245a98d05084e3acc0a38f85037e14942848d490ad13ace0df85250a1215a48de93ab20363d1414c8b649a93051c7c28ce19ce6126c28481bf02c6001c01c8fb723812d4e9ec87710a4a053c7ae8b272542087c8e444459e1a111255ad15719612ace292869d00b23c12544d1551e1d2926780808693df14ac9d290a891bf135c26c8ce1031917be8c3868887cf3c046da8190876f33d447642499bd64f946824147a3e6051c6df81f718f1089e767918c83c74f741a04147868a051a0cad2290d75051e0ca81471f0a4d1c0f181c31a9a463c3268df512a1078e0a393471f0a33fc0f18195044e4f0c6a6937b0b02147c2ab824910c210e427793ed231e2d4c84993f507ce41ec261841903c9089e0a393471f0a33fc0f18195076e072c41f854f0aae1584462918f212626041138eb3083229221dbc147268e06542f781cb156620fc7c281e30a9e155c2b08ec3076e10a48c7906f13010926326918e83cb1b5c4644147832a064c2eb8cff1f0a079454488df0cbe1574a388609084a3b0c0a380c7049207dc7308ce913de395a0a3cd15028d237e0f28f850bae06540c988df0386184421280c7049235840fb809d156a398246fc1951e6e072a0a3cd4911be07dc04e8e6119d2395c10681469a9332c46598bff1a9232b279bc19503ca175c0c980d10bf63cdc0fb8fc31cce3b5c10791189e6f4f9c7678f369f873cdc46f81f7231a399a79bcbff231a32d20f2cf8519fe078c0ca8f370c2218242c08deb2086144c0f2841701fe13e67b0904910dd07967c28deb2086144c3048cff0b02078c0f287ab1ec107967a081e4849332c46598c4d22ae13e41244ab58cce2ad20f2c1e51a093cde79b819482e301140b84f378aba37aa781ca0b11113a6e781847f1be938c61c09441270935e628f83ef1d6506560ca91f28097012c74d4c3d828e39623bec03524a106560ca877d187a353451d8a5d14be47ec4844c3d987a48340ca8d17120a3c544ca4d4989f20e040158df294cb46c436a8a648efb06543be834523051df60ca8c3d1af235241a28d170efa3e126bccc3d032a078c6bc920727ca36f61a28d169af306546a448a391421b544514d49868a227261ec195068a14720d4c6750cfa3f0c79b41a18342067c61e4195832a06a46de81b71b6106a68e88195238e06a20cacd49032a06840ce8e31238e35e26a4c19f279d06a66a481a91b614fde02287328347068c71943f99f8a17447878d1507f143260b0815f09b243229c8c493092e3b0276fc4ab1dbd470e08c88eca09b12b482651b98b224e4255bcab70daa2ad2533c4c7006a470c79b4a5f94ce297a8c1d18314752b9e51d86d114812aa65548ae6866b0cd44444f0580ae3c12533c6d114cd460e36b8a3ea2ab3c348aa40878d12125c04347358a121cd2619c64d270d30464c286d513052aa636c8aa8973f0aa45cf45298db246e21fcc52907f106660cc94551b610666608819927f235e2608cc11032e30ca72acd1727b61472726c3ab230536368069424835b05340d641b3a7ee06cc71881971b1930e67268e55070630e2726c37d06fe30f268bce4d147d33de0dd8d6704c233da0ddc25f04ee345a0d9c1a127ed06be0d78d8d182206ec6bc41af836606bc0d88c3c836738c40d98c32a55b062c0c484d7000e058a10cccb518f2086464143b7876e39749568cb2835b193481d8683201a14c40d651cd8312062c00891cc949710d452553f79b7a35240d88db0a55b0ee472b43b7a55a0eec1db8caca7eb160428f850927ea173a524ca4907b1078e0a6815103c54fd62e480ff02a2089c8494f4b802200240424a499d862924760477d829a3e442dd864d098e154c2ad877d164e10e467f93ed1d824b442618f4aa7db18a478950ab8a3e149c34445ef918a179c2f78d4d215639729bdc5e70bde39728e7c345231d35362f385eb1cc122b66a68682915722b436588aaa38719347a0501590fe1b2c43e4351a6f60d449be474789921d1a682d40d1191338600881d699bf3c343ba40c1a02a0302101cd0519c2080c66f4d05840e3412602cc05040e30926c9c1c70a564eca66dcd4919b636343308d92947b160429591c291bb00d48e7411182220af228eca3f0daa28f20b8c51d02e1236e46e86cb11b54fa623984b50d7522a645486d5115529863678a1c94bf298452f53e7996a083c63c525f8662497a55cc0031621238655b86cb1571237ea0f8bfe83d307a447088dea20344044c44f378106021c24d8f36a7c306e40cf8dbca3a3474460e93cf833a30ca8e8c19f036a36c2573d1d10daa1b3c57348d991b61b5446c4b3797962efc21f8b369bd7232436a88c696f72dec53c4ceb99d630f40da8e3099d706e40db8c3294c31b2c53042099bd608241038ceaa06f0d2c81b48cf8702233a9e6c21f06794f260a88eaca787179c2f08e6682d3147c0e08168a77f3c342e653bd8c023d4a9d7c22d14851756295858107de111478685d4a3e732e40fb8e6aa1f317b42a05059988639649e288ce91a717dc81248cf805613f48f990f923292336466840f119d233646984111199) (ReplayFast.packedGroup 6 0x1db427e84d10a7e0e0428c8c4087630ec4656449d994607746ee43b183ba37920ccc1a1028e17cc27c81cd00ee06642de8d9319ea4e72103cce7040e37a20ccc147034217dc2f980c10a5615d4647814f0e8e15b41a28bf523a6410c2ea8f61201a1a246fa849d210618643148c6f076211bc0e684bb033244423a3c147034217dc0608223093a438a27cc1a1028e03042fb849d837a033a0d0c1a1063b473c1a28a4c84a7002400c863301e9080e2ea89808343473c06081470aea068427c9346836714ac0a785c9275d06862958575067a08b418e85cf171e013499f85971d8e3eb20ccc0f701b905c6235847b22e503060b88147169217cc06081b3038e080a060c1470a1e030401a8163028e05c45a485f70332053428785b51f56030401a82530aea0d140b391d31bd503065a4814702e217cc0d080c10392080e0cc8253113a3c9445140c1828e05c45a485f7033216f40a685751f56143c7bd82530b7603040a3850f02e22d242f981a104a606642de8575093a226c5078202893b05c40a387471691094e60e819902e22d242dd85bd16aa0124129849d21c5094e0a3850f04a6471460e47478be6072a129c19902e22d242dd85bd028e17cc5aa82530392438c033849d812619bc062425396aa0d145a48199028e05c42fb8fab0b6a15d40a6850f1ef63d749458439183a01ec03b80711da6434c8e988ed014a44443a38253259e127260ecb49028e05c42fb80d096ab2d240a381710bee03325a9d0250a1e438a0f2c1e511892d261a29347028e05c42ba84f8968b1d344764af5a0562222521d2331e9d236e2ba814d0a1e290a0ccc199239d06b60d688da95cf396c61d83811ca506661a28198956f07746574a2d9bd207746584a2b94561b2c51641998332051c0b885751a2a2adc871814d0a1e00d48698bf529221c5424d8e72956f05c40a385f30342072c68b4199828e0664287814d02e217dc330857517ea3d8455b8b7b04062d4c5074ab797ea051c0cc850f029a05c42fb86610aea16e455b803521a6474c0b14ab782e2051c0cc85750a1e167c85b8d04947b1b2c421466186960d348894199828e05c42f981c702e2051c2f981b31a2d05c61a28171028e19848538171028e19842878a3d033119863308199149b30cc9a34661833205c40a386610126299a330c661028e05c40cc81510af61dc40e381958a06065251eca3d22ca483a51ec57b02a228f2330c14702e206642bd815114ce00740498a4d156e14749f2866128b52ade0d98ab38c020332533d09f0ef129360cc91651bd506661a28199231d19860f3856f0a16385433081ef19b513e62ea8598833306640a381710af62934287860f28b213e2527d16711d913e61a28a4f02e2051c526850f0af605445fa949109f1293e0b88147149a143c2bd8a0f2132066452681470a1e058c01a81a1113902060088080949b06640e38a4c8cc331e43308c4c949b06640d98dbc87d317542cf41e387d20eca0ccc171028e066452690a7028e471c2bd86011ac6293c5fa81e9216e024c0f14a4f8a0615ec0a8855d0a8e3d8486a84f51e9e4682526c14702e215ec281859e83330d140cc48d9949e1b2c52641998332463a42fcffb111106665fa8199028e05c40a8885f14ce051c57a857b02a2140c3008d631ec2151c0b6855b0b3e236424d8d5702a23dfc3bc932313a9299e3008d630491236606688ed01264e5a0ccc34503311ae65aa81ef1621066635c8199038a2b9a35cc6b90332051c30080d10aba20a242fc55d1a2d1ae60e2819914c917ee42e86cb10bd06b636885fa82e30d140b8814721c6143c0d6918f098e4fa481d84ab097a42522f7c0350bdd06b687186b902e2053446c8a67240e4f940d64a67a07612e432693e9006a299c0e19383035a2d2480b903691b3438c35c8171028e236455980c7238e183a559d15b006a0124512868321ba413c7394a258aba156c04146b98d7205c4403cc33231d1ae60b890e30d7206840e5880691b3080c11b8b7a900f345c40381ac8d7305c40a390e30a1e05342ae86010a8e358c4c091d11a2d15be2f085eb1cc506860d0856e8ae74a6c2708f528a5314a446c4171868a05c49a3456fa7c2307210ccc59195a10fc65b4171868a175c0a390e30a1e2fd435486b9032628945599207156e183c06384250ae6167c10c81dd0ade05c255bc1930d52175c287814d038606542b782190ae607740b8cdad1bda05c46124573996a31e4641857317fd2ace5fa814721c6143c0a6920f04324f5491a8888947b3dec9c346b9a1c6051c6f5851d0a1e058c01a920b0c1e3f24212809d156d086610c81dd14790dce1fb86b906e6422a51ecdad041e37b2512c203046e4f520cacf7b03291cd62ae81c68bf71b5c47145d58a164f7a0a3c14723e511162848ab3239105a630a9236828f0d142fd8169028e053c22293c31a9a4dec7c281bf144a14249a38735083a463c07f9093045a514c5a283b6888b28f40b481470baa30cc2228a0b13cd28f60b4918e8bf7051c67f8f85147a35241a285fa9d9f45549254d49a78635340df9154947b05a40a38cff0c224f0c1a288c48c2314ac1118f0e8bf705a446245d582d24d1a2b4c3130ee905a61a281470ad205a43088a3d0bf616f46a48cff0baa3e14759c1bd019135262b485fb0b7a05a4308814719fe))) (q (q (ReplayFast.packedGroup 6 0x438a016c057068a081c732802d1cbe17b406588c4805b015c1038e65188633b40218193028e00b473685df042a4164121850d07921c4c37c81e51be2023c050402d805a080c0d0402d80ae081c7328c4319da064c0a38dc1005a08342a090f90bbe397c73680872049082602b8c76840f051c0d0857b1ea5080e66f861083cb3afc0a341a180ae376a0cccc43197231dc848859d27890206107808082eb015c68a8dda818308a46ed4087876a0f2461e40818bc6089a02bc0c100ae051c040808702ea06641668eca82eb030402b822121c602040a3915b010f030402b808100a6021c34e8ecb09ca135c8d78345029e05d40f2833319d6068428e41e58182015c0408053010e1a741a2855482eb0204060805700a6021c34e834519d6460a043c087068a030402b808118ae497c11090e317ea08ac72a8ce119d5021e02b80c10442438c04081470a1e014c8e092f109ca053c11585c1068a15b4040c0c100ae051c0f2808100ae03040cc81468103021c12b8203018206fc0a3850f010e020402b8053068a2fd40ba860f084a167c270857725420642101c209010f051c0608057010e07960de8199a902438a043c0870aba0664060805700a602041f3834510dd06ce61c8ae68333051c0608057010e1574a4085d5068a0204029814f02ea183c9038425084e0d941d881990b3e124c2709047032106662ea859f09c2080c1a888e082eb030402b814720f20342043c0810182051c0f2808100ae0d140439287239e3f7481088ec810f0d140608147037e473c04385d525d1021e0a385d50182053c776856f107e080a040c057018208840ba8057018208bc1158081010e4d1c0a781470332073428186011ac617045fa4199a68e03040a781470a1e2fd49078b26810f030402b822f04564f6c04080871a090206060808100ad021e0608057044205d405a80ff0456053c0a380870b82143c93c40878182015c1108175010e02045fa4175837a438a043c0c100ae08ac11793db010202c404381cd0d06463c86e904f11d9021e0ba82211b72438a040c22b0681015e02b81b3018202045e6808703323c345fa41998182015c0d9808117de14b4026869d179a066452440878182015c0d9808117de14ac5e68199263607a45f7852d009a1a741f380868103015c0d980c1049202041a28bf51e1a07040de93b30a5a4e1a040c057018206f48718147018206640d98057040e09243b8804d03820f9c0a7857b0e8e02043bc42498332092412bc3451bd509260a382070bee19840608057038206cc0de8d930a5606640a79043208e420c786825724ca0c4c6824207840e08261a29346840f051c06081b300ae07960f28345100d07960de81c10aea14ac9df8d9280af06640d9820700ae07a40f280c11bd622a4767820882db135c3864057840e0c740608147033206cc0f291650ee2053c41488ab041215ec24e8af9035e1494281869d23922bbc0b68ef500ae3cc433e8c60840f07940d981990182053c0a3852b2366063400b820722ba07a429488a31bd606bc2879076840f03040d981e5236606640a382070be63c0412483b706d109267c784f8840f06cc0f280c10a56063400b91b3028e15d40a785cf0b9a09242ea85c283cb066410381e51bd6492c0f441e5840e06641f4834522ca07921f4c2070ee206cc0cc80c1029e051c0d688ab0aba08243078d050af6175419e8f610d123f142cf846708d20f2c83d420783660664060814f028e15d4295834503ca37ac45385d70be617dc33091d306d2337c871850f1fbe167c1da820686d306646824207980a081c0c9839f10a6302471886d511a106ce0d98345268e427c5fa433588da0da20d9c1b301820fa419a85ef09a20134780849b28ca063a268c0c1033206cc1f4833509a214fc73947478baa3d847a045ef818206640d983e9066a14fc268918e8a7f14fc02693db0c9a087c2f790e28a7f01341118b831e02237487144d181820cd402683e9036642cc0c7852d0bde134219ac31d0a7e066419a8d048a7f0fa418e92810366066427ccceb10510fa60cc83e9068a13e49ed8d0489f3051c060814f033205e41f48771068a087c871850f130234121f4c31d068a06642de8d04863b0d14124c19903c906ce0cc81b3028e17cc3b880c1029e0d1412441b3868a06cc9a387710182051c28185250332053c4c0937083670d1406081470a0615d40d941a19e0223b20ccc31d0342066406081470a7e13e4307842507d21d1c8718f0d23991d1e28792ad0b3e15dc950453f863a06843b881990182053c0a383e9254a14fc593821f21c6058c0038035031e42dc386c4e10b3d14fe26b850f031e438c0088a6687d30d1418e81a10332051c29f860f084a15b4871857b07d22fd22b6c1470a1e058c01a855599d6345a29fc31d1566051a27cc5250c021c32268d3cd21c50c760d0831c893b15ec2878a0e8343066406081470a5606842fb80cb17de088c8ad90e2834303040cc822d028e15d4871850f0342127426881b38366463a268c52b0b9e2fbc99f449d96a608b62958223151106860608199028e15d41a0852b28a608b47744199833206840608147068a12740de81c121c6183c2bd84250b3e17545fa909f1e1a155224ec147034206642eb8193019642dc3008427039a3b0c287811f041228b41d8849d0cce) (ReplayFast.packedGroup 6 0x151c5584331a4aa45c44b7902d12c5050e1988309028627aa198c10f0612050c56b830902862b3c1848143021e463c1f388c9248a4e4c57b809f06610a1e4228843050d0f9e184814312a90cc656493e315810a1ea1188c882870c240a182871e56279a0a3cf430b5e3dfa0a1c2870286051c1988286828f126c0878f45028e0a5c5b283390dcd050e143814306620c247b4810707ce3cac444881f1f064fbc4ef43e79e5627a2198c30915b1050e0878309028627b2166c10f12ad0a1e1848287021e463c16689e7021e0a1c8c78331059a273c3468649255e22243c687971e7202243e886710d5a3dbc4f189ab0b46277c05a8ea0866327b4166c143059a20f441f833112a20b361f3852d104a209c166452da55e1e3479c8407a52640d21f3c9370d1a1924957878d0f2e3ce404487d10ce21ab47b7894d122a168c4a4914b10dd050e0a18ad08663508c46242cda84622da15ac94b080e2522143c309050e043c55489ed13d2279c4e7848d0d1a0bfc2c6934d0f1a1e5c4448f390112349c80786712276168c4f1938113550a1e184810f15520b340a182870d1a24dc54d8645091a0ad445b42cd959a2b444a88645091a1a3446282b59f3e2bdc7de830d154a03f2143c10f15520bfc0a1868d0b1a4d343c687971e7202243e88671206a0c34143848d099e44ec7cf82cd10dd0a1e4a98abf017629da0a1c9571ff608f453d410f8612050c08782b509364e0c32686db27463d0414b8f23050e34b47c887e70f050a1e006800f0f05050e08783e7020e19640a18287093622247a28147243a0a24198897f07ce043c24d81070cb21a1c14b8f4687cf050c1f3852c8a7f08f41208a208a5b279c12089948a5312148d143e7821e0f9c3d480770fc90f9e0a18889056a1934087849b1c7a0a2c03b943b207a041414990b8851719344d8862b23ad0a1e0a183e713d1050e0878103056a126c326832f1eb2050c68a89f905160a1c343876b1abd043e184810e8a3b3e1c0ae44d1886a124c798449d895a11bc86b410f821e23b2166c94b0822102c1668948880f133c437840b059b3a8c4a6410f859a043c482948f04822542087c309021e23b214ac63309263ae2087c10f06120ad432687bb080e18ac318829509a1101e476840712a2127427cc23d122913464d888ed0c9a50ac7ac86791b25127619686930c9a04a48b3940108de4792203c6db20850f9e32f82b5856a0c241f38f1512a90f9e15a83bf861227aa199c30911d90ad618483bf056a3c544f442b5877e3c5415a8309077e488c7d082ff0daa12341f38f910fce273c1f484250882101c3c085431e5e1a9c2c4833313ca125491684c11f16168479f43338daa0cca220c61f25822082203c6471f3219a44ca853300ee40f414981cc87d327841b2840d21fa277a1b2c591013a133c3ae873f1e5e416c8744333891218847e08440856b0efc78a8309056a279c11e89aa856b123418486e9268e0efc17f82b5065a03fc4f387e713c616342e0840b099e1d7439f8f2f06ca1a9c4f0833310410f9e1848888866703bc19943bf86120b3634983bf059a3e441f388ed065e04a43dc94011c3219bc23191091f6617e42fe8d15225a27e4482828710c90f9e184810f11d90b361df830911121aac33784631a2a17d416643bf86124a8a1dbc61f0c424b0409f40f18c3e1884078813e876312448b44369816624b447a4365813a101c1d483be866b1b7c2de8799064243042e084ab06690d7e5d68e0286b70774701435189220d6a199c4c106bd0c763238624859b29bc4fc42bb8da61bbc87942b5865a449a047c6c9011d0ace66981dd1c0d09264e582491399095e363861a84931b1c94e42319fda40d454d422f8b1a16444fd422d976e3e9a0a3c651028d089e2c69274828f3c74083814684273be42b0857f23d9082649982c51289081e99b895284072af42d441e58126088470241c99e524d320d0c4352691066668a910882eb34942e7414785120aea060c2e51d79023e2c5934c808723240218876810f255c4aa894f00871a347f68f29253100b60168057068a310c04380431b82315c736808f1cca06e42ef8a3a811f015c043802d0086370462b8e6d00a60d1462191c10d3a497c71b8a3b113a290405a8a368087021c0168057068a310c0cf8a3b008639942f685df1cbe39b41f780c10ba219bc4ca4043868a015c0168c43033e021c02181751cbd010e0a38057113a010c736820f132a02c45104087805a015c1a28c43010e023c73281b91476177c736822d1bb5023e02b8c431c6e015c0478e5f005a0d140a38a3b0bc61dac736408f805a051c28180870a4a159c02b8c431c6e00b402b8345028e22741048423182a376a043c057188633b40168dc1033e081c732808b0e161bd40cc402d805a021c02b8e5f1cca17b41a280d1118900b60168147034206fca40808e8343015c0438e5f005a064c6218dc102eb02040ba8e6c810f00b402b8345028e021c83c8e6d034239942ef88c513ce254405880b302062af47b88ad08343015c0168147010e41e4736834517a22f3c28185250342088476c81c90426394415a82b3064e2d141c541c99e5626aa0d0c087037e023e02b8d94810f00b402b8c43028e37041038e650392376c0498c150ef20ed41e482011879010e2ba851f07de173c360823111b6)) (q (ReplayFast.packedGroup 6 0x1272184c48d093d0be609f8907104a2caa15acfd1010e1ecc49a87b512223cac4918649062e20747d9892b0f8a4024494902d124d029605288a9014a25444518957010e249448a82b50ce224dc78f879d0f463cbc0448f6f12aa0c1478b808f0c3e45aa15ac0a515b104362088535219d0296043810d02520c5c795881d1fa219b40a0809f014a0be417f85d1056a261c4a0898512360ccc4b986cb1ced0ad611e88290879043637186c5010e3cac15a813f092604a418b881d1fa23d943368141021a027c05282f905fe0fa407f84c9061213e44c387c9123625cc7d991110f8a42e44b484c1226513e611e843d923e248448b858d269a2b7c3c6430985fe10d493883090482243448788ff0b1a07221f4c941047a244a15ac0870dc63cac362856f062e20747e88f65221211f404f82b510ea1ec421e84f9130e0fa448d456f890a021c3718f2b0d8a0c5c2b78fd11eca442423e809f056a10f443a87b109f2261c856898489f312144558f6f203e13e42009146915712143ad875d1e72150c2198627123e3c7c4c647b1925e1ec449a48759e163e6c07087b184e224aa21ec6e31e5604a418b8fd10cda442405282f91eca11bc7b3843d01ee497418487b101c221d217cd0cb05f121d643a91530cf2219411e88fe90eb1a1c3cd826b05ba09649cd8b608f6317444808911126a2a1c6e144f9924e258c8568960856b0ad44a042ab947a211a143cf6f050d021e04380cf03310a4e2d787aa810f021c3d88e72810f1ec445487b112ae24541498937061e13e44a98955010e0c1c12b886f0c3e0aaa149c32710e9021e4aa830712ae254c04388ab052513e63d888a90a421ec448a8957126e255418783070d1a40d43ce87a31e5e43a478b894b0c3e02243d884f910de15bc4a69171129208ec8a4890489f31ec445484f883330cbc0cc48ab861a21d2451c9510da2255a338c951122a24dc4ab894f0ce219242d3830f090a228a27cc7b109f225420e4c1c90ce122a67e8886e91471e8c79d808908220a1a44dc59d054521d609480cf0eda3e5412690ae893b244c49e893b0b5a3ac218fc31f21de12748784853860e015a41ec1790446485a0ccc46303325042101c5d7040520a62eb8ae4888b06fc22243ad875e0eb2413c54f1159209621e90c486e30d341b8461b83ee186a150c51905411bb606786ec84e31b449f14229845235e20ddc2710375207e0dc88ce8d931b24957454d892e1532403c0cf24b1200611189ee8f73192c9f6476d819e3d32386c0cf17e51be6067907c8deb033c764429f819e0a7a151c0cf05450a76067829c8537033c14d430b819e0c2a377c0cf22611b4e06792328d33033c34c46c1819e4a2234ec80101e51a5e00d924c86b34d3c1ac4143828649aa1b8d1f706e119f60839144824b47bc0924669887627520d3c1a71be518c60198c028c4b033c5f141238d2e048a30dd1e318cd0a862ec82a08bef193c5ed45ef819e428a0bdc0cf02f5170e0c98ea68b8343845d045a9a34240cc343444190fa21fc436868d255e1e3479c87d121d621d21f4c9730f8a25a21dfc40512e50ec62b08d8c8667261c187891a861317444c3891b121225cc2d68dc280af1b1402b42b5928e4f8c49e4287a2760ad2087ca7514f629cc9f18a70819f043c14380cf06122b5a143c287019e0efa143c3330206459c067830911920a1c067830915a619140878bf514f20ccc7de8af7155a402456042878666033c18482868667033c1848954852f2ac46af414782064e22067c10f028e033c18489ec8513041c79a40cf828e0c2414492230d1a1b2c0a1810f05fe222406786e513d2191424682971c821e3c3c687970a663ce40449003099e168ca19429793d212343f487e70c3e110440f89e101de115c1b284050952100420689e313be48e488283b10045033e0a3830911120a24365814305fe033c4d583330c3e0a5c7208f450f1a273c79c9318866726ac4ad823b1329033e41c89e5090a1fa43f383e92446109432a8f7f0232298c06742cd881a0d92144c333028f0b341848289021e232c1848849108e488c0818129015643947a181470a534b4c01142cd86120b34144c289248a0c24437852906120a2436582ff15b23f44155893712a6245430f92da8a530a2441c85288aff0b746af4529861221bc1848521051218cc155c68d0d963f4448a8937061e40d43ce87a31e5e0224874916b129645b4204856f12990a2614482ff05560c2443780438d963e7c186804285570a2434686cb05fe0c241558fbd1e563e7c57b8529061a08c43ce87a31e5e0224267851d253215b65558409157d0aae36582ff15b23f44149d11512a6245496d89368513050c14482ab0d96126c081868d05fe3d1c8158f9f1f6203ac14b8293061a0b5c0248a250d0e190c357879d1e5e319c9a642ab85120c2443742898d96043c2b6810309363ef47a3902b280e0a2414983091f3e2bdc7fd82d7028e389c7d3937f103220dc41882ab201115b60a183090d1a1b2c56c894f126e12143248fd1122a0c3c81a80fd0f3a100479790e9129615bc4a690090ada25222b7c0b311ea11f47d8456d9fa20bfc2ad84971d6a11fc23d864f252a3ec41cd8ecb120a1674432455580e22bf20cbcc211832065c61b40438086231a2a0cf6323763742296cba317210f9e212860d0c1e) (ReplayFast.packedGroup 6 0x126c15a8103052602dc56b88cb150629eca39812527263e7c57b905d148204f454e809f061a2b0c56582c302d60384404862709420ac48be8aaf00f23b5205bc2b50526043c05d8069024e080c0948af71192229c43b868d22f222fc05b88b70c920c3c7f5879d1e5e43a205cc40d22d902de24d810309923e543288327244a02e405b82bf00461344076942084070ad4034848515ee22bc85688c8824f0ad4149810f0176049c034849b056a040c2648f9f1e560c340e4843520ba232445388c1116e1a349d68649117e402445e808706d107265398a9702ba1f1455d4127856a01a409388c914f251cc11d8a3e824f01a424282b5215a22bc5349473047628a2087c069056a0efc05d8d051192232c29088b7080e1eac087883910ed043e3d180890f3a150c911849b0206121480f84011e8e3ec481580df01d6049c024937908860d74512861f069e0e6c23d8fd8817701a47fd82b5231e02ec149810f1192232c45788c5114e1a34182880910ee3cac45b830f206a19240e4879d1c7e162c79788bd117e44e4351410f825202ec15a86e7231e01a424d810328e604949c98f9f15ee02ac09e809f061a174415d810f15a229ec520820315b5043e2e8806902063d0c15a86e7231e2af432486b31b9e1e843a4810f08ba12142658e8707ca41a49628aba821f192415a8abd00d2040c7a1918f1e762a9403c92c5021e05ac51c8a29215a28fa15dc2b50576250205dc069056a0efc3738d5b231e21dc46488cb118a12141e788a70fe202ec04f827111810f3e29088b70c92488c34687ab02060c3c07e8f471f62102c075812711810efe24d8f9d1ff616ba1d3cfbd118d0dc621084c106ae0dc41e84369884213041ab845306e218a41e7435da65622f2197c153029a0a7215dca2f047e29b2092c1031e86132433e91dd02490ae64a086d70db22a8215acf7300d10a1e0988db08453001c009869c827b13248d7813d24e104ce098813318c5021e3278fd680d301a4043886e82eb05d454886d9151905d636b86d51515029623686531dfd0256821855d2766144c0b38bdd000e06448f54087862e0254052808702ea1a4c21b87991821021e05280950d8a0c5c034808702ea1a4c21b8fe321da1afc60886530b763a7412c919913f105d604a80692029029604a831700d21b5c36c80a5086e2622052c6d110fd025604a8069014a4ec443c410d886a2942052c5d71e560c5c0438095086e01a443e886b10f621b4182848d0c8e188c18e82c520e204fc9db82b910e210048a185891e910256034887f1e560254052806910fa01a443d830910d90296052806910f9029604a806910fe1a34404813f09263cac4368305010e19b40528879021a0c3c4eb8868821b1a3481a879d1e5e3c5c874861f26c621ca052c06910da21fc09480a5088221a2052c6490d1a0c3c78f81c91c7e1e742c588711e5e21cc89c8f16812b01a4043886a80d301a404a86c50cdd025604a810d00d202940598a0b264a280a052c069065e02540528f2b126e04344a9831d129e191c24687bd0f76021c103894d02ea25444aa83050c464edc15c84051f6616244a5836125a105d604a894d014a3cac49b810d12a6191c043820708164edc4aa410d80d2043405986aa821b01a432680950f761ef4086817512a23d642d1832f0252253434984c911523dc48848fb3122a027c114894b24c2252411f807306ba441c2b089048453168c4a68951081610d426083610afa12fc2e783a70a9a0f8c4a487430eb63dba0bac4931f8d0436052809500d215244a78485291e25544a886271fca0a1a052c095010e249204ac069276201a41918437012a304436b86d91311025679580a5010e01a4191843702121a4c26481750252118c7b8881d1fa24424a0085a308de11d423e80ff056a027c89e809505760da4086835d00e6441c1ce851f0452173ca3b89f886d3260c4c2923121a104361b483bf058a191c9db810d12c10efe4af926112d50da64bb897512b2188c32b42bb928225144a1893d12760c1415d41759e5602940438069064610dc084869309920da409484631ee23f4470c846f08ea05d409f80f70c760efc07088251a5610f469982ad1a0105d6260857d02ea447224ec49d0816257224ec9730822256221ec941081624f21dfc13f05f2151480f42b5856a103c1df42b592d2102c4b240a5810e01a405293b1125d02960438069064610dc498848d12661b5c40e8fd1221224ac488809f0816133c3ad875d0e863cbc70684a1118501a615a8e73087a0ad479580a512ae24dc4aa830912a601a471c894c80d30ad421e895512ae1a34404894f1e5624dc3de87bb014a1324249849d1292109c2ad806912961f1475889150ba6168c05891670472182c23e81d32552167a034d10308a60d5c03480730c52153490a449d856a255c79589370c9240244548914887b021c15a892487d30c0402b42b5856a1b14a314333952a2a4a198d3d122010ad67e882b5014a38e42d78f2b062e0ccc4c689470fa625e47d990fb13161234975878706610cce7b2846f0cda0c5c0438e3921f6433419983e9061e10f42d687c520121acc3ce85431e5e0be424e87cf12da1f1c4b0449d860a3c5c30f8623223a13044b5443d92ee0c244ba43e9923e0c2448e43338f6e244c4a2893d1f6640243468939205a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc34163833b13220bfc81e80df0491018e2428043248e0a4c0708433050e150c97b87810eba133c200935500c627dc96392e71349018e24280e10866150c3ae84cf0f02010c856864500c627d473f82c90a660df41c189a300ee07347ef8c448527121402189c911d2272c4e692f70d1a19144df830704921e3c06f853b207a2642138c13f0526038405b812504e2121402192570866150c3a887810f260d3c1ae906725ba25021aed2dd14250d3e1ae8a18852702dc09282710086271c0219135139204fc118925706ba41c40e48079060e163435382930f2d08c6021823111f109c613892f7024a02dc09f84850086495c1a780e10866150c3a8875d0f26133c200836b215a0da495a8745019a034403b8c5686d728547b789f4869f010c4e389cb137e0c1c9554271824a09c217cc04311d109c605b804324ae23a447d88f705f21d443c992dc824b02dc09f848500863c9409286e106d60a1c906849b28d2519404a818b0c4a3d8c4c889a5215a268a092cf25016e04fc242804306d60a1c0928a170ffe273450e80e1060a189c21985430ea21d743c984cf22763dbc1d386a7080228044fb91411f7d049624d8043024a272c50a89db01c20d3c4db804304e2281c05a893f13ea3fc44ff8419019909c602182710816027c80f875b0e863ce439d92ef13e90d3e32484850b4e0c3c78f8f3b0f3a100420584110a86281c4fa844300f20db41a78a44824b121402190ad0d1a271c4dd8125134e1b243c687971e7202243e88f6f138624fc4df41258c92169c18781251e750dae79280b7027e043c1434369942e27349b28a1c850f1214021930f11f903f644a86d5112d02de1c280cf248204fc05b80fd019e010c44a889906d6225a07ec385016e033c8cf80cf2482033c8f880cf027e010c07e836911220cec18683e3143a0a1c03b903d01be3f9c20080d0850f010c4ee864713722694163816b218e037c08c8bcd050d0f8e24280430c8a04f44db83e501a201dc1f143e58802107c79d85ad140d0f8e4db83d38476268a1b4c0fd027e010ca49830d040623f409ec62106d103f6067813f090a010c50d8a19136a1a3409e89712446224419d89d9061a192407e84010fee1fe4068807913e64024502904501990f3e36b82aa877f033c6ac43858fb202de7e98f25008602dc1c288930da222621c2c0b70086225c79280431132224c05d83bf070a1194441438580860e1444343bf86260a221cbc3151e4a3ed4915876d030618448438f7503a61dc47a740b79e4a010c05b8371824e28543688a1c824f1b5c3658a16816f3c94067813f090a010c448837123e2049c4ed87fb142a2874324849b1efa501c4b889b70b4e0c3c79d84010816104405b802313ea48e450341278936501c06791f11e4a010c0938397142e08f44dc43a79ede133c4fb840b247228221cbcf7d090a010c3468649072e26cc18786af01fa1e743d184010a863cbc044897100861fd43f980230d1a0c1c8748e41269a27ec30f8589075e0f4c1ec80df207a226a1cbcf7d12e212141c286490d1a010c3ed87dd0046524c18680fd1c7e102c4d69239135d049e021894113ba26a434685a7072e049c35843978f3a3cbc36443718406224409f84851e4a010c47b88fd11d61a341b8838988ca239a1b8c6490086169c1878f3b1c7e102c47780ab1fe608fc472436b8c420cec18683699e4e04c412b435d93960c744ed4327a7721b5453042bb80861b2c47e42b1a25e1df408c42aba76a2862149c753278e0462118c8e9063a23aa101c04311f507264df831d13a104f602188f8824f0c34a49412588021f7c71f840b137e270c03c811186da48e497c410f89363df490e810723de4fac3288f450032002c01080db204604442fb818c8177010c43340ab808623ca034c4950e620e24712404380d2040c7b880ab056a211c02140ab81561aa415a82ab008502ae05586a900d2040c15a80431f061ea205bc4e509d617346b140ab8d5201a415a80ab0d520ad40348043106e20c4421840906d63e7c9c98ffb0d1a0c3404f8f79103102ae57b87a900870ad403480430156212482e88ca815701a47fd8043056a02dc3728bf500d20a4c055905d118e2324453848d021e230405d88af093e3cac45b40bb856a229c0348495086a040c26480cf01de4acc44e80bb116e49c40b58dc10262340a05dc495086a040c7ca8327243e02ea087c68d056a231c03485ad072e3ac420588bf06e22312055c2b5052601a402180b717ea04a482e88c71192229c45e848d0c8a1a3480488c1015645e445f840d252603f205dcecb1f6902ae46293290b4e0e5a021c0691ff60ad405b8bf500d2040c149804315aa232c56581291e863cac0558a9d063a2a0c9118f7f0a51010e15a8069021e010c15a8069024e02ec7de88c881770ad403481250f3a150c79780ba824f0ad479581c881771a3415a80bb00d1043e15a8069021e010e57b88c9056a01a457b88c710ee0ad403480431f3e04c41868f26821f0ad40878ad314f22ab4a188ac0821f0ad4034868d024a1e8c0878089154e14748b641259f3e3cac1868230821f1e743d185431e5e022480f8f770ad902ee7bb83a6816f0ad405b810f150202ec56b83050616015a05dc2b5016e1b2c46480b7056a01a4a398ffb1a2e08ec5bd40b780d23fec08780bb00d2) (ReplayFast.packedGroup 6 0x5f47ef886711d223e447e90e7057623bc2468f170f1a1e5c79c80892006133c10191710b46100426080ab04e211ac320417d860e504c43388e911f223f493782bb0f5e123434686451e2e42343c687970a663ce40449085039a239c038807b15c23bac1019179015505ee1898143020e05f4a368495243a0c1ca098075248e03f48618397023a03b421a88950f4e2264246888511163bac34686450c46423472085330f1a1e5c79c80890d5a02e426791710b46223420087730c1613042ca8ff6828701d492380fd045e03f403a814302f60c4c1a192470676504c0838495244a417c1249343031a357a124c49520be041ca0984350b7e0b7450f8785056e11dc0e88b30831b12547be91631f0610d40b68603100e17d42ff8037019a481ca279045088212941bc818d0902170c3218997134a266c804898e82f70c4c1a19247045e13042129413086a041c24a9163244a3df49a18ff528da008c2d08655019a2ac489185f50126196c15f8a551322263c4d086230409050e03a924701fa05ea03acf2b00ea03f40a14231851e0a4a09ec59d0f8501d6118831300ea03f41a1833b0dc6131c32c8693256a09242378491245e49940be9309027a23dc47482bb25ba1d2c10142498626504c03a80fd049223dc47488f905764b742468797011244ec2678f6f11e2102c477841111e509c67ef8bb48493052426087bf27362b8c89192ed223e447427a8ead025615ec17e423181fa01d447b88e911f20aec47292b125b908be47488fd11f20c9c472413d886a13047c98c550b9d04b626092ec81373a1473c8e8104fa331203ac13d21860c4c083813d092a4874a099225086a08bc263865919ca1d1496592b51db63b341fa83f100ea04b404d8a1f067508be07e897a827b03f409e897a82f7225444c8881091a4bec442413d8626504c083946d02f6125421a84c70cb20aac6ae91d90e8a04f495a85c910023b6c117845306a205249838d5e845f496c085d1231abd03f69f88f2b021603f447b823d11cd042e138899d0626194408382bf01fa124c21a810b142e271c18182490c3e1a1c5b98525050627c414a875d1e5e4d34117823109a10a561898651020e0afc24986870a4a02e444989fb243a1342141c1070ca23be452a899e84930c4c7d4824509260a0c0ab899f04634874449410b933a0c1c2c6810b1ede1d7411e8f2f269a26e2085c23d11064bdc4d640fd84e2267418984930ca210d4085810701fa3d4469b82450492285c4e3899f0606055c141861f0d0e1e6c2688149045e27ec5b3934d24ce1e5c11889f085070c0c78b87930e424b24141424984e2042c18981071a6e3d4424986510b1a0924343879b09a20a541208990852b052410083130ca2197c1528da5143e2df45ce83110e561ca412082d084930c1c07e82451ea2124c30f82950f2e1e4c04487211ede092444292f7137d0926083811d01be0a0c0ab888125ee265a085c27111ee0c4ca09899d02160924474410b8626267408584c111fa1b243cb808904063bec12088e48493187c96e878d0f2e1ebc47e88671e7202247b788ef049223cc20585a507c6133a268c7912169092626280b51ffe3a8425484bb0b8d0726246830d00860c143118257039227744d28a010a760b0c323824889473d8c5e68dd088c71304a27445f8c5231821abc35708463b12221c3570a99110605a9072887b46a407f841d1ac509ce20e91fe84bb153c9ad41bb84ce06ec139825d19e50e161c28898886f36d40c54411882a4b8a203c2b511310f9624992e087c7117c26a43d380fa502460b8118879f153c9b343bba1ee1a221d3c6211ce10e5e0359466870b220c187888680eb10d46ae84950046339403a80ed1e790e0e0708627090d0dae34188a50efa2192043c497010d0da6327849726b10ac624d82b10d061a149d5872e86bb01cc06480d1083a47520d5c31710cd065e0cb81ab1aa907ae30081ea869f3dec8094327891a4bea15dc76911f50aae08384c70cb23cc43a2417b907203bc3698495049a42fc3fe8fb70536242c0bd91c4852b0c1c825428785460a1c14f4293851a4adc22c4287851a50e2138c313049a0adc38680cf260a10d43198295072e111414e4249881a433a118c0890171080e47880b911dd07264df89f725f6265a09ecd37254d042e249810a81fb041c81140b786262b12031c13d00c602dc09f8523090a010c442889501fa225c7d2831d215a0c143a8888711321e4c92386a70b1a224a09ecf2500c602dc09f8043110a226444b8137890a1b2c8564063826e04f4031804324a60c9a09bcf25027a04fc09b80e100c61b1405b804303922874313830526f21d54391820313ba23f424d946928ca02544d282c3249d080e0318f250086072450e80b7021e0aea0e4c13d00c61b1405b80430d960724101849b28d251944db809507a5072605b8043021e23ea09ec063008604f479282ab079e1b54509413d80c6010c1b8413780c602dc02189cb0d961b544e68f25139104965478f2502e9018e05b813f090a010c09282710c76495c0318231069e04f407090ad060a3cb421984a30eaa150c3a887030f021d743c98137099e1a9c2008589077643f497380d104920c740e492c71325092650d89fd160e4b4209ec04300c60d3c11889bb027a494c4e6413d80862724354813d0e9e)) (q (ReplayFast.packedGroup 6 0xd411e811910d624cc494891101921a9c05a809f0f1a1e5c495874301123fa422e913a8183052405180cf04e6030427780cf150a33249d58b7f02321042060c0cf04e609040a480a3150a3f7c29985ed0bbe03048f081cf199e330c6668c8b0cca07fc62780c318fa2f5c06490271165030e28d80c283ff07fc87a41cf8292028c067827309a62a1406085df0bda14cc11e83391fbe077427292271bf637fc0e781ff87de031c2148c2723da24c20e7c00f029e03245eb803504663aac4d340c1819e09cc2ef81490146134c0aa84f1039e0ce40678a8505fe33340ff8d150e221c3c17181410e821e544e080c1139513c6067827309df08f4272809d019e29ac7e889c089d71c941108b2289cb033c04e88b089a7033c5428cd103ba0fcc701405d819e4eac5b98b7f189637346a082dd008a38b402e84d30de1030699986a48147028c09280c10146033c1398a8502921c046af833905ba049c26a84dd054e137e6cb81ef16b1137602189ba89ab35c40f78c9c882f033c4c84411819e0be2092c0cf02490ff604e8a7c8183028c0678273029203021fac0cf151d03060678a8524e9028e0a483fd01463dcc1fa81490e02357c19c82dd06be35c40608127067e0fc615381f716b10cfe4a0858f0b1a2a7a060cd711b2e0a9c639809d024e274a051c3f50292033c208870106720fc416e82e505c60d7c19f81fb1ae209846bb93131b2e33ec63982a701ee113c25f80c11f8a0f6c1008fcf10ce02d466e808d01460c4439686fa882305241fecb9d06be307a1fac6c507e20fce16b834287e305246af43e3a3fa51a407f435f85ba0d2215cd2e51e4a0ae213bcbaf04ee2cea1a8c1ef24110d368e58b0e86972d745af84be869307bc5cd433fa3b62c02168cd8717ca2e2c654826d18d50abe6b68d9b04c635f2154c0cf14462a6486941bb9c2e389a0c3cdf7190d053e021800d0fcd007e3138280803706ec67b400d829e003c276801f05b60aa4006801b09be13c419c818702a205340a986df0dba166431c8b9d1a422df48a682a704c6208a0a7c00f09da007c16d82a9001a006c26f84f10672061c0a8814d02a6053c5ce8d2116fa0a9c157414f801e13b400f82db0552003400d84df09e20ce40c3814d029e16642ff86e1038e170c40688111006203c1848804855f010c3f142a985a20abc19f814d029e071c27884ed02a2003426f81531abe389c116859904be0aa4131855d0c72354a157c34b062a0cfc1a4815702a205340a78153190a389c1578d4303ba31921a5c3490476010c3ed434980861f5a19fc349067e0c4c416433f867e0d240a6814f069620147b186cb063220ba1a5c31306910cfe1a48313029a053c0e384ed09be0d2c2ae8599067d0d260a6814f0692504c416834d0e6a0d2e41684f109be18e41a5882a869b05440a688050476204c38385bd105e1b2c296434b82a2053431186d51c1207646d5434989da137c2cc9413067f05440a6882d067e25042c6835e867f250436b882c85b705440a690e285a3010c3ef42bf88a20f42139c043138d08a600781512161062602189bc821b435467f401d829e03fc0c44015802a019400e811881ff40f403b801d002e42e40c884d726b9008602189ca803b003c0088228802f072c9af81c4801f1e9400b834b01fe0d3498b83fd0b5e003c3f44017857e003c19f82d1021a13ac27284dd0b2e1e9400b85631066211441a883f0a6a162c3748e8c802f0b6c086827301fd003e0078021003a005c1a8804324310afe16d80ff06920d3427584dd057d0d4616d80ff06920d3427584dd06a20afe26082be86a3010c1838127001e13ac26e859f06a2059c06791b90fd90d460218307067e12341688f85019e52243f687e10c8e0b1487f433f821a1f32168c10d0f9a0b4427584ef09e6139426e886110ba1b1408684ef09e6137419f920e85a31b5408684eb09de13cc27284dd05a2218442d42d186a21b1408684ef09e6137436582d110c50b6e03182da86a30434420433f867e0b46945924a821b04343d280ff001e0d34275802109e6007426e82db07c6166c16881d71ffe110440e866108020fc41a8810d09d613bc27984e509ba21842fd43f1801e008400e80170fd61fb4245836524310d4616d83e3021a13ac26e859b01fe007448c835087c70b6c3d280ff0832358c08684eb09ca13cc00780210cc2110479285cc85b7010c3f4410d869603fc3d283fd1f2216bc3f486e1241a16fc1a182db05b20f8c086806287c713ac26e859f05a10d460eb82d0864f0c5c88d42d1801e137467f8d5f019e059a15fd34f07a2105c2cc42ab820e1d1441d82be854b125403e81cd1fbe4c848838e9725220e7c81c83f3089e500a14ad3250dc90926124827c85270b9c0f04283857e0b5415e427d9cfa178c2f48e888493177c2f68e82845f0504433420383b6314c21f8c86824f049c79588fb040608bc9618062845f018c10191fd045e1b84189833b11224d0c97b81271e5609244e589a3143227d40ab82c90a762e742ff8d7e845f049c7958a150482268a101c12702f7010c44b412784063cac0bd86d50d96049c9f88a1a824f05ec1018f2b024d080ea2f817a831b2b8c28186fe82fb110411c417b80c6224403acf2b00e9050e0498fc50b0612fa07ec60301a101d60bd830700ea050c189924701fa) (ReplayFast.packedGroup 6 0x13741fa8413054e073477293b31c4e46fc90a8e9308f20474474416f9f4e17040dd827b04f23a4c0b782448187003c1f782330dba09cc19c80c315c64e6c04d80cf029e010c0318127086a13043c884930b323ab413885750af232141fa8413039a4ecc0e38239054a05dc7728867242a3bac70f92ff02fa031c17e849d01b609dc1a542a580c6033c021919b054a101c44b888b08634b643644413a5ea2cba1fac19310ca4bcc0c543ef801e08cc19c8ae32736026c067814f07de1664756857900c61304249813904e223dc44991f723363df44cf8127031e2d1c90a43ef87de026a139c09b0af6166413983ef8f22018a1a7c34f195209b4649434f84be09e464f4273813615ec2cc823306721b8c1a7906508da09ca1a7c2dd046615ec2cc850d1ff20b8c8538339013634540a0834f24ca1dd443281c700c6118c472434f8af6166404d8273825a018a119c0c32736026c067823322463fe49a984930af647d429642338466030c04d80cf0a5a15ec17182e505ba3d4c5798273069e0e962608062869f0d3c1d281ef163e332c25f85ed0786331a1d2cb6d1b4612fc2f683c31b390d3e5b781ef164108ce061939b0136033c7ef90a7144603cc09f823303ba3354660843f18c508ce7048d13087e37e2105c0f903ba2c7a079c4c12936448c22d40c384664e6c06793530d8a030c2ea80f30b3215ec2bc8ae3001e124c067809b098209c4362814f06860b640d691891c3e082c23b8ef08273442442c81391d310cfe7138fa704be09845c0431184f609bc8a7424b83ba212a119c6c5018617542cc857b01e60fd49cd80cf0622092c98682328623030c04d82b9a676018a11acb730469092e51181ba848b3a4c12c8d071a22002c13c90d319e108ce78993a301ed030e12580c30466055c1228aa90d8a15ec7a9924b19be0c42119c2451552030c119824b0af63d4c362924b0572337c1618311838e2972125c2451552033c9cd912301861b14921924b1e1a1a4c18c846d08fe15d42cc850d04963a4c22c80628497033c17e826b095a04ac3b180fb082603da122caa90d8a143c2cc8575249508ce067939b2246361455486c501363e9c2bd8f530b3235fc28685eb116a13043b1846d2485082e18c90e3067214b455490e30416126c03b8b230e4a487411592868417438c19c8ae90a59061e19c852d1abe061c18c83310672033c2ae882706264eca0c3c07725ce18040e64181961207bc5a5416f83ba3142079c00f15c6166427685751301026e0b7809b0182033c0518fdf0292082c0c38ee11d2a2dfc01c84db2626049c7b9833f1d2608cc19c818101e6091403e91ec848b233421881f7197632941538c988303478416282450936060423f85592876233421881df17a63752122c00f029e1b8c44a8afb002a3baa119c00f1ee6033c0a78a5b06860b5c18a831901fe2aa444a82c516e9061e119813f041605bc04d80c1019e028c7ef814926263dcc08c807d207a2334218818705ba21343138896846705bc04d80cf01463f7c22c84952625061e0ef8bbd030e10fc5e0420b8146033c04d93432625078e0ef81cf04c2186a0e7c1f718fd05be00780a321ba50f40048db3019e053c00585f12626026e00780a3019e053c04d86c502de36cc28990dd287a002400585f115d205d6007814f063250bc931834e82df05bc060814902ea0b540974175a86e026a0b7c00f01361b1405180cf029e3b84a3d8e9509b6296c5548319286d049609291e081a747840698261039d04be0ba812f1c2209bc724412f82ea09ec1308e2a824b034c13183ee81a732740ee8dd8813703040518149019e08cc19c809b024a3924097947b1d2a2dfc01c81931c86478465382dd1c22184c06980f3289631c421882a507a503ce39291851645034e70891e100723a54079851701a619b40eb88670402139460d8db70496146c38e870902dd04be0928e49019e3f7c71d8d29087e04fc22c846f092a124c74c82ba824b4374653812f1a51026e19c80c1019e028c7ef814903c6082c122826104c62ec409281751cf651ec74a8b7f0326333c0ee8bbd06220e945eb918523da31243928e0b0862026a1d2c2b716464542188cccf03ba2ef474580391d2a091409280f30a2e19b40eb8867040213946e5851b06222cca105c1e3067203040518149019e134c74a8b7f00720e94079851701b619b45d88e21193a219c0ee8dd903ae08042728daf0a360ab410583118e121cb418844e597ae20521d2c0a31dc2136c01c8b7f019e3a54a3d83391ee6139474980db020e0aac07d8bd7074913960a48e21193a07746ec84e51a2a46147148b230bbe512a272cc9d0e4a027444644d389a609ec0ba82dd039d134e71582dd07df38040ee8cce83c70304051814903c609841f7845d824e3a7a1f7c12f1939078e00780a321ba50f40058db3019e053c00485f1006a064c289939506723f7c0a48b4118162ee469a8c5f1a1e511c17282e30192034468a81e31a7a12fc26183ef0c521a3c37143ef819e1bd491b8d390cbe0e042ef8bf68467392c1f782331a810fbe06790dd1dc23a3c26d82631c5a0d6e0938e928467098471682dd06b633420ffc2611939073e5dc8d0e82eb34fc68f82631a51049672482a71c55030609280c08187033c0ba40c1819e09cc54280a305fe030430f90dd287a))) (q (q (ReplayFast.packedGroup 6 0x7200bc127001e096c00680770fca03fc00b903d062a0d0c01080d10c06357c01c93111fb6018a010c00d09d647c200bc25b001a005403b903d0fca005c04d80c3062a19541a184eb003b007408080d901b650ec57d86e2803b003c5f48022802f003403b903d04b6005c19d822b0e490036007801d004201d4031800d092a04740a389a3021e008400e8a5f001a00fc4d289970862267a08ec063001e00740108075062a297c21a84951efa00347798eeb023a052409684c10272289c84a411d823a00840c583390e0104e600784c123ee12547be831500423bac09c80c30342295c5e48b1a82730c54010818b259a0ce416b85d1056501d618c802100ea043e04d833a80eb100c36e84c7004249b434980cf0c4a030c0a7801500c6003c21a91f709823bac6af84bf031e0ebc16780c88043494c0318021001b054c0a6800d01de0a6a010c00f003a04e4532802125ae019421280cd23ee043c08e905d031e438c9e084171f4e033c03a82c51325063e0078093265e08a209cc00f092a00847e986e1241a5194a1a87b926860b5c14b410f803a010c4d1402180c6043c19d83130041043e087811d02720b5c6af4139801e007487e810f023a04e40a7905d134650d40c793c083930b5c16a8e1a8043003c087811d0272053c82e801d24a643f44c889a3241a0cec01081c9278104e6067949301de0a4c14d411d892a4d0c4b880ef050e18d40b1410fa1fa125400e810f208204647e6811d1f1a41d4080810308b2494c28591c5027220e49e0818f134504e69a0825922461b843448601027215c44c841399456133467c410fa68203bc0938e93001e1254077814f01ce484c98380ed268205b47be801d24a63bac0f5810f046e0ce409c844f0a5a05bc5154139886a4bb42cf8ed1132204e446c809d045a2c0c12f8e26846f003c17d8eaf09564bb2087c2d7021d07ae00784951efa03bc0a780ed1dd6494c87e907501ce4d040b6833b286a0d0c403865d0c0617d4a2780d1094a12a4255863105fa0de411483fa831f26644cb848d0daa0b320c5c06324da20e49a18f84821f0cec1a2827721a63a549a18cff03d61c92010c3e910a6008200ec193003a043c9a1897102c6143c284818b031d07ae04993dc831f35840db819d18f607dc6e4418d8d6a42ea0c5c10f0326007419d818b06264ab20c5c01d23e1043e00e8f85003a07ac0c98ae3021e0634432818b17de3f74935418d82922b8c0c685030ace108c068410f83d60524571801d06760d140c9831b06421b8c24d8f7d031e21947a9818d0a061dac2b384ed0af6048411b902d0549007600e8339032618940f591fd1ee60c5418c83710945028e10f88de803b003c0c98625021e2d8c43281eb0686033c0a780a3002a09e424d82ab0d16063c00e864f0bee19548fb8a4b0202480a155c00f0936033c0a7810728da19448009309234909e637181270d264a5c2e2818e821f07ac1a181930c4a028c08786e30ad6159424c8f83084601e423e8756821f064c31281eb01460d0c33c82b9068619e40c98625021e033c0f580a3018600548e08b4700c610d459684d123ee039c1c38d5f04521f52087c343032618940f580a3019e4bdc155856b0a4a19e4268810e83d7049c0f594930326033c1a2827712e2058c289859d19fa018a0f5d253001e0b2c158814f04f243f40f5842525ae0334032806f06220074053920302021e1403143119abe0c442718d2510ca17fc296816f06650c466af8193062107ae16582b11abe43f413c819302da07ac8dd8311a71a21920f5c1930192034497881ea8597064c9a142b18562064c9a182ca8563003c0a7819305ae4d0c1a180630562219430280cd01a2024c167d32f1efd0ac60078193268600540318495086a053c15891cd0442063c5b181d10a5e04047bf80c883d7064c86a81ea85970d1413b833a8563064c00a91c0854b040422042798dc2064c7e982b109363df4a32818f10ca156c2a082a506f2107c13c42a58dc20d0c18c8f730326126ca328fd30562150415280210d962732152c1930dc23f4c158849b1efa51940c7920d02ae21945a382d505ae0a946a28d4704c609840da8d5319de30347f08630854b06747d34279899a352a13bc33921c63e142bd86031aae4f72139c905058624da125c0c30615091e7498af2846b30ac32686e8846708cc5a68b6a8467097c13c8ba6840b033c377936126a504e65dd8b6f04be2ea2061c0cf273608cc0618f530dea15ec09c82051446049c0b742058272030c7a9857b04664e6c37a83390136049c3b580cf02de3f7c86982a9046a03cc005813f04b205dc5ea8205141a092a09cc0c31ea615ec2bc857704660ce4571939b0136049c1238273074a04e2123c6f5019e288c749824684e708cc9cd80c30dea026c13982b90dc509ce11980c31ea60ce43b58577019e1b0c7e688e8848f0ce47d38c851c4e17041538613048e1c6439382cb059e064c32f8f08848b0774581423989361a1a0bbcbd50622092a061d39b0136033c0618fdf144605da061c0cf0466030c3718693098e4e6c89182730672026c7d38c85024e05bc26e82a71c4e0b7c9a58e930dd605de07980628187003c139823306722b8c9cd809b019e053c36e80c300c613043c885991d5a15d42bc8139001e033c260849304e232147d3814f024e) (ReplayFast.packedGroup 6 0x1b841854175841236cca1e8035019e3f7c86e85130892146c274861726824e6c18592d702ea0ce49b781cb05fa46141174175819e082486e830b287a00d4224939b26824b5c30b84e30a263f7c28d8db302ea08a417e831506262dd404a81e884530fcc1854209a87a002c00480cf1fbe36cc86e84ad097612f410482e3089218549a0939b07a249fc3018425029a2dd4158901484130b8c8f041c18a3e0d220bec0cf24c63fe20a3c44308a6506416541178ca208e2020c0410616522a05fcd1501990106020854d291606ec6b882d7286a092a020c0410a9a35d405f800d291609ac040833915e6198c18b88948103045c006825b029e051c0408623112d02fe2a6804104d600cc6ba825b029e02fc0e088f902fa042402482291c4d070612d862305920824332890d056e07046b740bf8a9a35d4a45833915e6198c47c8323220102060068117028e2252020c54d055a01041578c0f036a06ec6b880cb290234546a280811ae5010628e854d055a0abc60781b51aea09ac119948b069e06ec6b882e3008202fc6b5923b089a107205fc3b923d2073444f404185c6009c2eb83b505ca1bac6b5850106fe0d4c17a87370e720f6c38b86f704861ccc8488201008202fc66c451d8a9a522c1258d70855b1534156851d181e35c40da81490c0618040e686831c1e228228ed48b046615340dd8d7105c60b9428e42ad855a032229dc00d06150ab62a68c0f036a06ec119948b069e361ca4082e31a8a071417282d70a3a35a415b82ad013a28c21a7c34f0a7515360f7834e8a933c344e742919a360a44a0d45458a8a176c2f28d3b1c46098472245459c8e15141308d390bbe34f22a2ce210bbe38a22a0d2bb055514ee634826318e914de8c38eb885eb0ee417a453581fe4e1a297c9eb0d9627b2294c6db055506562f985ff0329148e206840512b11486726819087d713141f5451d87963b9a28dc619274113e62de84f4885b032421644f581fe4db2279c04313c1114e314845289e3278c20589e6883b3b44286859e81cf039c011411180f2126c20e8110846b08d483244ed808613b2277cfdf07ad13b606784ef09da2212277c0cf137913b6067800d11d113ae0a685130cf204b45c681ca89cb048c57644df8b02075a26ec50f1dd9134e2f38d3c84fb07cc58f42498492179413e44d18c1618342ae86e489471b945fa8dda893f015c5e7449d89fa0df428c931c88ef13f41c081a68547010c4f540d98982107c1d592df01b10a1e47b82b512a108c62498633050e0a7c1518561046100562328043002a23da232c04313cd062e18b818a88b711641af444196b207dc26f44178086279c00ac0151125104e159868688231f0c138440791f214dc47b43fd8a4a2d421f8ce330cca39821afc13f04330d7c0f981f5197e333c21f8c5e84072e4c101821903ba342421f8de4840707cc10143ef9102003447243e9a1ba144c8e2811885870b0c475435f843207dc6978e57087e39a21a8c0571cd50436864810c80e3357c038800d024e0b7416b80cf06a20d7c0f880cf06a213541f79273054e0fa21f7c1ef19790fa6067892286a3307c6b8826106a231cc6cb82a707f90d461f88a7f0b2229f21a4c581015501c600680cf0136357c16b835100e2049c16e943507d20d2460f877b1206250a1f4c00d082101c61f7809b07e618141f482dd05ae033c0a7800d01a201c40e0818b056e23e447483fb818223f21f7c09b07de0fd60668d150c150fbe04d81cd05ae0d0c36283e9001a033c0a78071031623e400e840111f612341b243e98dc215748fe8d2286a3033c00686df249642842d881d70a2e0d4442a425d84ba032c20c85ca80d3093414f400f801e01a21f3c00f10790c7e007831e828f003c0a343e3801e0f9a19ac00f066906560078194875f003c3a34373801e0dca1c4c00f14850e1e007913e86e3003c9e4434b801e4bfa199c00f0e290c8600792148637003c34b4311801e423a167c00f0d010b3600785b28597003c8c442b9801e2ac2159c00f1ec10ac600785f08557003c59342a5801e424a14bc00f20890a4e00786c084f3003c7f74277801e427212bc00f200d08de00793ca845b003c99c422b801e3db20f5c00f24510686007916e831f003c775418b801e3eca0bec00f1d5504e60078782825b003c7a7411d801e3dfa074c00f01d1043e007878881ff003c7bd40f1801e3ab2055c00f09e9008e00780228043010c00e800d0042049c06088e911f60c1c03180cf0156469c12b40ab801a1eb436786450c3e03c422988ef086223dc06c80ab20120e2206cc00f084a130421a93008183123447d849f11d501d600688fa8043003415a88fc803b003400bc04311e1003600692e7001e003400b8315068601dc00a801d0fca40f42fe8605039a00e403180e702fa074434e401d88ca005e0068017067601dc3f2831301fe01840314017801a01dc3f280cf024e03fa00ac00f001a01dc3f2903d002a1d34080801700c603b49884017801e003403b874d0202126c1cb8fdd0e5e1f9481e80ff0aaa42e4067815b1dd6008c14690dd26a216a40ea82fa802b003403b87e524da033c1f1800d24da033c00a8b230186005c06080770e5e1f9481e83390dc6419401080ff0eea195400e4021867200340678015018601dc39787e5207a041c9618a1f172a)) (q (ReplayFast.packedGroup 6 0x180c0bb4187807200d408c809502920d142098603064e05de068886681fb062474a90d3241a002c91b8b93067649dc0bb409581fa13b40678149055209ac0c3834302da4d04189831505aa0b640b7833f1e0e448c1028095086e2d1c1f742a981fa13b4067814926820c5c795834302de1b8489141879f4e13b4135886706860c4c18a82c3030e0fba07ec0cf0292434c15480350886219c0688b9701fa107c1a1831523a9110e06790d30016143c9a0859f0aee0c5c0948f2b1015104e8719137007a00e4203c203027d0f9e035802487cb048443343db86320bca1e1c65b266a14c21dfc2d506850e2e0218888869b138426b834c8247048c433438981de1fba17ed0e304d7357c27680c30dc209ac17e800d0576170217ec26b1abe030c37084ed0b820afe44b8623112909ae6af80c30dc2180c19c84ed019e142c892863b04d6201c83582fd09760afc19f4387876a0dce006812286b3101c47240bd88da11ec1cb80bd07fd0d4e6648665199d0d3e7e281ff09dd0d3624982b084f33a644288278869308e437141a58b1a225a0cdc1a51b02066c6db41b1882e21e20d2c1a50362353c2ec8d50866b143ca3c432f9902076c651431f865e07cc18f432f9bb62ad40ee8de31bd10c7e18f81db19010c7e0ed8c890cce3242188c49b28c90be6332889483ff1de400490d2831306240ff800d05f10ade276834483ff010c44240a58ca63a4c0524171a35612e436d85bb083e4c5c303817103fd0ad62ee849c8563097420942ad8d9648f2152c06313d5029632680a4852700ac23b413d827a09c20e0c15103810976197814e8467054c30c80aa842f48bc1884209877e0a4a0ffc373070d078e067838882fb12ac71a416982a21384274857b06b103862ce915907b1034e5c28b890d3e2de2060c9e908c23e044de405d808a1c148c64025831e0bea003d0dd0a26033ca1e803503c64e54104816926d6185c070800718162bac11982b4800f43746d980cf1fbe078c060816926ea4dac070817d09d2001c0c9943d006a009400484ed0a26053410b8ff901a60b5c0eb8d311e360a9c4a082ad0cf20a9402e81ff069206b468a825d01350ab60e590a90a89085e07080cf02d24dac27493750182197c0f18db3032650f401a8fdf09da43742eb855d03960ab41da934101a634d469c9185042e335a156c0c11b6615742eb80e10cbe078c0c980cf1fbe43741568d351c6234e2156c0c11b6615742eb80e1019e05a49b586170412144c9ca865f03263f7c86e82ad1c622ce462d81dd0466342a156c0e1019e05a49b586170412144c9ca90dd05622cf4119417d8cbe064c68f8d1902fa4d042eb855d076a38c468e40e182d213b418580e1027d05a606080cf1fbe4374a4d830b013603040678fdf21ba477c156830b0926078ca1e8035001236cc276855d03964b843708e9f02d2034a119c2e3055a12fa104c0c10cbe001c6d98193287a00d40128009019e3f7c27690dd0a2612a428d844923be08240be93410aba0ed41e181cb0466098415b8c13185a30a45fe853d03ba30c48548c22856f09842eb83b5063e077415b9481216e038443b431f993638c464b42b79bae38c46e942339b6650f401a80c121ba033c7ef820902fa15740e584a908924d041e183b50bae197c0c980090466183c85482b1056a38c468581dd18b50ad660381dd17f10ac668681dd18b908ce06080cf1fbe082486e823302f90826254844909d2138c28990dd019e3f7c28d80c103c6001ca1e8035001236cc27680d305ae3f1478d820909d619e485487770562098469a8d39181634f440f8cd6856338846178e1d1c52207c67142099f8a13b40a6834f056209841048e2c85633504104d469069107fe6a085e109a505a60df90a91d3618242a282868183078c00380cf1fbe36cca1e90dd0a26496c31d81691a4a498c18581ff02fa201c8fb8c35221a03041899264818313b406780c1056907fe18580350016002427680cf029a034c0eb93dd1e3608240ff82b705620306934804301810ade15a91f71de6235215ac2b5061507fe0ff8c5e84130cd41f3820883c70c2c15b8513000e13b422e81e2856f50f401a80cf1fbe36cc86e82b7063e072c185855d0136526c031431fa1ba13b4a1e800905ba16248548db3037e151415b830b002a1b8430442b7a87a0024067926303ae0b746d9800705ae3c6c00590dd029a0c2c15b82b1056b0ad447c42b789da0b14158804311d508be02189e88413026c7888eb682eb32440ef8cd08247008447c400782ea082406791e105ba0c8c1a6830b045e0ce400384e924c6048c9b586e10982026a117c17506160fcc8f040078616033c0ba91e1287a00246d98035045e072c7f093dd05ba075c78d834d06460adc00580070a260d0c33c8d250c7602ec18f80d1022618141c5422f861605d48f0943d00124f7415b8209006a4614064822e869f16147e280ff23690d265fa918f0aba072c854860886471c6c58642b7a87a00d486e811882eb0aa40ba42ada1ba033c7ef817d287a00d400382ad1b6505d686e80cf1fbe05f4a1e8035000e36cc156817482fb033c0be81492736526c9a942ad819e09ac15684c1079618ec185855d23d6183c1a18313171d0ab6067880706164d040b691eb26a6275c1f2819084d709ac119880684d7033c260863b0467) (ReplayFast.packedGroup 6 0x28a451f8a39146a1a34313876083fb06f48dd41f9a8ca02aa0edc01b053606220e9c15103a613d20e0c30715a505ee24d833282d30a740c440d581aa226200dc01b04cd03f69d5868880833b8c02040d5817605ec06a812707150356021838b01aa221c02184ed0612225206ac043110e010c06a80fd003a026c44686e10b22027466840fd81aa13b4346880910ee010c06784c1264203f434a87b90c52414416e826a81fb033c06a84ed0d1a202443b84c126421e443248043029e1aa407e878d0f2e3ce4044903520220e142d1816911261f447b7888f20c2222a0b4c6e106220b3207ec68d09da033c17f88c31e2e005430f86e1048e4cea06ac6cb02f5034e21a843b242203d2001c0d30b3a000a069c00301a6033c7ef40d38382000c21a90310966129c06a80d303960e441ea40d381aa034c2b0855f04fd035606981c1000614540a6843908e211cc2338275049e429c35e85310bea42ac945849f17ea09f2069c1c1086a000c818814d087211c42398fdf019e034c13a80d5049e429c15c909b0a6217bc2fa82e7067903560018fdf019e04d4069c003038200f421a843b01a607e40e540d380063f7c06780fd08e611d40e0828d057a43740b4855f049e4a3c06980d50b1a1a7c5cf894081ab000c7ef80cf01a907060b48435000640c42388467037e06f41d183c91fbe033c09a8a3321ba082c58c416982d2033c0fe416983b605a4001843522ee145421c90dd0b3a093c2af827503820aa40fa80d482d311c423382070746076c0018435206214540a684b3087211cc25386370d1216740de827502d20f540558b990a61081e0ed81fd0532000c21a9031079204d20fecfdf000504d651981fd0269076e103824d03b5093e001859d04ea154435e424d800609347ef420783b64d2c146800308ea1674959843500c625520edc15f00063f7c14f859d007a10d4818843b08e2119c1e481db01f21af42a883a303f301f407a40fd975607cc58640d594662c62001c00301fa033c06a833502bf28cc0fe8b1081ab11cc23380fd00060a6406a868708e20e6c1d080cf03b603e4146824f02b601ec0de826d146607e435e40d5800600e421a843b08ea14240b1940901e9000e07e80d5051e033c25b84b505f6057c07e800301aa144c127847108e6119c09a81f516321af48e391c5073606f40fcc8d30a61057e07e8003049e11c423383a1073a057c09a81f903fb07d458c41f98c0230520afc4b5096e03f406a828f019e0bea06ac0fd019e093c238846701aa0e841ce81fd02be000c0fc8601182a09d20fcc435027e2c641348ac8826b033c55c40d581fa03540678135040e00d4287843508ea07e49598162840f000c10340d581fa033c12780d484d310d4134869f166e259a134c20b077a2f7c34f8bbe84172c4434f8b1c83fb03f40af8207000603f20afc0031639035621a813501aa04fc0af896681ab2cdc06a81fd040f2bfc21f8b1482bf10d404e8ac9060e2c4207ec43501fa081c01a90db02be434c03e826909da082a134c32304d207dc57f827b163904d65a18b1d026a2f2a103c46708e20e8407e824f040e119c23883a10a1203f41278439086a11d43cd81db0abe158407c8ea90c7a3054105c21903f1081e23984750f362dcc2af85611d52026c10583230506081a105c09b029a12d42399081182a1ba435d9345041509a61918b3f04f62fb2127c2b5049e10842598471094e119c1eb90d321aa00d41d08561055e030c13442b5849e108425984a7019e0f5c157c1db06a90aa69108bc3178e176c143427fa68e1ba45f881f5179d09d60ed80f884db11cc23a82bd163a2c345858b0511762c5a0edc1dd03b62c42134d0a7268e1ba4105424f88e2119c1ce91c7073503f601c93688083010435c40318062180c2ff85f503ba07cc07e8de9055237b2122c32f04ea09ec62c41818302076412241ed83ba07cc6f241879912076c658414b8296076c65885df1969052e64685df191101060f68b00806f00dc0f98fca806f328c0f68c6a803b052401b93410af6167c2eb850f0a1a061c36f85f50dc2180c28584f70a06010470a81e7003a06240a582e70539052e0a480370af6167c2eb850f0a1a061c36f85f50c06142c27b850300820cea00ec4f704b6007417882e71e660aec00682be803b007413f826d03de325200ec01d1ace07cc634401d829609a43098d911b16362400e8c6c808313b416e854d055e01041278d8518ea36846cc8da9036e00c4154c3b9056901066b28b4f0081093e0a582630c2631ac6bd8d7f1b06007601883b906fa146429e82f5068e188c00e85ab11c5061e01b83f3006e15ec2cf850b0a1e0d0463b8e15062e015c34d807580ea225a0bbc0571cdd05b61899285276503f655b8de6812b3ebc03e91c4806f0254871934102da02540a4814d0a1e167c07880fd112205dc906833b062e061c0068897112a00dc08c8b3521ba04fc102c621172500de2878163029a01ac03e8037004a3a7c146820319fa04fa0c3c09526820524287817702c60cec18b830d0b3e03f412d82b70c061b149068891248205340b680f110ce1e2c06880cd003a3b0c03380251d3e093c1468203052e04fc29184590906133c3ad8f3911f223f47f688fa82ef052404a93410a1e167c07e814d02da03c401a80390232061c147910b068a)))) (q (q (q (ReplayFast.packedGroup 6 0x10d404082db025e219c04a80d1019a00d4024818f2129025600e801f21c6020409784c107921f0c249801f003a0ed400283db02450226040801f05b600741da80050dbe1b84301808900aa048a044c01d09820ed41d683d106c2048c18b82788103020400e84c1003e025499090e30212052a040c01f012a05cc871857b01023fe4370863a8103007400f809502e6438c2bd817f079a0204044849b0d0e0cec7e68b9517cd05fe00f809502e6438c0bf8109812e04220bfc095029605ce869927b1531052e00f801d000a438c0208b57075a12fc176833a812b06aca49830d001a16240a586df012a0c5c03a889502e604fc1d3889882e72f9c04b801d086a13047c5838905da11e43754095803a052c2ca85f50c0617fc00f82db000a438c04a8173006a471403581bd02fe130407784571f1618b47e6847d0a620ae20bfc01f21c6180c16d8005003a3b0456e802482e700742ca90e3012a04643978b3501d60cd486e8ec103962b7416d801d0c3a0ae40bf8024829706ac002801d003e05cc07580ef11ae0a74853850f02c6311c5c98577038a052c0c385730eca071c1db8074830f37840c341c7801a1d9444a414b800a06ac00681b102e603bc46b829d214e137400f85330295071600f82db07cd052e0a581dd0bbe07cc6f64173803e0b6c002829b023200d4853850f02c6311c03581728357007c16d80050dc22b8c0d5829b053e3d1c08c81e3006a429c082817283571b8400f81ab21ba07847fc41ab81d6126c370801f05b6001414e90a70a1e058c623839702e715dc012412f803e001402ac31705e5008636f802080a3019c064805300aa014476e81ca824f429c30180d1019a00d404990d317ce524a06ac6e10dbe0ed41b9889480631b7c1da802110cd002e2ff85f506ee0ae2002c03101aa001400e83cd003e002c62390a70aee2c4c13a82e9042d002e09780d5003a049c005828d000a167401885ff0bea0f241e68153057205cc7ab84571bde06f406881aa82e703542ce828d1d82415c3c581aa800b035400e800b02e60a34093801f027e0014101417389821f02097c251001500c600f833a8017035400e8127003e3f7c93d90d50326002c9cd8189000a007c5c98245006207b2005c01d01aa049c869944d001649ec7ef801f04b2101c869803521aa071483f81fe824f437430c828f26d63f7c079410997ce0cea06ac01f06760c5c00282fc8113007c0f38e15001a0cec01b831705f102069b78f5280e305cc097401f8086007c185808101be01c427680cf05fe09ac17280d501ee10d404484c70dba1b7c04d80c30982091c03a82bb11f2099c134858d0f261c8499383ef038e42143ba8e47058a23aa044c0810616033c06a80f7003e09ac16e86c50212026c06186e3002a093c433861f09da01d496e8797048202241f78f6f06ae23ba084c30b024e035427686e107f623e206ac30b03e20c2c006801f04d60b7427686dd0dbe3c6420b80c300ea225411382c5110d007e18580810672033c9ae84db01aa0d6c00f40d582123dcc6fe401f81020c2ca3d80391446001c0678fdf00e2007c06a86dd0dbe09b40068463082e0a941e992570b1a4e7c745426d803e033c04080f7039e120c51180d51fbe0f6420086c511f6133c3ae8f2f04d30c2c36f86dd09da1b1415d92dd04cd03560408a230616001c0678fdf00c62cb437192d101a9007e038830b000e020451184ed024a026c36f801f0c16345406680d4803f0c2c04d86df0dc20204a3d803909da033c17f86c5080209a400f88fb05760bfc47e8e410f2e0224267848d11f1007e06f814f04da04fc92b82a507a61214563801e84db039c24a839684d3033c28b81f1801a0352040c1f10101099e20b88f681030c2c061808083e3099c040c4ed010215fc0f8408189da001c040426786161b7c133800d1ee60352133c0bb00860c2c36f86e1070e0072131d44d00c5086e26283ec842f1bac20e401f943a27dc00f8a0083bf13b40678f45052245ea0b9c1df17a903b6022870502e5039e07680e683df010c23041c58bfe429a038c0710615045e0df83fc8103020416e811680e3098c03882dd0afe2dfc04040718672099c33c826304361bd42718617019e18ec7f0800709da357c0fd81f1089e112c1238071088213b40f78d71183e0a9c0e24071848e074417180cf029e00cc02582790046035c88b848110ce0e34038834b06f107166af81d1019e053c5ad81b500860fbc10b81c50eee0324443426784c613b41278b7f022f04bc0fb81171095098e2ff80c284c30b244ca425f80862652127c2d109d905d6380817503ee07cc73580071d1e13b40ee8e0305ba38b41318e4a82eb05d466881f5197213b40038cd505ba32841318caa849b20844f089df050227920f8c1ef22f6307c6b881f704c248220f7c1ef03e2329c12f84d4839f13041384125a3c204940ef8bd3039d045e08b8c9f04c232a208bc27b04de324a040c00709da02041268bb903be045c667424d800e02042768bbd18a6045e13d91e0810313b40ee81f704b638041268d0f26ba136c8f082631bb23a4c06d82d516fe00e412d8dfd01f6045c24a830b0102417a126c27b1bbd076628580ff1ff20cb42a040f981f207640ee8b00848f0b5c16e82e309c9082e24d83ce83c315ec8714151829a05440f042079482) (ReplayFast.packedGroup 6 0x64018c01313ae217a00cc01f0022033c010877d09da00647a3810311120d0c16b833e8033126c00f801328ca00445f780cf0032156c1b588811ee60c2a00cc0cf00664da408a849b003e004ca32801117de00843be808300923ec400c81a906d6220200ccb471101004e00980191e4a126c008872f024211e47ee801f1bea48449eb80cf0042454c40b801f035a065c440401989362bd4009c30b1e4a004404d80c31ee6033c010877d002a00c400c801300da2fec777844f26590066067802101360044061801900663dcc3be849b029e007c041836901ce215c05b91bb00a20f6428883950775014600a80c301360e6420a85cb09da0fbc44b81570b1a066c6cf401980322e547778b28806300840d281de80430c2c27680cf0022007c341879b00420fcc0dd4021803e4e8c3258fa316ca033c7498f468023007c0089487061600840088007003e13b412581c906850086008801f209d0046008864b019e1944749864d003e082c01080310cea0c2c00f80cf06860c545ee93b2806301dc00f84ed20861a0c0e181ad15e5008639780118022007c6fa85570936033c1cb8fdd06164d741a183152171004600f90490496126c06780fd0452357a002c01f0676007c0028f8500a200448e2851309b22da42ce91c7004202249ee80a30126025c03f93d327fe33f4001803100b22ddc440405989b24f7404c907a8063007c7c2859d1102130c1ec84210482105a010c01f0676004400f800502a202247c28051006a062c1f791c509b200349ee80931e960334213824111ed004600f833b062a014402c8035003e0cec1868089000a008430f90db21ba0c5c176831905d60c4c01881350022019c1fc86e1112a01d436288991fda39c43ce81f52401019e00f833b062e0224176831905d60c4c00885fd036208f444140118112137c00c80111a2a16047e2800d019a044c8c585fd098a10642e684bf0212149c1f540318112007c19d805100b2008401a90db21ba0bac18b828f1f8a00140a880310126012494191970046031c06e847d07ed00c600f805100b2471c0de8005006207dc0fa8cb118f231342f28e12806300c40f980811b7e39847098ce88063313c63e8ccd1992177c7094021803e00140448051067601646b08fc5238e0c5c17682eb0626019c3708075017a182c20080310042003403e8895012a3b0409f835f01a7037c7f34095806a10d425f84c12302125467e845903120254162859113a500860288059238e019c002801f06760c5c18c86e11ac2219c09188f9004202741a9403180a201648e38067000a02247e2801f06760c5c17682eb062602f43058469094a018c2088f5504e2460406a80ef006102f6370805100b200d400f833b0112001468a85fd019a219c44a807d017a11a425283d51d86104403140bd90ce01d46b080bd086a125425f84c11d86116467e80950312164416288b8817b04fc760862107b24a3c93e4067803e0cec18c808905ce014402c8035238e019c2c084df031a1734293801902ce0a7c3718239069a03d2033c06700a201648e3801f06760c6400a80050492022418b8fc510ce01f421780bd0691019e00f833b002a022418b82e7000a014402c91c7001a019c9ee926d003e01d42c68081060623a40ad829f0562124c8b0406780ce0b9c00f803502a213640ea8167053e03a40314059803e0162028c01f00a201660028f8480a3007c19d8059024e034418b80d300a218149364051803e0164093833b0112032418b809327ba1364069822500a20d742b0816281a7072c45283ee80a30144761812701a21b84214801f067603241898317001a001433b867f0cf2116c01c80d321be086a028c01f0676022409380c901264f7427084d9062e0b9c1128d1501a200146b0800d00b2108c212841911ee03148ea816302ce064c75b825b025e197c02882d311f61c9c2c68ed7170e2e945788bea824f02ec08c81270a124d7459a8062824f016400f833b0396229418b888080b3007c19d8089024e0324044801f06760c5c17388670232437402c850916e606fc3764059803e0cec044814b043e0c5c4339211267a0e9402c414b88d2132423c83e4825f034c09a40598112007c19d8127019200142b480590492182c0d840598112007c19d81270192087c7e28569025e052c9ee84e1032201641ff842b00da02ea0a5c0110012064494684d70856059c05d811923da2cd486c412f803e46da093c3130eed042622384c2812b43740b3818909b60c0c9f9876e8113007c0028cfe804300842c88074810339842ef8e6680ab38cc0db8e60800b0224040801f067601545f39161062e0014433812703b5015604a801f06760224040801d076a001402a81090dbe1b84021837282131624002801f21c6143c09f801d0d8a16642bc81090dba010c47d812f0c3e05f447e8e910d1a1e5c350412f803e438c02188fb0a1e16642bb813f05b600145c9862711d20a7c8af80390049042691f88f880ab007c02a8866812b007c002805501120204433865f027e00741da801f004223ec46b82048113022400e84c10102007c04a857b021216645718ff91ea64bb43c88e1503ce11bc7b282bb06b223a40b694928213025404490a6812b022400e801f21c6143c04a90d3039e513424992630b31025600e801f21c6143c58980890982)) (q (ReplayFast.packedGroup 6 0x39c01c4035800e00d2014c007005200d672e80190bda39842f18e670096001400086e9000e158462b8e331b7e067412f4029800e397400c804b000a0f645514019809600040028464800300d400080cb000200d4014801918ae01343054001800e011472b8035187e021c1a88e610bfa0e0427e8e67037200048ca405d836a38ca022c007008901360038cff27b2032a01ac0070052013400c805d084e021c1a88f85000a00d4a3a808307d239a429b83f1045d0176003805d0c16017e8e38f8480bb001c014804d003246741118cfe808b00642ce8f848053001c6df8045000e39840148c3f00ba33a406383f519fd01762eb8e12808b001c7c280071b7e00a48e38c3e805706747194029800e068c003801900ea00a4022837b0056395c7618f848057001c2eb829306fe39840438e5c8053001c01580291cae16746c74045800e011400c85d700be1bdc3ac805d1cc20a4c27f81a701da395c6c784fb007a39a452c93a880bb001c1a880070bf201747334019803e001c04780191cc1023e003808f187e33fc659819300ea157c0df8ec31b7e395c0438e5d01960dfc68a93f71cce486c3784087800e18141a84019800e023c61f8cff00ea14cc0e5809319d2032c21383511d86006404340939a2a1ddc3058f2b083e0792047c00719fe175c0de81c31b7e39847098ce91a2a031c30540879cae207c7334075800e3e1403a859d25a101d6003808706a210945e18bc519fe4b448268019216e00f428a860b20324eec260814303a601d426840878086021c03b8084810f00d421280e0810b01d44764083806a07f40de84d702c501d6002804b800e0d42024c007033100de854852b0635002e0058013800a001c1a2400b800e4374871857b0a16167c7fc804116ae0b6c0418c770c0617fc024837b205e2b74025844b089e021457683d103b212ec37286730c5218cc16580370026062498f800b1d4a01d2025c00700920dec81790dd21c615ec7fc808318ee17d42ff86030a16167c5ab808f03ae074c37286730cf6004c019808700964e2c07b935301f6138c3344013800e00dc00981e6811f001c86e90e30af63fe40418c770c0617fc024837b205e00dc0f38b950096004e0e681b3036e004a042c451089e3ff2024c00721ba438c2bd8ff9010631dc2fa85ff0c06142c2cf804116ae0b6c024902f15ba02142278aed07a23ff40e984bb0dca19cc3148633059600dc0c4931f0016039c1398183064a0f0a042c00700924374871857b1ff2020c63b85ff03ce00dc047804b039a06dc51a404b800e43740418c770092438c2bd8ff90bea17fc301850b00822d5c16d8033010e012c84480cc809707440e986e50ce619ec096804b263e008c9118084811f001c86e808318ee00dc02490e30af63fe42ff81e70bea142c2cf8b5701be162407b863b22ca4d4c5ca8bfb0ce6138c0eb808f010e18c49c58378811f07340db82068093012400390dd21c615ec7fc808318ee17fc301850b0b3e01045ab82db08a2113c56e839f15da076404381470dc90126024838a810f001c86e90e3111204a416d803304f221bc195908927fd012600390dd21c615ec7fc808318ee17d4285804116ae0b6c024803300f2458407a80f703ae035c0e986e5010e04b2024c00721ba438c2bd8ff90bea17fc301850b0b3e2d5c16d90b7073e0124a40908900760f141e680ad034249241154083800e4374871857b0a16167c7fc80570d8a0b6c1808189006e020c3bc808f17ea070429a86670ed6079a047c17b04a5020e00380570602062436282db04ee010c5fa8889025a18ac2dc83e280eb139c01180e701ae036c16082728017061400540718a7e29d411d8a3a80db010c4f386d713d501a6370838a80cf001c132816880230044341403980764eea008c0070022154c2ae8cff1f0a058c3cd803905ce0a7a008c00706760042031c1630f3600e403440118aa6157400f81630f36004401c829e803f001c7c24011800e154c12e85290a8e15740b1879b0b3a00e434c8231003a0bc409a821905de09440558585097e007c3028010803f16741ec84c2803b001c67f4011a6fa05d2003c011003e001c06790d30616098c00e401f8022001c03684ed0616018c038801f077d018e185801f0022001c77084db019e01b4276812527e60d0a008c063002201b40678075021601b46af830b00ea01b427680cf02de0c4c033830a80eb0c2c26d8063002201d400684e90126025203ac083003e100c5544063861601b46af80c3003a16542c9818101f213b403a833f05c20b7c04786eb2242018a03ac30b00da357c061801d0b2a024c2c98083019e03dc03a8330812b020c0f4807500c5022683389ce81070c2c044801d0105024e067814f003e0c64155408980da007c2968089000e098a047c0cf224a01d49b94089819e434c041c01f02e901fe10889aa80db01b41854075819e053c00f87b9092607e2036c2d700cf007c1a14059811e1d2c5f04051808626f413089e8809311b483140318a164d5a010c1cb02f207340ad80f10411006668a929e80270c1c51f4011803e126c00880130ca23c040838283061614946e240138042033c148853b0616018c01880cf0042004418591530032126c00f801328ca053c314862f01e2012408c8435089e13b46af81fb048d012615c801c8033) (ReplayFast.packedGroup 6 0x2e607d80590daa02e205bc6d500b102be00992d51d760954232806d13c644ec1d480c30eb900be028802e8113109c836405180261f9c44488ed00aa1b1402c80e101e603ec372848d0112017405c849900f2014498580af13c610141b240af80260a5498a835d0879014600988ed111201e424c805d01f612343f389bd00a2414c182862301be02dc92a89e31faa48e45088533018202bc07340b78eba1d7c38f8767050a19ac0aa8533016d02e600980fb11da0154047824d01721d7c3b3848f139e3da44de8623258d022600980fb091a2224476805501ee023c12680b900c212543af89bd243a1d9c311808881ef004c44488ed00ee109c2af8fae81e7004c07087e7111223b403380f7011e01e42ad80f30e5e1dfc109805c81ef016402a86c5081a03da070c01300b2222447680550d8a119437386e9081e193407c805d047e038442789aa81f301dc81e8213011e03de245836481c3004c02a89e30752193444488ed01c21d0c120805d00ee40f4109808f08524c0c8be40e187520382079c01300aa064c03c8fdd00861f9c08889e30dce10142ad84271f76300434580f881c31cf488740c38e7e443a02ac01309e5013603c808e805f004c017818900b20c14006814f008601344f6801b01f6123431180e124c6349402a92550172278c04782370a0a2c9202ac0130c461d7c3b390670a9101360098043060a003409b868d13ca125402680c3011e109c02a84050996278c20d912b00ba156c97d80fa8187004c1828043081a02e402a875b083e1d0c1f089e2809b003403c808f01721d74797805703ee1a92017c18900b20c14017804c80b3004c151404d80261194016804300f227b44f5808f09160162017c01300da11940c48693018600b403b806f00f20174047840f0a7201540268f2123f200ba061c013060a3c544f540ab881242f2039c49100e6401204ac01317e9024e0678603000d021e0068086811f004c02189de8103004c78692b90dd101c600986e90059019e09c801a80bb004c12f40318bfe1804018404b8702023a022c2f100ce036a01cc013004e0034021830713d500c6043804b06fe0152017c165003d006e0a780310db619340c4916523ce16d42d8903f0d0a15742f98039059e00bc07b80c3003500be00f802f01fa0462018d48f093603d2015c01f003a03448e383f48013004c036804521ba144c00491c5006202ac373802b238500c6036805d006205d202ec013008a144c00481610dd21b9c03880bd0515011601a8031003d002600990dd00120a3c0ac80f3008a00747fc86e90dce1a44012404780262222012c013017a00ac012905511d9011600980f300121a6408180450dd21b9c8538673008e4cf404d84df20c90116009800901e60a3c25686e90dce429c33c80950df21ad4022801303e601741838ace80bb07d466685df1991011600986e70d521ba432f90a70326000402281f701020a8410a820f00ba1ddc0494103802603cc0048513017a1ba414586e681e7144c03680ab26ae05d2004d0dd1fbe03cc00484c104e24c841a7846f0026293a004d0dd1fbe03cc00990db0012144c03690a70c7e215c31d817509c6192c0eb84eb0dce088c9b640f3803a4e6c079935280db004c03640fb802608ba07cc19f0372371a07ac01311d90046319801080cf002c03340f1a5da4d5a076c6830d12193c0964007800e06ca074c00704e90386003817681bb001c0c340db800e076a020c0070081035e0038b1281ab001c18f4025800e0092067c007274d031e00384a28187001c08640bd800e0b6a016c007005902de00381ae8167001c61c40ab800e376a051c0071035028600382568037001c00d409b800e39d204cc00716ad02560038f888127001c63c408f800e32c2046c0071b75022e0038cac810f001c72c4085800e3792041c0071cc502060038cb480eb001c7274063800e0bda02fc00717fd01760038c4c80b7001c6124057800e32e202ac0071cbd01360038e648097001c6214047800e057a022c00703ee32c201ac00721c500ae00394108053488c08e4027800e31da002c141111100060038351000a00041c540199a2a0072006c00700ad00060038f85000e00046df802b000e00a40068081238e009a006c007003233a40148e67043a3b5c3898215048500060038001008e012c01a8045148e3ee4730804d187e406c0068a3a809b001c1c0859d1cad011600c8eb2806b011c0258045037e00d2022c007003200a47508cff19d2399c0008a5307ba39742118045076610b2025c0070052399c0008bc3178a17840408e6b022e06fc2848fb9092e19e433b806327ad011e00380291cce00040c9804b0bc6020472e8fb90732011a025c007032600040258fb900a9012e0038045008f017461f4045800201e41434035800e0dec0148081003233a4733821500f630fc37982428053001c00f80291b7e000467f852b04460e4c5b8906e8053001c01a802900be30fa01cc505046500d60038e61000e0064674808b0e161bf4106804719660234050402980b6009e0648019800e33fc68a80070052031c61f8cb3004e33fc7c2800117862f147338019010200e401a8dbe807308842224035833e0512014c0070052012c0028e5d02a2000423285e30bda399c730851f0a0e00d42b38aa5015202bc0598085207a))) (q (q (ReplayFast.packedGroup 6 0x940b58043001600f45ec802b06da3eec023404b80ee01aa004c00900420126021802d002a011c01b8039002605c407d402180860042004c0410086122c010830f0c921aa4100800b005a005400c8059055a00bc0238401075616dc01480090a4201dc046816b00b901060218036807b0c3c008402d808600b2018c307000100b6016823f00b900b602380f500ee00a60048000804b010c010401d808600ba00dc6db0c9a006c03393831bea27140a68da700b9005e1948f6a800f001c05b80fa800f005c003806d002e019c0a980a30071005e0218072801b004c07d4009860e0102003c04901e900060038001007a002400b808f00ae00340ba801d03ee1814025808a803b001c0068175002a009400380010b1a0124020401780d603440358427002a001c000858f00d6108c00b8fbd00a500260038001003a01ac0048057084e0e3c00a80611a2a00c2004c007003e3b0c76084c100063f7c00484570033010c07a4007800e00d402b805b1766016c0478007005a037400c83810051016e02b806b084e016a016c05700d61804016805b88460522016c0570c02001c01a850f01d2035c03580bd02921dac7a9939b0ae60f2c20c85771da200b401286770cfe25f4018809102763bf44d880c480af0344035402980be077402d4019811607740424007800e0064014800900ea0094038864d009208e407a4029800e052200cc02d000f01d403580070032109c02b808f001a009c76180288033032c68a860e800f01d40358603000e000c00c407580d603442bd93bc80af0f2430086030842015c04740618bb61794041403d83ee017a00cc0cb0032143408f4031819201aa014c0310125001e1cf8007011d004e014804301ea016436a92f7002a010c0178059084a03d404792b9257e0ca495a8fa1006e168c0c4840901560c1400980748053016402480f5091a197c00a86d5004200bc1da8425005200f43ae875f011e150c3b392eb091e062402e903d00c2037c01d848702b900a624686d5099e100400a80f50072008401e808f22e200dc2dd90a50152100404783b501b205740018307063a062401483d9006202ca01ec0210c8e00e41da865f093201e401f803b02ba000c3c5839f073a00f47cb9174803300643054013802601fa039c0130a5d01ae009838a80d3004c4d5405380262782022c0130469010600989ea807b004c9cc403b8026208201cc0130fcd00de00989e28057004c372402580261b9a010c013139d004600989ec801f004c4de400b80260cda002c6450c421a3490290108007004c00184ad096e12c425e80bd001e0f242c98005006a025c09482ef15da04ac44480f5023a08b401d80da800b003c2c9850d079202f47ef859d000a15749c880ed056601cc2fa8633025a3b041b78ef7037a14c2002c013007a16747ef800f0b2602f40028003097a12c425b84ad018e025c0948aed0256063c17580f500d6002c010855f1d81003e00980050006413400f842508423f7c28a803d06ce003c3728bf502e9003e009883910dd001605e80050b3a007c05e80050b3a000c2868593002200d2005c105001d001600980050b2616c480c8003097a12ec2c38097096212dc256812920f604ac361847f003e3f7c760800f11d9001600285950a2a007a002c00300220074002803d0069001600184bd01fe001435d928b05560ba47ad8011032a002c01280d501f500160018005002312f425884b7095a13e4576400581fe000c25e801d006a0f240ca85f5007a1b0c00281cb0092011c07a80cd00a602440d091931e7a425a002c049008e01dc07a40038026021c00883c90a1a164c00285ff017a00ac00180891fbe4e440398633025a3b04034807b1ded00ae0088041008a00d2002c011000a00ac001c0131fbe000c34c86ea80570104002c039002600441e6850d0792021c0a6800500564ddc2ae854b03d60dc4063402b8026053425780af00563b0401b80bf018d00de0a6939120865194087402b802601ec0658d150762031a002c011079a14341e48087000a3b04009855f029a12bc2c983af0c1e02bc0638037039601f405d40059fbe00441e683c9010e004c0a684af096a00ac319862d057203ec2a5912901aa422499e80048057004c22b886e8023004c00f8fdf005610847608087084a0f1c0018699078212fc04c814d0a2a00440ba809d0c120254057c6b70555027600981eb17e90266034801301131a4c372402b8056021c04494710112004c6f581748113004c444801300d2012437240878b3a021c1e4801e810f167404380418132007c02086ea810f167401a80451dbd01ce2ae82b0800710d40018ec080af003406740519ebe45fa017c01300aa23b4444802f002622244768055010e126403c905f139e02bc02e80510182022421385330ab603ec163807300ae02dc71740578026133420289e304aa03ac099809d00ad01ce00988ed111201e424c905f139e4c2c3f380ef00b246b479e86d500e638bc01184052472278a060c013010e0144476888900f200b405cc30700b102be0098087111223b402a806125aa3aec2308255090a13c40574087802622244768055011e103404380fb0172017481e806101be11847f38058810f004c3f388ed010e01b4033852e810f004c4768839232211841b18055011e3fc40988051010d) (ReplayFast.packedGroup 4 0xbc8b18320801b002c006800f00b2004c0028037001203ec040848d002203d497d8047092a487402e4013801600340078461090a001401b800700120164856801101ea005c040400d801603d40048fa1001600342308011002611ac24d80fb0016001401b8007008e00bc20c86410b46016434692fd2005004e004800b0072001401b8047005e417c78e84190066039414b80cc801b3da40044005800a002c0234005808600bc0218005002a00e42058007001203d40838059001a023c8b8875d047e150c02e921d207a50ec24a80df0d9a00ec9bc400d820e01e424c803f1fba046c36680d301f5001600285d700860034003801b01e900160108005011e001c8b8875b1e721d0c20485ad271e0f7c250821100a1002e7958008800b0164010800503de1a342d6800700863ac401c8055007e03d2002c021000a12142ad84970d1a16b400380091e5a062475c861f00161ac418682890031002e003879d0a863cbc21981311e2d00162d6800701f600ac24486210c8a2b84002879f0b121d9c81492bc800b1b1c00240098086011c016800b01f6004c01286470086001c0048019007a0042005c00b0086009400380090032006c0088649007b402404780790051002e0168014801300b400a8009011e012402080192016017400384990402)) (q (ReplayFast.packedGroup 3 0x10c00280070bae3dbc3ad875d0e863cbc46184a1065a40740229331006d000e1da801c800300640218001092a1182000c04308c2010c0178039000a000401484c1086a0cb404d86930b8a131c8fb800f031e028407380631f260404911845501c600240278a4a8003001426080b90002012c007813d0982001c00f8035004e03c40e8802b0006039ca4d400580860012016c0cd00d50096026806a80431094035401b816a01aa00bc0b100d5004e056806a801f0194035400d80de01aa005c0a700d5002632c80a4800b01a400580f50016001401b8009001a19442628013020e292c1ba8493086a487c22f8039008e) (q (ReplayFast.packedGroup 2 0x3ec00280030026006c005801700b200640008007007200dc8b8875d0a860e0c0c49407004603ac006811880130014001801b002e027c02c8001000e00dc8b8875b0eba1d0c2a18f2f0f9645f2001c059000e010c0048011000610c400a40038006003c02a4009800601540048015001f0084016400980b2) (ReplayFast.packedGroup 0 0x80590032009401840018012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28497 : (runProg 6 (evenMask 217) (s28497,get4 s28497 0) p28497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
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
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h24 h48 h70 h78 h88 h92 h93 h112 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u15 := (R u48 (R u16 (R u14 Z781 14) 16) 48)
  have u12 := (R u48 (R u16 (R u14 Z790 14) 16) 48)
  have u8 := (R u48 (R u16 (R u14 Z792 14) 16) 48)
  have u32 := (R u48 (R u16 (R u14 Z793 14) 16) 48)
  have u86 := (R u22 Z1095 22)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u48 (R u45 (R u14 Z2333 14) 45) 48)
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28497 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4252 u15 15),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1148,(R Z5291 u15 15),Z1148,Z1148⟩,⟨Z2049,(R Z6725 u70 70),Z2049,Z2049⟩,⟨Z2878,Z7628,Z2878,Z2878⟩⟩,⟨⟨Z189,(R (R Z4768 u8 8) u15 15),Z189,Z189⟩,⟨Z1327,(R (R Z5615 u32 32) u126 126),Z1327,Z1327⟩,⟨(R u107 Z2241 107),(R (R Z6961 u70 70) u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3099,Z7835,Z3099,Z3099⟩⟩,⟨⟨(R u107 Z542 107),(R Z4939 u12 12),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u22 (R u14 Z1536 14) 22),(R Z6042 u70 70),(R u22 (R u14 Z1536 14) 22),(R u22 (R u14 Z1536 14) 22)⟩,⟨(R u49 Z2530 49),Z7213,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3417⟩,⟨⟨Z979,(R Z5046 u12 12),Z979,Z979⟩,⟨Z1853,Z6382,Z1853,Z1853⟩,⟨(R u113 Z2720 113),(R Z7449 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4408,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1186,(R Z5330 u32 32),Z1186,Z1186⟩,⟨Z2087,Z6805,Z2087,Z2087⟩,⟨Z2958,Z7723,Z2958,Z2958⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R Z4796 u8 8),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R Z1357 u92 92),(R Z5705 u126 126),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2309 45),(R Z6991 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3179 u46 46)⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4978 u12 12),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1607,(R Z6100 u70 70),Z1607,Z1607⟩,⟨(R u113 Z2603 113),Z7246,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3566⟩,⟨⟨(R u24 Z996 24),(R Z5205 u15 15),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1887,Z6502,Z1887,Z1887⟩,⟨(R (R Z2786 u86 86) u126 126),Z7481,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩,Z3884⟩⟩,⟨⟨⟨Z88,(R Z4580 u32 32),Z88,Z88⟩,⟨(R u24 (R u22 Z1214 22) 24),(R Z5381 u32 32),(R u24 (R u22 Z1214 22) 24),(R u24 (R u22 Z1214 22) 24)⟩,⟨(R Z2176 u46 46),Z6853,(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨(R Z2998 u126 126),(R Z7757 u92 92),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z350,(R (R Z4861 u8 8) u32 32),Z350,Z350⟩,⟨Z1412,(R (R Z5772 u32 32) u126 126),Z1412,Z1412⟩,⟨(R u109 Z2360 109),(R Z7021 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3262⟩,⟨⟨(R Z774 u80 80),(R Z4998 u12 12),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1675 u80 80) u88 88),Z6220,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨Z2651,Z7289,Z2651,Z2651⟩,Z3677⟩,⟨⟨Z1025,(R Z5239 u15 15),Z1025,Z1025⟩,⟨Z1970,Z6582,Z1970,Z1970⟩,⟨Z2828,Z7538,Z2828,Z2828⟩,(R Z4092 u12 12)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R Z4724 u126 126),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1310,Z5414,Z1310,Z1310⟩,⟨(R u43 Z2214 43),(R Z6915 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3063,Z7787,Z3063,Z3063⟩⟩,⟨⟨(R u14 Z478 14),(R Z4902 u8 8),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1499 93),(R Z5862 u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2511 113),Z7098,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3308⟩,⟨⟨(R Z931 u86 86),(R (R Z5027 u12 12) u126 126),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1775,Z6330,Z1775,Z1775⟩,⟨Z2674,Z7421,Z2674,Z2674⟩,Z3761⟩,⟨⟨(R u22 Z1100 22),(R (R Z5269 u15 15) u32 32),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R Z2018 u47 47),Z6674,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u24 Z2849 24),(R Z7595 u92 92),(R u24 Z2849 24),(R u24 Z2849 24)⟩,(R Z4204 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4280,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1152 24),(R Z5297 u15 15),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u48 Z2054 48),Z6758,(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨(R Z2888 u88 88),Z7632,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z193,(R (R (R Z4774 u8 8) u15 15) u32 32),Z193,Z193⟩,⟨Z1339,Z5639,Z1339,Z1339⟩,⟨(R u43 Z2245 43),(R Z6966 u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3103 u92 92),Z7843,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4948 u12 12),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1546 93),(R Z6052 u70 70),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u113 Z2552 113),Z7218,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3503⟩,⟨⟨Z983,(R (R Z5054 u12 12) u126 126),Z983,Z983⟩,⟨Z1867,Z6394,Z1867,Z1867⟩,⟨Z2734,Z7454,Z2734,Z2734⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4484,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1190,(R Z5342 u32 32),Z1190,Z1190⟩,⟨(R Z2096 u112 112),Z6832,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2975,Z7727,Z2975,Z2975⟩⟩,⟨⟨Z330,(R Z4823 u8 8),Z330,Z330⟩,⟨Z1362,(R Z5757 u32 32),Z1362,Z1362⟩,⟨(R u109 Z2315 109),(R (R Z6999 u70 70) u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3211⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4983 u12 12),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1611 93),Z6134,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2613 113),(R Z7253 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3583⟩,⟨⟨(R u24 Z1000 24),(R Z5223 u15 15),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u45 Z1892 45),Z6532,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2797,Z7486,Z2797,Z2797⟩,(R (R Z4010 u8 8) u32 32)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4588 u32 32),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1278,Z5390,Z1278,Z1278⟩,⟨Z2195,Z6879,Z2195,Z2195⟩,⟨(R u43 Z3018 43),(R Z7764 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z4866 u8 8) u32 32) u126 126),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1428,(R (R Z5777 u32 32) u126 126),Z1428,Z1428⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7027 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3266⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5012 u12 12) u32 32),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6298,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2660,Z7402,Z2660,Z2660⟩,Z3684⟩,⟨⟨(R Z1038 u88 88),(R Z5244 u15 15),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1981,Z6592,Z1981,Z1981⟩,⟨Z2833,Z7557,Z2833,Z2833⟩,(R Z4106 u12 12)⟩⟩,⟨⟨⟨Z174,(R (R Z4737 u8 8) u12 12),Z174,Z174⟩,⟨Z1314,(R Z5511 u32 32),Z1314,Z1314⟩,⟨(R u107 Z2227 107),(R Z6935 u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3073,Z7792,Z3073,Z3073⟩⟩,⟨⟨Z495,(R (R Z4924 u12 12) u15 15),Z495,Z495⟩,⟨(R u93 Z1504 93),(R Z5872 u126 126),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u113 Z2515 113),Z7141,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R (R Z3316 u112 112) u126 126)⟩,⟨⟨Z936,(R Z5032 u12 12),Z936,Z936⟩,⟨Z1782,Z6338,Z1782,Z1782⟩,⟨Z2678,Z7436,Z2678,Z2678⟩,Z3793⟩,⟨⟨(R u22 Z1104 22),(R (R Z5274 u15 15) u32 32),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z2026,Z6690,Z2026,Z2026⟩,⟨(R u24 Z2856 24),Z7600,(R u24 Z2856 24),(R u24 Z2856 24)⟩,(R (R Z4216 u15 15) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4310,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1156 24),(R Z5302 u15 15),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u48 Z2066 48),Z6784,(R u48 Z2066 48),(R u48 Z2066 48)⟩,⟨(R Z2892 u88 88),(R Z7693 u92 92),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4778 u8 8) u15 15),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1343,(R Z5650 u126 126),Z1343,Z1343⟩,⟨(R u107 Z2270 107),(R Z6970 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3145 109),Z7852,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4966 u12 12),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R (R Z1593 u15 15) u29 29) u32 32),(R Z6066 u70 70),(R (R (R Z1593 u15 15) u29 29) u32 32),(R (R (R Z1593 u15 15) u29 29) u32 32)⟩,⟨(R u113 Z2556 113),Z7225,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3533⟩,⟨⟨Z988,(R Z5195 u15 15),Z988,Z988⟩,⟨Z1876,Z6414,Z1876,Z1876⟩,⟨(R u22 Z2754 22),Z7458,(R u22 Z2754 22),(R u22 Z2754 22)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4554 u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1194,Z5355,Z1194,Z1194⟩,⟨(R Z2101 u112 112),Z6836,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2987,(R Z7736 u92 92),Z2987,Z2987⟩⟩,⟨⟨Z334,(R Z4830 u8 8),Z334,Z334⟩,⟨Z1385,(R Z5762 u32 32),Z1385,Z1385⟩,⟨(R u109 Z2321 109),(R Z7004 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3235 u47 47)⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R Z4988 u12 12),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨Z1616,Z6178,Z1616,Z1616⟩,⟨Z2626,Z7268,Z2626,Z2626⟩,Z3620⟩,⟨⟨Z1004,(R Z5229 u15 15),Z1004,Z1004⟩,⟨(R u109 Z1931 109),(R Z6550 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2815,(R Z7522 u92 92),Z2815,Z2815⟩,(R Z4068 u12 12)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4616 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1287 93),Z5397,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2201,(R Z6902 u70 70),Z2201,Z2201⟩,⟨(R u107 Z3035 107),Z7775,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(R (R Z4874 u8 8) u126 126),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R (R Z1438 u12 12) u32 32),(R Z5785 u32 32),(R (R Z1438 u12 12) u32 32),(R (R Z1438 u12 12) u32 32)⟩,⟨(R u49 Z2490 49),(R Z7033 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u48 Z3272 48)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5017 u12 12) u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1742,(R Z6310 u92 92),Z1742,Z1742⟩,⟨Z2664,Z7408,Z2664,Z2664⟩,Z3710⟩,⟨⟨(R u93 Z1082 93),(R Z5249 u15 15),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1991 u70 70),Z6600,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2837,(R Z7578 u92 92),Z2837,Z2837⟩,(R (R Z4116 u12 12) u126 126)⟩⟩,⟨⟨⟨Z179,(R (R Z4742 u8 8) u12 12),Z179,Z179⟩,⟨Z1318,(R Z5544 u32 32),Z1318,Z1318⟩,⟨(R u107 Z2232 107),(R Z6941 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3078,Z7805,Z3078,Z3078⟩⟩,⟨⟨Z505,(R (R Z4929 u12 12) u15 15),Z505,Z505⟩,⟨(R u93 Z1510 93),Z5978,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u113 Z2519 113),Z7189,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3351⟩,⟨⟨Z959,(R Z5036 u12 12),Z959,Z959⟩,⟨(R u107 Z1819 107),Z6350,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2682 49),Z7440,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3800⟩,⟨⟨(R u24 (R u22 Z1108 22) 24),(R Z5281 u15 15),(R u24 (R u22 Z1108 22) 24),(R u24 (R u22 Z1108 22) 24)⟩,⟨Z2034,Z6698,Z2034,Z2034⟩,⟨Z2861,Z7604,Z2861,Z2861⟩,(R Z4232 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4382 u32 32),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1161,(R (R Z5310 u15 15) u126 126),Z1161,Z1161⟩,⟨Z2079,Z6792,Z2079,Z2079⟩,⟨(R u113 Z2928 113),Z7703,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4783 u8 8) u15 15),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1353,(R Z5668 u32 32),Z1353,Z1353⟩,⟨(R u107 Z2277 107),(R Z6986 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3169⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4973 u12 12),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1602 93),(R Z6086 u70 70),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u49 Z2576 49),Z7241,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3553⟩,⟨⟨Z992,(R Z5200 u15 15),Z992,Z992⟩,⟨Z1882,Z6434,Z1882,Z1882⟩,⟨(R (R Z2782 u86 86) u126 126),Z7472,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4564 u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1198 u88 88),(R Z5376 u32 32),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6849,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2994 u126 126),(R Z7744 u92 92),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z344,(R Z4841 u8 8),Z344,Z344⟩,⟨(R Z1408 u92 92),(R Z5767 u32 32),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2325 109),(R Z7008 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3255⟩,⟨⟨Z761,(R Z4993 u12 12),Z761,Z761⟩,⟨Z1655,Z6208,Z1655,Z1655⟩,⟨Z2647,Z7283,Z2647,Z2647⟩,Z3641⟩,⟨⟨(R u24 Z1008 24),(R Z5234 u15 15),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1956,(R Z6562 u92 92),Z1956,Z1956⟩,⟨Z2820,(R Z7530 u92 92),Z2820,Z2820⟩,(R Z4076 u12 12)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4648,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1304,Z5405,Z1304,Z1304⟩,⟨Z2205,(R Z6908 u70 70),Z2205,Z2205⟩,⟨(R u107 Z3044 107),Z7781,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4898 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1495 93),Z5857,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2507 113),Z7071,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u48 Z3281 48)⟩,⟨⟨Z923,(R Z5022 u12 12),Z923,Z923⟩,⟨Z1769,Z6318,Z1769,Z1769⟩,⟨Z2670,(R Z7413 u92 92),Z2670,Z2670⟩,Z3756⟩,⟨⟨(R u24 (R u22 Z1096 22) 24),(R Z5255 u15 15),(R u24 (R u22 Z1096 22) 24),(R u24 (R u22 Z1096 22) 24)⟩,⟨(R Z1995 u70 70),Z6626,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2841,Z7584,Z2841,Z2841⟩,(R Z4192 u15 15)⟩⟩,⟨⟨⟨Z185,(R (R Z4747 u8 8) u12 12),Z185,Z185⟩,⟨Z1322,(R (R Z5549 u32 32) u126 126),Z1322,Z1322⟩,⟨(R u107 Z2237 107),(R Z6950 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3089,Z7821,Z3089,Z3089⟩⟩,⟨⟨Z509,(R (R Z4934 u12 12) u15 15),Z509,Z509⟩,⟨(R u93 Z1516 93),Z5996,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u49 Z2523 49),Z7196,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3382⟩,⟨⟨Z969,(R Z5041 u12 12),Z969,Z969⟩,⟨Z1833,Z6366,Z1833,Z1833⟩,⟨(R u113 Z2713 113),(R Z7444 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3826⟩,⟨⟨(R u22 Z1112 22),(R Z5286 u15 15),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2044,(R Z6714 u70 70),Z2044,Z2044⟩,⟨Z2871,Z7617,Z2871,Z2871⟩,(R Z4244 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4262,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z1149 24),(R Z5292 u15 15),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2050,(R Z6727 u70 70),Z2050,Z2050⟩,⟨Z2880,Z7629,Z2880,Z2880⟩⟩,⟨⟨Z190,(R (R Z4770 u8 8) u15 15),Z190,Z190⟩,⟨Z1332,(R Z5616 u32 32),Z1332,Z1332⟩,⟨Z2242,(R Z6962 u70 70),Z2242,Z2242⟩,⟨(R Z3100 u92 92),Z7837,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4940 u12 12),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u22 Z1537 22),(R Z6044 u70 70),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u113 Z2549 113),Z7214,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3458⟩,⟨⟨Z980,(R Z5051 u12 12),Z980,Z980⟩,⟨Z1856,Z6384,Z1856,Z1856⟩,⟨(R u113 Z2725 113),(R Z7450 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4422,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1187,Z5333,Z1187,Z1187⟩,⟨Z2088,Z6807,Z2088,Z2088⟩,⟨Z2959,Z7724,Z2959,Z2959⟩⟩,⟨⟨(R (R Z324 u8 8) u15 15),(R (R Z4797 u8 8) u126 126),(R (R Z324 u8 8) u15 15),(R (R Z324 u8 8) u15 15)⟩,⟨(R Z1359 u92 92),(R Z5753 u32 32),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2311 45),(R (R Z6992 u70 70) u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3181 u46 46)⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4979 u12 12),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1608,Z6110,Z1608,Z1608⟩,⟨(R u113 Z2604 113),Z7247,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3570⟩,⟨⟨Z997,(R (R Z5206 u15 15) u126 126),Z997,Z997⟩,⟨Z1888,Z6518,Z1888,Z1888⟩,⟨Z2787,Z7482,Z2787,Z2787⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4582 u32 32) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u32 32),Z5382,(R (R u24 (R Z1226 u8 8) 24) u32 32),(R (R u24 (R Z1226 u8 8) 24) u32 32)⟩,⟨(R Z2177 u46 46),Z6855,(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨Z2999,(R Z7759 u92 92),Z2999,Z2999⟩⟩,⟨⟨Z351,(R (R Z4862 u8 8) u32 32),Z351,Z351⟩,⟨Z1415,(R Z5773 u32 32),Z1415,Z1415⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R Z7023 u70 70),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,Z3263⟩,⟨⟨(R Z775 u80 80),(R Z4999 u12 12),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),Z6226,(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨Z2653,Z7398,Z2653,Z2653⟩,Z3680⟩,⟨⟨Z1031,(R Z5240 u15 15),Z1031,Z1031⟩,⟨Z1972,Z6586,Z1972,Z1972⟩,⟨Z2830,Z7543,Z2830,Z2830⟩,(R Z4096 u12 12)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z4728,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1311,(R Z5415 u126 126),Z1311,Z1311⟩,⟨(R u43 Z2222 43),(R Z6916 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3065,Z7788,Z3065,Z3065⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4903 u8 8) u126 126),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1500 93),(R Z5869 u126 126),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u113 Z2512 113),Z7124,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R (R Z3311 u112 112) u126 126)⟩,⟨⟨(R Z932 u86 86),(R Z5028 u12 12),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1779,Z6332,Z1779,Z1779⟩,⟨Z2675,Z7422,Z2675,Z2675⟩,Z3762⟩,⟨⟨(R u22 Z1101 22),(R (R Z5270 u15 15) u32 32),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R Z2020 u47 47),Z6682,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u24 Z2850 24),(R Z7596 u92 92),(R u24 Z2850 24),(R u24 Z2850 24)⟩,(R Z4206 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4300,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1153 24),(R Z5299 u15 15),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u48 Z2057 48),Z6760,(R u48 Z2057 48),(R u48 Z2057 48)⟩,⟨(R Z2889 u88 88),(R Z7688 u92 92),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z194,(R (R Z4775 u8 8) u15 15),Z194,Z194⟩,⟨Z1340,Z5647,Z1340,Z1340⟩,⟨(R u48 (R u43 Z2247 43) 48),(R Z6967 u70 70),(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,⟨(R Z3104 u92 92),Z7844,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4949 u12 12),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1571 u78 78) u86 86) u126 126),(R Z6058 u70 70),(R (R (R Z1571 u78 78) u86 86) u126 126),(R (R (R Z1571 u78 78) u86 86) u126 126)⟩,⟨(R u113 Z2553 113),Z7220,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3505⟩,⟨⟨Z984,(R Z5055 u12 12),Z984,Z984⟩,⟨Z1869,Z6398,Z1869,Z1869⟩,⟨Z2748,Z7455,Z2748,Z2748⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4502,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1191,(R Z5350 u126 126),Z1191,Z1191⟩,⟨(R Z2097 u112 112),Z6833,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2976,Z7728,Z2976,Z2976⟩⟩,⟨⟨Z331,(R (R Z4824 u8 8) u126 126),Z331,Z331⟩,⟨Z1364,(R Z5758 u32 32),Z1364,Z1364⟩,⟨(R u109 Z2316 109),(R (R Z7000 u70 70) u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3220⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4984 u12 12),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1612 93),Z6138,(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u113 Z2614 113),(R Z7255 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3609⟩,⟨⟨(R u24 Z1001 24),(R (R Z5225 u15 15) u32 32),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u109 Z1918 109),(R Z6534 u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2801,Z7488,Z2801,Z2801⟩,(R (R Z4012 u8 8) u32 32)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4592,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1280 u29 29),Z5391,(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨Z2197,Z6880,Z2197,Z2197⟩,⟨(R u107 Z3028 107),(R Z7765 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z4867 u8 8) u32 32),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R (R Z1434 u12 12) u32 32),(R Z5778 u32 32),(R (R Z1434 u12 12) u32 32),(R (R Z1434 u12 12) u32 32)⟩,⟨(R u48 (R u16 Z2453 16) 48),(R Z7030 u70 70),(R u48 (R u16 Z2453 16) 48),(R u48 (R u16 Z2453 16) 48)⟩,(R u48 Z3267 48)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5013 u12 12) u32 32),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6300,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2661,Z7405,Z2661,Z2661⟩,Z3686⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R (R Z5245 u15 15) u126 126),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1983,Z6594,Z1983,Z1983⟩,⟨Z2834,Z7562,Z2834,Z2834⟩,(R Z4108 u12 12)⟩⟩,⟨⟨⟨Z175,(R (R Z4738 u8 8) u12 12),Z175,Z175⟩,⟨Z1315,Z5513,Z1315,Z1315⟩,⟨(R u107 Z2228 107),(R (R Z6936 u70 70) u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3074,Z7793,Z3074,Z3074⟩⟩,⟨⟨Z499,(R (R Z4925 u12 12) u15 15),Z499,Z499⟩,⟨(R u93 Z1506 93),Z5964,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u113 Z2516 113),Z7142,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3324⟩,⟨⟨Z941,(R Z5033 u12 12),Z941,Z941⟩,⟨(R u43 Z1789 43),Z6342,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2679,Z7437,Z2679,Z2679⟩,Z3794⟩,⟨⟨(R u22 Z1105 22),(R (R (R Z5275 u15 15) u32 32) u126 126),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2028,Z6692,Z2028,Z2028⟩,⟨(R u24 Z2858 24),Z7601,(R u24 Z2858 24),(R u24 Z2858 24)⟩,(R Z4220 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4374,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1157 24),(R Z5307 u15 15),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R Z2072 u8 8),Z6787,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R u49 Z2902 49),(R Z7695 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4780 u8 8) u15 15),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1350,Z5651,Z1350,Z1350⟩,⟨(R u107 Z2271 107),(R (R Z6982 u70 70) u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z559,(R Z4967 u12 12),Z559,Z559⟩,⟨(R u93 Z1599 93),(R Z6068 u70 70),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u113 Z2557 113),Z7226,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3545⟩,⟨⟨Z989,(R Z5196 u15 15),Z989,Z989⟩,⟨Z1877,Z6416,Z1877,Z1877⟩,⟨Z2763,Z7459,Z2763,Z2763⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4556 u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1195 u88 88),Z5360,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6839 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2988,(R Z7737 u92 92),Z2988,Z2988⟩⟩,⟨⟨Z335,(R Z4835 u8 8),Z335,Z335⟩,⟨Z1403,(R Z5764 u32 32),Z1403,Z1403⟩,⟨(R u109 Z2322 109),(R Z7005 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3236 u47 47)⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R (R Z4989 u12 12) u126 126),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1617,Z6182,Z1617,Z1617⟩,⟨Z2628,Z7270,Z2628,Z2628⟩,Z3633⟩,⟨⟨Z1005,(R Z5231 u15 15),Z1005,Z1005⟩,⟨Z1939,(R Z6552 u92 92),Z1939,Z1939⟩,⟨Z2817,(R Z7525 u92 92),Z2817,Z2817⟩,(R Z4070 u12 12)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4624,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1290,Z5399,Z1290,Z1290⟩,⟨Z2202,(R Z6904 u70 70),Z2202,Z2202⟩,⟨(R u107 Z3037 107),Z7776,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z406,(R Z4879 u8 8),Z406,Z406⟩,⟨(R (R Z1439 u12 12) u32 32),(R (R Z5786 u32 32) u126 126),(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,⟨(R u49 Z2496 49),(R Z7035 u70 70),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3275⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5018 u12 12) u32 32),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1754,(R Z6312 u92 92),Z1754,Z1754⟩,⟨Z2665,Z7409,Z2665,Z2665⟩,Z3713⟩,⟨⟨(R u93 Z1083 93),(R Z5250 u15 15),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1992 u70 70),Z6610,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2838,Z7581,Z2838,Z2838⟩,(R Z4118 u12 12)⟩⟩,⟨⟨⟨Z180,(R (R Z4743 u8 8) u12 12),Z180,Z180⟩,⟨Z1319,(R Z5545 u32 32),Z1319,Z1319⟩,⟨(R u107 Z2233 107),(R Z6942 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3079,Z7813,Z3079,Z3079⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4930 u12 12) u15 15),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1513 93),(R Z5990 u92 92),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u113 Z2520 113),Z7191,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3353⟩,⟨⟨Z960,(R Z5038 u12 12),Z960,Z960⟩,⟨(R u107 Z1827 107),Z6358,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2694 49),Z7441,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3818⟩,⟨⟨(R u24 (R u22 Z1109 22) 24),(R Z5282 u15 15),(R u24 (R u22 Z1109 22) 24),(R u24 (R u22 Z1109 22) 24)⟩,⟨Z2038,Z6700,Z2038,Z2038⟩,⟨Z2867,Z7608,Z2867,Z2867⟩,(R Z4238 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4384 u32 32),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1165,(R Z5311 u15 15),Z1165,Z1165⟩,⟨Z2081,(R Z6796 u92 92),Z2081,Z2081⟩,⟨(R u113 Z2937 113),Z7708,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z244 u70 70),(R Z4785 u8 8),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1354 u92 92),(R Z5669 u32 32),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2278 107),(R Z6987 u70 70),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3171⟩,⟨⟨(R Z613 u80 80),(R Z4975 u12 12),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1603,(R Z6092 u70 70),Z1603,Z1603⟩,⟨(R u49 Z2579 49),Z7242,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3555⟩,⟨⟨Z993,(R Z5201 u15 15),Z993,Z993⟩,⟨Z1884,Z6442,Z1884,Z1884⟩,⟨(R Z2783 u86 86),Z7477,(R Z2783 u86 86),(R Z2783 u86 86)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4568 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R u22 Z1202 22) 24),(R Z5378 u32 32),(R u24 (R u22 Z1202 22) 24),(R u24 (R u22 Z1202 22) 24)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6850,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2995 u126 126),(R Z7750 u92 92),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z346,(R Z4846 u8 8),Z346,Z346⟩,⟨(R Z1409 u92 92),(R Z5768 u32 32),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2326 109),(R Z7010 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3258⟩,⟨⟨Z764,(R Z4994 u12 12),Z764,Z764⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),Z6212,(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨Z2648,Z7284,Z2648,Z2648⟩,Z3654⟩,⟨⟨Z1009,(R Z5235 u15 15),Z1009,Z1009⟩,⟨Z1959,(R Z6568 u92 92),Z1959,Z1959⟩,⟨Z2821,Z7531,Z2821,Z2821⟩,(R (R Z4082 u12 12) u32 32)⟩⟩,⟨⟨⟨Z141,Z4712,Z141,Z141⟩,⟨Z1307,Z5407,Z1307,Z1307⟩,⟨Z2206,(R Z6910 u70 70),Z2206,Z2206⟩,⟨(R u107 Z3045 107),Z7782,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4899 u8 8) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1496 93),(R Z5858 u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2508 113),Z7073,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3295⟩,⟨⟨Z924,(R Z5023 u12 12),Z924,Z924⟩,⟨Z1771,Z6322,Z1771,Z1771⟩,⟨Z2671,Z7414,Z2671,Z2671⟩,Z3758⟩,⟨⟨(R u24 (R u22 Z1097 22) 24),(R (R Z5256 u15 15) u126 126),(R u24 (R u22 Z1097 22) 24),(R u24 (R u22 Z1097 22) 24)⟩,⟨Z1996,Z6628,Z1996,Z1996⟩,⟨(R u24 Z2844 24),Z7586,(R u24 Z2844 24),(R u24 Z2844 24)⟩,(R Z4198 u15 15)⟩⟩,⟨⟨⟨Z186,(R (R Z4748 u8 8) u12 12),Z186,Z186⟩,⟨Z1323,(R Z5550 u32 32),Z1323,Z1323⟩,⟨(R u107 Z2238 107),(R Z6954 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3090,Z7828,Z3090,Z3090⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4935 u12 12) u15 15) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1517 93),Z6010,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u49 Z2524 49),Z7198,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3386⟩,⟨⟨Z970,(R Z5043 u12 12),Z970,Z970⟩,⟨Z1837,Z6368,Z1837,Z1837⟩,⟨(R u113 Z2714 113),(R Z7446 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3829⟩,⟨⟨(R u22 Z1114 22),(R Z5288 u15 15),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2046,(R Z6716 u70 70),Z2046,Z2046⟩,⟨Z2872,Z7619,Z2872,Z2872⟩,(R (R Z4246 u15 15) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4266,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1150 24),(R Z5295 u15 15),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨(R u48 Z2051 48),Z6739,(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨Z2883,Z7630,Z2883,Z2883⟩⟩,⟨⟨Z191,(R (R Z4771 u8 8) u15 15),Z191,Z191⟩,⟨Z1333,(R Z5630 u126 126),Z1333,Z1333⟩,⟨(R u48 (R u43 Z2243 43) 48),(R Z6963 u70 70),(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,⟨(R Z3101 u92 92),Z7838,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4942 u12 12) u32 32),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u14 Z1538 14),(R Z6046 u70 70),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u113 Z2550 113),Z7216,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3498⟩,⟨⟨Z981,(R (R Z5052 u12 12) u126 126),Z981,Z981⟩,⟨Z1862,Z6386,Z1862,Z1862⟩,⟨(R u113 Z2726 113),(R Z7451 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3861⟩⟩,⟨⟨⟨Z35,(R Z4474 u32 32),Z35,Z35⟩,⟨Z1188,Z5336,Z1188,Z1188⟩,⟨Z2091,Z6809,Z2091,Z2091⟩,⟨Z2962,Z7725,Z2962,Z2962⟩⟩,⟨⟨Z328,(R Z4798 u8 8),Z328,Z328⟩,⟨Z1360,(R Z5754 u32 32),Z1360,Z1360⟩,⟨(R u109 Z2313 109),(R (R Z6995 u70 70) u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3182 u46 46)⟩,⟨⟨(R u109 Z657 109),(R (R Z4981 u12 12) u32 32),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1609 93),Z6114,(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u113 Z2605 113),(R Z7248 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3575⟩,⟨⟨Z998,(R Z5207 u15 15),Z998,Z998⟩,⟨Z1889,Z6520,Z1889,Z1889⟩,⟨Z2795,Z7484,Z2795,Z2795⟩,(R (R Z3976 u8 8) u12 12)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4584 u32 32) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1254,Z5384,Z1254,Z1254⟩,⟨(R Z2178 u46 46),Z6867,(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨(R u43 Z3005 43),(R Z7760 u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z352,(R (R Z4864 u8 8) u32 32),Z352,Z352⟩,⟨Z1417,(R Z5775 u32 32),Z1417,Z1417⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7025 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3264⟩,⟨⟨Z776,(R (R Z5000 u12 12) u126 126),Z776,Z776⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),Z6294,(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨Z2654,Z7400,Z2654,Z2654⟩,Z3682⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z5241 u15 15),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1975,Z6588,Z1975,Z1975⟩,⟨Z2831,Z7545,Z2831,Z2831⟩,(R Z4098 u12 12)⟩⟩,⟨⟨⟨Z172,(R Z4732 u126 126),Z172,Z172⟩,⟨Z1312,Z5416,Z1312,Z1312⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z6932 u70 70),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z3067,Z7790,Z3067,Z3067⟩⟩,⟨⟨Z488,(R (R Z4921 u12 12) u15 15),Z488,Z488⟩,⟨(R u93 Z1501 93),Z5870,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u113 Z2513 113),Z7138,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R (R Z3313 u112 112) u126 126)⟩,⟨⟨Z933,(R Z5029 u12 12),Z933,Z933⟩,⟨Z1780,Z6334,Z1780,Z1780⟩,⟨Z2676,(R Z7434 u92 92),Z2676,Z2676⟩,Z3763⟩,⟨⟨(R u22 Z1102 22),(R (R Z5271 u15 15) u32 32),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R Z2021 u47 47),Z6686,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u24 Z2853 24),Z7598,(R u24 Z2853 24),(R u24 Z2853 24)⟩,(R Z4208 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4302,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1154 24),(R Z5300 u15 15),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u48 Z2060 48),Z6779,(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨(R Z2890 u88 88),(R Z7691 u92 92),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4776 u8 8) u15 15),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1341,(R Z5648 u126 126),Z1341,Z1341⟩,⟨(R u48 (R u43 Z2248 43) 48),(R Z6968 u70 70),(R u48 (R u43 Z2248 43) 48),(R u48 (R u43 Z2248 43) 48)⟩,⟨(R u45 Z3108 45),Z7845,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4950 u12 12) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1572,(R (R Z6062 u70 70) u92 92),Z1572,Z1572⟩,⟨(R u113 Z2554 113),Z7222,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3506⟩,⟨⟨Z985,(R (R Z5056 u12 12) u126 126),Z985,Z985⟩,⟨Z1873,Z6406,Z1873,Z1873⟩,⟨(R u22 Z2749 22),Z7456,(R u22 Z2749 22),(R u22 Z2749 22)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4506 u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1192,Z5351,Z1192,Z1192⟩,⟨(R Z2099 u112 112),Z6834,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2982,Z7729,Z2982,Z2982⟩⟩,⟨⟨Z332,(R Z4825 u8 8),Z332,Z332⟩,⟨Z1365,(R (R Z5759 u32 32) u126 126),Z1365,Z1365⟩,⟨(R u109 Z2317 109),(R Z7002 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3232 u47 47)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4985 u12 12),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1613 93),Z6154,(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u113 Z2616 113),(R Z7256 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3610⟩,⟨⟨(R u24 Z1002 24),(R Z5226 u15 15),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u109 Z1924 109),(R Z6538 u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2807,Z7492,Z2807,Z2807⟩,(R (R Z4054 u12 12) u15 15)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4596,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1281 93),(R Z5395 u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2199,(R Z6892 u70 70),Z2199,Z2199⟩,⟨(R u107 Z3031 107),(R Z7768 u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R Z4868 u8 8),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R Z1435 u32 32),(R Z5783 u32 32),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u48 (R u16 Z2455 16) 48),(R Z7031 u70 70),(R u48 (R u16 Z2455 16) 48),(R u48 (R u16 Z2455 16) 48)⟩,Z3269⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5014 u12 12) u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6306,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2662,Z7406,Z2662,Z2662⟩,Z3690⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R Z5246 u15 15),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1986,Z6596,Z1986,Z1986⟩,⟨Z2835,Z7563,Z2835,Z2835⟩,(R Z4112 u12 12)⟩⟩,⟨⟨⟨Z176,(R (R Z4739 u8 8) u12 12),Z176,Z176⟩,⟨Z1316,(R Z5522 u32 32),Z1316,Z1316⟩,⟨(R u107 Z2229 107),(R Z6937 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3075,Z7795,Z3075,Z3075⟩⟩,⟨⟨Z500,(R (R (R Z4927 u12 12) u15 15) u32 32),Z500,Z500⟩,⟨(R u93 Z1507 93),Z5970,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u113 Z2517 113),Z7144,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3325⟩,⟨⟨Z957,(R (R Z5034 u12 12) u126 126),Z957,Z957⟩,⟨(R u107 Z1815 107),Z6346,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2680,Z7438,Z2680,Z2680⟩,Z3795⟩,⟨⟨(R u24 (R u22 Z1106 22) 24),(R (R Z5276 u15 15) u32 32),(R u24 (R u22 Z1106 22) 24),(R u24 (R u22 Z1106 22) 24)⟩,⟨Z2029,Z6694,Z2029,Z2029⟩,⟨(R u24 Z2859 24),Z7602,(R u24 Z2859 24),(R u24 Z2859 24)⟩,(R Z4224 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4375,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1158 24),(R (R Z5308 u15 15) u126 126),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2076,Z6788,Z2076,Z2076⟩,⟨(R u113 Z2921 113),(R Z7696 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4781 u8 8) u15 15),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1351,(R Z5652 u126 126),Z1351,Z1351⟩,⟨(R u107 Z2272 107),(R Z6983 u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z593,(R (R Z4969 u12 12) u32 32),Z593,Z593⟩,⟨(R u93 Z1600 93),(R Z6074 u70 70),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u113 Z2558 113),(R Z7238 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3547⟩,⟨⟨(R u24 Z990 24),(R (R Z5198 u15 15) u32 32),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1879,Z6422,Z1879,Z1879⟩,⟨Z2772,Z7460,Z2772,Z2772⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4560 u32 32),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1196 u88 88),(R Z5373 u32 32),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6843 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2992,(R Z7739 u92 92),Z2992,Z2992⟩⟩,⟨⟨Z336,(R (R Z4836 u8 8) u126 126),Z336,Z336⟩,⟨Z1404,(R Z5765 u32 32),Z1404,Z1404⟩,⟨(R u109 Z2323 109),(R Z7006 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3246⟩,⟨⟨(R u14 Z688 14),(R Z4990 u12 12),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1618,(R Z6194 u92 92),Z1618,Z1618⟩,⟨Z2645,Z7274,Z2645,Z2645⟩,Z3637⟩,⟨⟨(R u24 Z1006 24),(R Z5232 u15 15),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1943,(R Z6554 u92 92),Z1943,Z1943⟩,⟨Z2818,(R Z7526 u92 92),Z2818,Z2818⟩,(R Z4072 u12 12)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4636,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1292 93),Z5402,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2203,(R Z6906 u70 70),Z2203,Z2203⟩,⟨(R u107 Z3041 107),Z7777,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4880 u8 8),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1493 93),(R Z5787 u32 32),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2505 49),(R Z7036 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u48 Z3276 48)⟩,⟨⟨Z883,(R (R (R Z5019 u12 12) u32 32) u126 126),Z883,Z883⟩,⟨Z1756,Z6314,Z1756,Z1756⟩,⟨Z2667,Z7410,Z2667,Z2667⟩,Z3715⟩,⟨⟨(R u93 Z1088 93),(R Z5252 u15 15),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1993 u70 70),Z6614,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2839,Z7582,Z2839,Z2839⟩,(R Z4120 u12 12)⟩⟩,⟨⟨⟨Z181,(R (R Z4744 u8 8) u12 12),Z181,Z181⟩,⟨Z1320,(R Z5547 u32 32),Z1320,Z1320⟩,⟨(R u107 Z2234 107),(R Z6944 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3080,Z7815,Z3080,Z3080⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4931 u12 12) u15 15),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1514 93),(R Z5992 u92 92),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u113 Z2521 113),(R Z7192 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3357⟩,⟨⟨Z967,(R Z5039 u12 12),Z967,Z967⟩,⟨(R u107 Z1828 107),(R Z6362 u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2708 113),Z7442,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3823⟩,⟨⟨(R u24 (R u22 Z1110 22) 24),(R (R Z5283 u15 15) u126 126),(R u24 (R u22 Z1110 22) 24),(R u24 (R u22 Z1110 22) 24)⟩,⟨Z2041,Z6710,Z2041,Z2041⟩,⟨Z2868,Z7610,Z2868,Z2868⟩,(R Z4240 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4388,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1167,(R (R Z5312 u15 15) u126 126),Z1167,Z1167⟩,⟨Z2082,Z6797,Z2082,Z2082⟩,⟨Z2942,Z7714,Z2942,Z2942⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R (R Z4789 u8 8) u32 32),(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,⟨(R Z1355 u92 92),(R Z5671 u32 32),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2294 u112 112),(R Z6988 u70 70),(R Z2294 u112 112),(R Z2294 u112 112)⟩,Z3173⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4976 u12 12),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1605,(R Z6094 u70 70),Z1605,Z1605⟩,⟨(R u49 Z2588 49),Z7243,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3559⟩,⟨⟨(R u24 Z994 24),(R Z5202 u15 15),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1885,(R Z6494 u92 92),Z1885,Z1885⟩,⟨(R (R Z2784 u86 86) u126 126),Z7478,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4574 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 (R u22 Z1205 22) 24),(R Z5379 u32 32),(R u24 (R u22 Z1205 22) 24),(R u24 (R u22 Z1205 22) 24)⟩,⟨Z2155,Z6851,Z2155,Z2155⟩,⟨Z2996,(R Z7754 u92 92),Z2996,Z2996⟩⟩,⟨⟨Z347,(R (R Z4859 u8 8) u32 32),Z347,Z347⟩,⟨(R Z1410 u92 92),(R Z5770 u32 32),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2327 109),(R Z7012 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3260⟩,⟨⟨(R Z772 u80 80),(R Z4995 u12 12),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1673 u88 88) u92 92),Z6216,(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨Z2649,Z7287,Z2649,Z2649⟩,Z3671⟩,⟨⟨Z1018,(R (R Z5237 u15 15) u32 32),Z1018,Z1018⟩,⟨Z1962,Z6570,Z1962,Z1962⟩,⟨Z2822,Z7534,Z2822,Z2822⟩,(R (R Z4084 u12 12) u32 32)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z4716 u126 126),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1308,Z5412,Z1308,Z1308⟩,⟨(R u43 Z2212 43),(R Z6912 u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3047,Z7783,Z3047,Z3047⟩⟩,⟨⟨Z455,(R Z4900 u8 8),Z455,Z455⟩,⟨(R u93 Z1497 93),Z5859,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2509 113),Z7078,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3297⟩,⟨⟨Z929,(R Z5025 u12 12),Z929,Z929⟩,⟨Z1772,Z6326,Z1772,Z1772⟩,⟨Z2672,Z7415,Z2672,Z2672⟩,Z3759⟩,⟨⟨(R u24 (R u22 Z1098 22) 24),(R Z5257 u15 15),(R u24 (R u22 Z1098 22) 24),(R u24 (R u22 Z1098 22) 24)⟩,⟨Z2006,Z6638,Z2006,Z2006⟩,⟨Z2846,(R Z7588 u92 92),Z2846,Z2846⟩,(R Z4200 u15 15)⟩⟩,⟨⟨⟨Z187,(R (R (R Z4749 u8 8) u12 12) u126 126),Z187,Z187⟩,⟨Z1324,Z5590,Z1324,Z1324⟩,⟨(R u107 Z2239 107),(R Z6955 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3092,Z7833,Z3092,Z3092⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4936 u12 12) u15 15),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1518 93),Z6014,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u49 Z2525 49),Z7200,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3388⟩,⟨⟨Z971,(R Z5044 u12 12),Z971,Z971⟩,⟨Z1849,Z6370,Z1849,Z1849⟩,⟨(R u113 Z2718 113),(R Z7447 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3830⟩,⟨⟨(R u22 Z1115 22),(R Z5289 u15 15),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2047,(R Z6720 u70 70),Z2047,Z2047⟩,⟨Z2874,Z7625,Z2874,Z2874⟩,(R (R Z4248 u15 15) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4276 u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1151 24),(R (R Z5296 u15 15) u126 126),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2052,Z6751,Z2052,Z2052⟩,⟨Z2887,Z7631,Z2887,Z2887⟩⟩,⟨⟨Z192,(R (R Z4772 u8 8) u15 15),Z192,Z192⟩,⟨Z1338,Z5634,Z1338,Z1338⟩,⟨(R u43 Z2244 43),(R Z6964 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3102 u92 92),Z7841,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4946 u12 12),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u22 (R u14 Z1539 14) 22),(R Z6050 u70 70),(R u22 (R u14 Z1539 14) 22),(R u22 (R u14 Z1539 14) 22)⟩,⟨(R u113 Z2551 113),(R Z7217 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3500⟩,⟨⟨Z982,(R Z5053 u12 12),Z982,Z982⟩,⟨Z1866,Z6388,Z1866,Z1866⟩,⟨Z2731,(R Z7452 u92 92),Z2731,Z2731⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4476 u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1189,Z5339,Z1189,Z1189⟩,⟨Z2094,Z6812,Z2094,Z2094⟩,⟨Z2965,Z7726,Z2965,Z2965⟩⟩,⟨⟨Z329,(R (R Z4816 u8 8) u32 32),Z329,Z329⟩,⟨Z1361,(R Z5755 u32 32),Z1361,Z1361⟩,⟨(R u109 Z2314 109),(R (R Z6997 u70 70) u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3184 u46 46)⟩,⟨⟨(R u109 Z659 109),(R Z4982 u12 12),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1610 93),(R Z6130 u92 92),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2612 113),(R Z7251 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3581⟩,⟨⟨Z999,(R Z5222 u15 15),Z999,Z999⟩,⟨Z1890,Z6526,Z1890,Z1890⟩,⟨Z2796,Z7485,Z2796,Z2796⟩,(R (R Z3984 u8 8) u15 15)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4586 u32 32),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1276 u29 29),Z5386,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2193,Z6870,Z2193,Z2193⟩,⟨(R u43 Z3009 43),(R Z7763 u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z386,(R (R Z4865 u8 8) u32 32),Z386,Z386⟩,⟨Z1422,(R Z5776 u32 32),Z1422,Z1422⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7026 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3265⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5001 u12 12),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6296,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2659,(R Z7401 u92 92),Z2659,Z2659⟩,Z3683⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z5243 u15 15),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1980,Z6590,Z1980,Z1980⟩,⟨Z2832,Z7552,Z2832,Z2832⟩,(R Z4100 u12 12)⟩⟩,⟨⟨⟨Z173,(R (R (R Z4734 u8 8) u12 12) u15 15),Z173,Z173⟩,⟨Z1313,(R Z5417 u126 126),Z1313,Z1313⟩,⟨(R u107 Z2226 107),(R Z6933 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3070,Z7791,Z3070,Z3070⟩⟩,⟨⟨Z489,(R (R Z4923 u12 12) u15 15),Z489,Z489⟩,⟨(R u93 Z1503 93),(R Z5871 u126 126),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u113 Z2514 113),Z7140,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R (R Z3314 u112 112) u126 126)⟩,⟨⟨(R Z934 u86 86),(R Z5030 u12 12),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1781,Z6336,Z1781,Z1781⟩,⟨Z2677,Z7435,Z2677,Z2677⟩,Z3773⟩,⟨⟨(R u22 Z1103 22),(R (R Z5273 u15 15) u32 32),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z2025,Z6688,Z2025,Z2025⟩,⟨(R u24 Z2855 24),Z7599,(R u24 Z2855 24),(R u24 Z2855 24)⟩,(R (R Z4214 u15 15) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4306 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1155 24),(R (R Z5301 u15 15) u126 126),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u48 Z2063 48),Z6782,(R u48 Z2063 48),(R u48 Z2063 48)⟩,⟨(R Z2891 u88 88),(R Z7692 u92 92),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4777 u8 8) u15 15),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1342,Z5649,Z1342,Z1342⟩,⟨(R u43 Z2250 43),(R Z6969 u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 Z3143 109),Z7851,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4951 u12 12),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1590,(R (R Z6064 u70 70) u92 92),Z1590,Z1590⟩,⟨(R u113 Z2555 113),Z7223,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3531⟩,⟨⟨Z986,(R Z5194 u15 15),Z986,Z986⟩,⟨Z1875,(R Z6410 u92 92),Z1875,Z1875⟩,⟨(R u22 Z2750 22),Z7457,(R u22 Z2750 22),(R u22 Z2750 22)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4510,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1193,(R Z5353 u32 32),Z1193,Z1193⟩,⟨(R Z2100 u112 112),Z6835,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2986,Z7732,Z2986,Z2986⟩⟩,⟨⟨Z333,(R (R Z4828 u8 8) u32 32),Z333,Z333⟩,⟨Z1371,(R Z5760 u32 32),Z1371,Z1371⟩,⟨(R u109 Z2320 109),(R Z7003 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3234 u47 47)⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4987 u12 12),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u93 Z1614 93),Z6174,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2617 113),Z7261,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3613⟩,⟨⟨Z1003,(R Z5228 u15 15),Z1003,Z1003⟩,⟨(R u109 Z1925 109),(R Z6548 u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2809,Z7518,Z2809,Z2809⟩,(R (R Z4056 u12 12) u15 15)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4608,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1286 93),Z5396,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2200,(R Z6897 u70 70),Z2200,Z2200⟩,⟨(R u107 Z3033 107),Z7770,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4872 u8 8),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R (R Z1436 u12 12) u32 32),(R (R Z5784 u32 32) u126 126),(R (R Z1436 u12 12) u32 32),(R (R Z1436 u12 12) u32 32)⟩,⟨(R u48 (R (R Z2456 u46 46) u47 47) 48),(R Z7032 u70 70),(R u48 (R (R Z2456 u46 46) u47 47) 48),(R u48 (R (R Z2456 u46 46) u47 47) 48)⟩,(R u48 Z3270 48)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5015 u12 12) u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1731,Z6308,Z1731,Z1731⟩,⟨Z2663,Z7407,Z2663,Z2663⟩,Z3708⟩,⟨⟨Z1042,(R (R Z5248 u15 15) u32 32),Z1042,Z1042⟩,⟨Z1990,Z6598,Z1990,Z1990⟩,⟨Z2836,Z7565,Z2836,Z2836⟩,(R (R Z4114 u12 12) u126 126)⟩⟩,⟨⟨⟨Z178,(R (R (R Z4741 u8 8) u12 12) u32 32),Z178,Z178⟩,⟨Z1317,Z5529,Z1317,Z1317⟩,⟨(R u107 Z2230 107),(R Z6938 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3077,Z7796,Z3077,Z3077⟩⟩,⟨⟨Z501,(R (R Z4928 u12 12) u15 15),Z501,Z501⟩,⟨(R u93 Z1509 93),Z5972,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u113 Z2518 113),Z7188,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3337⟩,⟨⟨Z958,(R Z5035 u12 12),Z958,Z958⟩,⟨(R u107 Z1818 107),Z6348,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2681,Z7439,Z2681,Z2681⟩,Z3799⟩,⟨⟨(R u24 (R u22 Z1107 22) 24),(R Z5279 u15 15),(R u24 (R u22 Z1107 22) 24),(R u24 (R u22 Z1107 22) 24)⟩,⟨Z2032,Z6696,Z2032,Z2032⟩,⟨(R u24 Z2860 24),Z7603,(R u24 Z2860 24),(R u24 Z2860 24)⟩,(R Z4228 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4376,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1160,(R Z5309 u15 15),Z1160,Z1160⟩,⟨Z2078,Z6789,Z2078,Z2078⟩,⟨(R u113 Z2924 113),Z7701,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4782 u8 8) u15 15) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1352,(R Z5666 u32 32),Z1352,Z1352⟩,⟨(R u107 Z2276 107),(R Z6985 u70 70),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z606,(R Z4972 u12 12),Z606,Z606⟩,⟨(R u93 Z1601 93),(R Z6082 u70 70),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2575,Z7239,Z2575,Z2575⟩,Z3550⟩,⟨⟨Z991,(R Z5199 u15 15),Z991,Z991⟩,⟨Z1880,Z6430,Z1880,Z1880⟩,⟨(R Z2781 u126 126),Z7464,(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4562 u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1197 u88 88),(R Z5375 u32 32),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6847 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2993 u126 126),(R Z7740 u92 92),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z341,(R (R Z4839 u8 8) u32 32),Z341,Z341⟩,⟨(R Z1407 u92 92),(R (R Z5766 u32 32) u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2324 109),(R Z7007 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3252⟩,⟨⟨(R (R u14 Z696 14) u46 46),(R (R Z4992 u12 12) u32 32),(R (R u14 Z696 14) u46 46),(R (R u14 Z696 14) u46 46)⟩,⟨Z1623,Z6198,Z1623,Z1623⟩,⟨Z2646,Z7281,Z2646,Z2646⟩,Z3639⟩,⟨⟨(R u24 Z1007 24),(R (R Z5233 u15 15) u126 126),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1955,(R Z6556 u92 92),Z1955,Z1955⟩,⟨Z2819,(R Z7527 u92 92),Z2819,Z2819⟩,(R Z4074 u12 12)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4644 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1293 93),Z5404,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2204,(R (R Z6907 u70 70) u92 92),Z2204,Z2204⟩,⟨(R u107 Z3042 107),Z7778,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4891 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1494 93),(R (R Z5788 u32 32) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2506 113),Z7049,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u48 Z3278 48)⟩,⟨⟨(R u22 Z894 22),(R (R Z5020 u12 12) u32 32),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1768,Z6316,Z1768,Z1768⟩,⟨Z2669,Z7412,Z2669,Z2669⟩,Z3719⟩,⟨⟨(R Z1091 u86 86),(R Z5254 u15 15),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R Z1994 u70 70),Z6622,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2840,Z7583,Z2840,Z2840⟩,(R Z4190 u15 15)⟩⟩,⟨⟨⟨Z184,(R (R Z4745 u8 8) u12 12),Z184,Z184⟩,⟨Z1321,(R Z5548 u32 32),Z1321,Z1321⟩,⟨(R u107 Z2236 107),(R Z6945 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3083,Z7816,Z3083,Z3083⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4933 u12 12) u15 15),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1515 93),Z5994,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨Z2522,Z7193,Z2522,Z2522⟩,Z3359⟩,⟨⟨Z968,(R (R Z5040 u12 12) u126 126),Z968,Z968⟩,⟨(R u107 Z1830 107),(R Z6364 u92 92),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2712 113),Z7443,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3825⟩,⟨⟨(R u24 (R u22 Z1111 22) 24),(R Z5284 u15 15),(R u24 (R u22 Z1111 22) 24),(R u24 (R u22 Z1111 22) 24)⟩,⟨Z2043,Z6712,Z2043,Z2043⟩,⟨Z2869,Z7614,Z2869,Z2869⟩,(R Z4242 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4392,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1185,Z5328,Z1185,Z1185⟩,⟨Z2085,Z6801,Z2085,Z2085⟩,⟨Z2946,Z7721,Z2946,Z2946⟩⟩,⟨⟨Z300,(R Z4791 u8 8),Z300,Z300⟩,⟨(R Z1356 u92 92),(R Z5685 u126 126),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2307 45),(R Z6990 u70 70),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3176⟩,⟨⟨(R Z615 u92 92),(R (R Z4977 u12 12) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1606,(R Z6098 u70 70),Z1606,Z1606⟩,⟨(R u113 Z2602 113),Z7244,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3564⟩,⟨⟨(R u24 Z995 24),(R Z5204 u15 15),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1886,Z6498,Z1886,Z1886⟩,⟨(R (R Z2785 u86 86) u126 126),Z7479,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩,Z3883⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4576 u32 32),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u24 Z1208 24),(R (R Z5380 u32 32) u126 126),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2175,Z6852,Z2175,Z2175⟩,⟨(R Z2997 u126 126),(R Z7755 u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z349,(R (R Z4860 u8 8) u32 32),Z349,Z349⟩,⟨(R Z1411 u92 92),(R Z5771 u32 32),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2328 109),(R Z7018 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3261⟩,⟨⟨(R Z773 u80 80),(R Z4996 u12 12),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1674 u80 80) u92 92),Z6218,(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨Z2650,Z7288,Z2650,Z2650⟩,Z3672⟩,⟨⟨Z1019,(R Z5238 u15 15),Z1019,Z1019⟩,⟨(R Z1967 u46 46),Z6574,(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2823,Z7535,Z2823,Z2823⟩,(R Z4088 u12 12)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4720,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1309,(R Z5413 u126 126),Z1309,Z1309⟩,⟨(R u43 Z2213 43),(R Z6913 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3052,Z7786,Z3052,Z3052⟩⟩,⟨⟨Z459,(R (R Z4901 u8 8) u126 126),Z459,Z459⟩,⟨(R u93 Z1498 93),(R Z5860 u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2510 113),Z7086,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3299⟩,⟨⟨(R Z930 u86 86),(R Z5026 u12 12),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1774,Z6328,Z1774,Z1774⟩,⟨Z2673,Z7419,Z2673,Z2673⟩,Z3760⟩,⟨⟨(R u24 (R u22 Z1099 22) 24),(R (R Z5268 u15 15) u32 32),(R u24 (R u22 Z1099 22) 24),(R u24 (R u22 Z1099 22) 24)⟩,⟨(R Z2017 u47 47),Z6646,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u24 Z2847 24),(R Z7593 u92 92),(R u24 Z2847 24),(R u24 Z2847 24)⟩,(R Z4202 u15 15)⟩⟩,⟨⟨⟨Z188,(R (R Z4750 u8 8) u12 12),Z188,Z188⟩,⟨Z1325,(R Z5596 u126 126),Z1325,Z1325⟩,⟨(R u107 Z2240 107),(R Z6960 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3095,Z7834,Z3095,Z3095⟩⟩,⟨⟨Z512,(R Z4938 u12 12),Z512,Z512⟩,⟨Z1519,(R Z6034 u70 70),Z1519,Z1519⟩,⟨(R u49 Z2526 49),Z7201,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3412⟩,⟨⟨Z972,(R (R Z5045 u12 12) u126 126),Z972,Z972⟩,⟨Z1850,Z6374,Z1850,Z1850⟩,⟨(R u113 Z2719 113),(R Z7448 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3854⟩,⟨⟨(R u22 Z1120 22),(R (R Z5290 u15 15) u126 126),(R u22 Z1120 22),(R u22 Z1120 22)⟩,⟨Z2048,(R Z6722 u70 70),Z2048,Z2048⟩,⟨Z2877,Z7627,Z2877,Z2877⟩,(R Z4250 u15 15)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28497 ok28497)
