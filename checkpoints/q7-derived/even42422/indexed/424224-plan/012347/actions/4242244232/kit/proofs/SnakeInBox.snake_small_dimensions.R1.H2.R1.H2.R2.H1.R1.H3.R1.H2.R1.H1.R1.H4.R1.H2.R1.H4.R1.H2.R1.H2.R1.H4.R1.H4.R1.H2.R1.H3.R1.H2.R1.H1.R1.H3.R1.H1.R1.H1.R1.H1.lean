import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s24438 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 30115151936) (lf 3589) (lf 3589)) (node (lf 8200149517) (lf 8317823746088968) (lf 8200149517) (lf 8200149517)) (node (lf 8389164252632262) (lf 15965226037286) (lf 8389164252632262) (lf 8389164252632262)) (lf 30729779)) (node (node (lf 37558923) (lf 25813876776) (lf 37558923) (lf 37558923)) (node (lf 32262677160) (lf 8174887770284044) (lf 32262677160) (lf 32262677160)) (node (lf 59093705) (lf 8175717504284722) (lf 59093705) (lf 59093705)) (lf 32811104444)) (node (node (lf 14863981684872) (lf 32271032416) (lf 14863981684872) (lf 14863981684872)) (node (lf 8809175004832938) (lf 16789066016788) (lf 8809175004832938) (lf 8809175004832938)) (lf 30722629) (lf 216367)) (node (node (lf 30914203270) (lf 14523476500522) (lf 30914203270) (lf 30914203270)) (node (lf 100933) (lf 16245755795536) (lf 100933) (lf 100933)) (lf 65918635) (lf 204141))) (node (node (node (lf 18092549) (lf 21246262296) (lf 18092549) (lf 18092549)) (node (lf 23801973389) (lf 8384069859026956) (lf 23801973389) (lf 23801973389)) (node (lf 32405562057) (lf 8315629286219818) (lf 32405562057) (lf 32405562057)) (lf 17075377129684)) (node (node (lf 45161092) (lf 8740315387177000) (lf 45161092) (lf 45161092)) (node (lf 7664854567) (lf 8386818638116876) (lf 7664854567) (lf 7664854567)) (node (lf 128735) (lf 16243326221368) (lf 128735) (lf 128735)) (lf 33350209)) (node (node (lf 38133576724) (lf 8950049647657018) (lf 38133576724) (lf 38133576724)) (node (lf 17071671) (lf 22053679140) (lf 17071671) (lf 17071671)) (lf 29150759) (lf 215355)) (node (node (lf 14105727525) (lf 31197024312) (lf 14105727525) (lf 14105727525)) (node (lf 15833181032070) (lf 6626366291203108) (lf 15833181032070) (lf 15833181032070)) (lf 17074804303) (lf 213375))) (node (node (node (lf 69127) (lf 32252157976) (lf 69127) (lf 69127)) (node (lf 29123115) (lf 5992632050796556) (lf 29123115) (lf 29123115)) (node (lf 7755433910044820) (lf 8175716430542890) (lf 7755433910044820) (lf 7755433910044820)) (lf 31779385)) (node (node (lf 47003283) (lf 8738254339730476) (lf 47003283) (lf 47003283)) (node (lf 16257413687) (lf 12940773718030) (lf 16257413687) (lf 16257413687)) (lf 114383) (lf 198921)) (node (node (lf 7824008685366414) (lf 8953348987871296) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 5733016363415923742) (lf 22858985514) (lf 5733016363415923742) (lf 5733016363415923742)) (lf 6489131342348980264) (lf 212301)) (node (node (lf 31317117577) (lf 11291504691208) (lf 31317117577) (lf 31317117577)) (node (lf 31329723081) (lf 12941289091108) (lf 31329723081) (lf 31329723081)) (lf 15195757161) (lf 34132786206))) (node (node (node (lf 9293627404848132) (lf 25005945886) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 90673) (lf 8385306809617420) (lf 90673) (lf 90673)) (node (lf 126615) (lf 8175717235849264) (lf 126615) (lf 126615)) (lf 66975467)) (node (node (lf 41758355) (lf 34140126266) (lf 41758355) (lf 41758355)) (node (lf 5658706694147429402) (lf 15962004811790) (lf 5658706694147429402) (lf 5658706694147429402)) (lf 24342023425124) (lf 210207)) (node (node (lf 23264053893) (lf 15347297047564) (lf 23264053893) (lf 23264053893)) (node (lf 98881) (lf 12943194355762) (lf 98881) (lf 98881)) (lf 8742248285587624) (lf 221531)) (node (node (lf 16105367230090) (lf 12112896221192) (lf 16105367230090) (lf 16105367230090)) (node (lf 21269005) (lf 6274522836128806) (lf 21269005) (lf 21269005)) (lf 32409246441) (lf 105550)))) (node (node (node (node (lf 17732043541508) (lf 27701320776) (lf 17732043541508) (lf 17732043541508)) (node (lf 14645746213) (lf 5850382732893196) (lf 14645746213) (lf 14645746213)) (node (lf 8389164117101710) (lf 8175715893671974) (lf 8389164117101710) (lf 8389164117101710)) (lf 64874163)) (node (node (lf 40705675) (lf 33330098216) (lf 40705675) (lf 40705675)) (node (lf 21043475934259) (lf 6626912825795596) (lf 21043475934259) (lf 21043475934259)) (node (lf 56988313) (lf 8175854943239218) (lf 56988313) (lf 56988313)) (lf 34291445439)) (node (node (lf 13843) (lf 34154282096) (lf 13843) (lf 13843)) (node (lf 96829) (lf 6626364143719444) (lf 96829) (lf 96829)) (lf 64344805) (lf 204081)) (node (node (lf 6587436581) (lf 14525087119402) (lf 6587436581) (lf 6587436581)) (node (lf 30791799493) (lf 16386952846444) (lf 30791799493) (lf 30791799493)) (lf 29678125) (lf 216433))) (node (node (node (lf 18106885) (lf 22588444696) (lf 18106885) (lf 18106885)) (node (lf 25412586125) (lf 12116139466764) (lf 25412586125) (lf 25412586125)) (node (lf 32271082184) (lf 6697285597029418) (lf 32271082184) (lf 32271082184)) (lf 33353271)) (node (node (lf 27824823947) (lf 8742239532539944) (lf 27824823947) (lf 27824823947)) (node (lf 5588619561984085014) (lf 8386956077071372) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 128715) (lf 8386962519522364) (lf 128715) (lf 128715)) (lf 31769153)) (node (node (lf 10069194215795726) (lf 8952248670928954) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 33325631) (lf 16239850215460) (lf 33325631) (lf 33325631)) (lf 61198023) (lf 205117)) (node (node (lf 7663276553) (lf 16385215355964) (lf 7663276553) (lf 7663276553)) (node (lf 14112033289) (lf 8385584908751908) (lf 14112033289) (lf 14112033289)) (lf 32409245391) (lf 22588444696))) (node (node (node (lf 18632199) (lf 7049676660438040) (lf 18632199) (lf 18632199)) (node (lf 29123087) (lf 6625950753114124) (lf 29123087) (lf 29123087)) (node (lf 6165082517612825622) (lf 8175853869497386) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 33484826856)) (node (node (lf 28628560517) (lf 25012237366) (lf 28628560517) (lf 28628560517)) (node (lf 8739115545) (lf 8314938333350926) (lf 8739115545) (lf 8739115545)) (lf 24202299617360) (lf 197903)) (node (node (lf 30249665177) (lf 8742247048732768) (lf 30249665177) (lf 30249665177)) (node (lf 25954184863) (lf 15965777612842) (lf 25954184863) (lf 25954184863)) (lf 33483510503) (lf 216399)) (node (node (lf 8174891678910600) (lf 12940772145160) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 7614145052117128) (lf 16239836557348) (lf 7614145052117128) (lf 7614145052117128)) (lf 15195755057) (lf 26887622696))) (node (node (node (lf 22722974343) (lf 34132786206) (lf 22722974343) (lf 22722974343)) (node (lf 17064489) (lf 6626363069977612) (lf 17064489) (lf 17064489)) (node (lf 23374409) (lf 8175854674803760) (lf 23374409) (lf 23374409)) (lf 65923821)) (node (node (lf 48049799) (lf 32262643776) (lf 48049799) (lf 48049799)) (node (lf 25685227179) (lf 8175712672446478) (lf 25685227179) (lf 25685227179)) (lf 120551) (lf 220447)) (node (node (lf 15691170269828) (lf 12938073896972) (lf 15691170269828) (lf 15691170269828)) (node (lf 8740172337) (lf 25543343160) (lf 8740172337) (lf 8740172337)) (lf 8742248285049000) (lf 215393)) (node (node (lf 8200149547) (lf 7330599735944200) (lf 8200149547) (lf 8200149547)) (node (lf 22829382800396) (lf 6626778876502054) (lf 22829382800396) (lf 22829382800396)) (lf 32409244337) (lf 127096)))) (node (node (node (node (lf 71303) (lf 34143796296) (lf 71303) (lf 71303)) (node (lf 23801976461) (lf 11015017211916) (lf 23801976461) (lf 23801976461)) (node (lf 29663823) (lf 8176265649489958) (lf 29663823) (lf 29663823)) (lf 25579782202468)) (node (node (lf 53302923) (lf 7261197358891048) (lf 53302923) (lf 53302923)) (node (lf 32664022707) (lf 12938067865612) (lf 32664022707) (lf 32664022707)) (node (lf 63003) (lf 8601228507404338) (lf 63003) (lf 63003)) (lf 17557085600958)) (node (node (lf 41760403) (lf 7894105623393334) (lf 41760403) (lf 41760403)) (node (lf 21723960603692) (lf 13488899518484) (lf 21723960603692) (lf 21723960603692)) (lf 62245573) (lf 214327)) (node (node (lf 7663276583) (lf 14527771484202) (lf 7663276583) (lf 7663276583)) (node (lf 15696547383940) (lf 6274247689784356) (lf 15696547383940) (lf 15696547383940)) (lf 63298277) (lf 205173))) (node (node (node (lf 51712645) (lf 23125317656) (lf 51712645) (lf 51712645)) (node (lf 8316454742348964) (lf 13078212148236) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 108179) (lf 8597241703982122) (lf 108179) (lf 108179)) (lf 65400503)) (node (node (lf 27690344070) (lf 25009615916) (lf 27690344070) (lf 27690344070)) (node (lf 33201942183) (lf 8388193027661836) (lf 33201942183) (lf 33201942183)) (node (lf 59095765) (lf 8387374836385852) (lf 59095765) (lf 59095765)) (lf 197891)) (node (node (lf 25677872795) (lf 8458018995867712) (lf 25677872795) (lf 25677872795)) (node (lf 17062196791) (lf 12941583743014) (lf 17062196791) (lf 17062196791)) (lf 62770855) (lf 213313)) (node (node (lf 23800925861) (lf 6202088480577544) (lf 23800925861) (lf 23800925861)) (node (lf 31325523653) (lf 8174890991509540) (lf 31325523653) (lf 31325523653)) (lf 34288293583) (lf 22590017566))) (node (node (node (lf 39657095) (lf 8953343619162136) (lf 39657095) (lf 39657095)) (node (lf 16537103) (lf 8314800625960972) (lf 16537103) (lf 16537103)) (node (lf 126681) (lf 6626917657633840) (lf 126681) (lf 126681)) (lf 33484296408)) (node (node (lf 28493292676) (lf 33333768246) (lf 28493292676) (lf 28493292676)) (node (lf 10985778093510680) (lf 6626775655276558) (lf 10985778093510680) (lf 10985778093510680)) (lf 15491736383696) (lf 217369)) (node (node (lf 30115185310) (lf 14522662278152) (lf 30115185310) (lf 30115185310)) (node (lf 34275686071) (lf 23664291888) (lf 34275686071) (lf 34275686071)) (lf 33483510501) (lf 217429)) (node (node (lf 87595) (lf 11288262494216) (lf 87595) (lf 87595)) (node (lf 8177645701662856) (lf 8175715625236516) (lf 8177645701662856) (lf 8177645701662856)) (lf 15195230801) (lf 34135407656))) (node (node (node (lf 11565309168772) (lf 8949633572697118) (lf 11565309168772) (lf 11565309168772)) (node (lf 25950509737) (lf 8315212942824460) (lf 25950509737) (lf 25950509737)) (node (lf 31769177) (lf 8390122004863024) (lf 31769177) (lf 31769177)) (lf 64346813)) (node (node (lf 9857679021583380) (lf 33338486856) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 25416259227) (lf 11291507836948) (lf 25416259227) (lf 25416259227)) (lf 117349) (lf 204069)) (node (node (lf 14438951) (lf 28364587050) (lf 14438951) (lf 14438951)) (node (lf 25954187953) (lf 13081975487548) (lf 25954187953) (lf 25954187953)) (lf 29152843) (lf 207203)) (node (node (lf 6051088909) (lf 6909074462504968) (lf 6051088909) (lf 6051088909)) (node (lf 6020685853485732878) (lf 12254361707558) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 32408707761) (lf 26891292726)))) (node (node (node (node (lf 68101) (lf 32271032416) (lf 68101) (lf 68101)) (node (lf 31855040165) (lf 6624851241478156) (lf 31855040165) (lf 31855040165)) (node (lf 29672017) (lf 6626779413372970) (lf 29672017) (lf 29672017)) (lf 64349909)) (node (node (lf 37033092) (lf 8950047231737896) (lf 37033092) (lf 37033092)) (node (lf 32529540754) (lf 6909074999375884) (lf 32529540754) (lf 32529540754)) (node (lf 113355) (lf 15968178829368) (lf 113355) (lf 113355)) (lf 33354353)) (node (node (lf 49100427) (lf 8950598866604086) (lf 49100427) (lf 49100427)) (node (lf 25819444396) (lf 11429486808100) (lf 25819444396) (lf 25819444396)) (lf 60132005) (lf 205113)) (node (node (lf 14107824679) (lf 16795916888106) (lf 14107824679) (lf 14107824679)) (node (lf 54366919) (lf 8174203796737060) (lf 54366919) (lf 54366919)) (lf 16524545476780) (lf 201607))) (node (node (node (lf 43330181) (lf 26883428376) (lf 43330181) (lf 43330181)) (node (lf 8316454742345868) (lf 16239308101644) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 11968745254193172) (lf 16240641863722) (lf 11968745254193172) (lf 11968745254193172)) (lf 66973367)) (node (node (lf 13383187) (lf 33331146796) (lf 13383187) (lf 13383187)) (node (lf 16929599868054) (lf 11291506264078) (lf 16929599868054) (lf 16929599868054)) (node (lf 48719) (lf 8319479992864828) (lf 48719) (lf 48719)) (lf 206083)) (node (node (lf 7821947101064334) (lf 8459668263321664) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 16543263) (lf 16377557605414) (lf 16543263) (lf 16543263)) (lf 119401) (lf 206149)) (node (node (lf 31319216807) (lf 11014210853896) (lf 31319216807) (lf 31319216807)) (node (lf 31327621829) (lf 6626916047021092) (lf 31327621829) (lf 31327621829)) (lf 17487022118094) (lf 25811255326))) (node (node (node (lf 52252295) (lf 8948396622106654) (lf 52252295) (lf 52252295)) (node (lf 29130279) (lf 6203875723856908) (lf 29130279) (lf 29130279)) (node (lf 108183) (lf 15966568214576) (lf 108183) (lf 108183)) (lf 128755)) (node (node (lf 14433815) (lf 28502960186) (lf 14433815) (lf 14433815)) (node (lf 8471737907) (lf 6697281838933006) (lf 8471737907) (lf 8471737907)) (lf 52837) (lf 215325)) (node (node (lf 20079520534565) (lf 15352396292104) (lf 20079520534565) (lf 20079520534565)) (node (lf 17480567059638) (lf 16241460828208) (lf 17480567059638) (lf 17480567059638)) (lf 33483510441) (lf 221527)) (node (node (lf 31590275755) (lf 7329775102217224) (lf 31590275755) (lf 31590275755)) (node (lf 54367883) (lf 8317827504185380) (lf 54367883) (lf 54367883)) (lf 29676113) (lf 93238))) (node (node (node (lf 13766483841670) (lf 8952244912832542) (lf 13766483841670) (lf 13766483841670)) (node (lf 25816291496) (lf 12113433092108) (lf 25816291496) (lf 25816291496)) (node (lf 59093717) (lf 16791473516594) (lf 59093717) (lf 59093717)) (lf 33618516156)) (node (node (lf 21649238665) (lf 30120394836) (lf 21649238665) (lf 21649238665)) (node (lf 33738815147) (lf 21513662484) (lf 33738815147) (lf 33738815147)) (lf 27576869) (lf 200999)) (node (node (lf 31052354215) (lf 29973573668) (lf 31052354215) (lf 31052354215)) (node (lf 25953925296) (lf 16243071440956) (lf 25953925296) (lf 25953925296)) (lf 62248619) (lf 204137)) (node (node (lf 14641550861) (lf 8386818101245960) (lf 14641550861) (lf 14641550861)) (node (lf 28105870991) (lf 8175028698899494) (lf 28105870991) (lf 28105870991)) (lf 8495820645179568) (lf 30113579066))))) (node (node (node (node (node (lf 5639) (lf 32262643776) (lf 5639) (lf 5639)) (node (lf 14645748269) (lf 8388192490790920) (lf 14645748269) (lf 14645748269)) (node (lf 7825252091006094) (lf 6697972254930982) (lf 7825252091006094) (lf 7825252091006094)) (lf 64875251)) (node (node (lf 40704651) (lf 28498241576) (lf 40704651) (lf 40704651)) (node (lf 16518490708136) (lf 8315625259687948) (lf 16518490708136) (lf 16518490708136)) (node (lf 65389273) (lf 8316454993688626) (lf 65389273) (lf 65389273)) (lf 130687)) (node (node (lf 14864921996424) (lf 33344778336) (lf 14864921996424) (lf 14864921996424)) (node (lf 8809175004832922) (lf 6626089265810452) (lf 8809175004832922) (lf 8809175004832922)) (lf 30722597) (lf 198961)) (node (node (lf 15829951401606) (lf 15348110221354) (lf 15829951401606) (lf 15829951401606)) (node (lf 22319685) (lf 16383194750032) (lf 22319685) (lf 22319685)) (lf 61707947) (lf 209261))) (node (node (node (lf 9705989) (lf 7892177451498520) (lf 9705989) (lf 9705989)) (node (lf 31856089765) (lf 11291505739788) (lf 31856089765) (lf 31856089765)) (node (lf 30119664840) (lf 8597104265027626) (lf 30119664840) (lf 30119664840)) (lf 126583)) (node (node (lf 73231) (lf 8459665042096168) (lf 73231) (lf 73231)) (node (lf 8470687271) (lf 8597924872222732) (lf 8470687271) (lf 8470687271)) (node (lf 108235) (lf 7331431348993084) (lf 108235) (lf 108235)) (lf 33342017)) (node (node (lf 38133576716) (lf 8950599403475002) (lf 38133576716) (lf 38133576716)) (node (lf 8740695583) (lf 12941315307556) (lf 8740695583) (lf 8740695583)) (lf 27037223) (lf 219451)) (node (node (lf 7661177353) (lf 16246165788732) (lf 7661177353) (lf 7661177353)) (node (lf 102985) (lf 7330053738222628) (lf 102985) (lf 102985)) (lf 33349199) (lf 203137))) (node (node (node (lf 3936775) (lf 33325903896) (lf 3936775) (lf 3936775)) (node (lf 16540199) (lf 6203738284902412) (lf 16540199) (lf 16540199)) (node (lf 8600134121530516) (lf 8316453919946794) (lf 8600134121530516) (lf 8600134121530516)) (lf 16271069753)) (node (node (lf 7400970914441363) (lf 8949360573836332) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 7664849433) (lf 16376747580430) (lf 7664849433) (lf 7664849433)) (lf 130783) (lf 201993)) (node (node (lf 25946308249) (lf 8953898743689280) (lf 25946308249) (lf 25946308249)) (node (lf 25954186935) (lf 12942120613930) (lf 25954186935) (lf 25954186935)) (lf 6489412817325690920) (lf 216397)) (node (node (lf 31319216777) (lf 11428943645704) (lf 31319216777) (lf 31319216777)) (node (lf 29180138121) (lf 13078728568868) (lf 29180138121) (lf 29180138121)) (lf 29679213) (lf 86056))) (node (node (node (lf 4758337233296296964) (lf 30106239006) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 12868137) (lf 6204150601765900) (lf 12868137) (lf 12868137)) (node (lf 8670640303869078) (lf 8316454725253168) (lf 8670640303869078) (lf 8670640303869078)) (lf 66975419)) (node (node (lf 48049811) (lf 26893914176) (lf 48049811) (lf 48049811)) (node (lf 5660817894048293930) (lf 6697969033705486) (lf 5660817894048293930) (lf 5660817894048293930)) (lf 118501) (lf 213279)) (node (node (lf 30781297317) (lf 14523468636172) (lf 30781297317) (lf 30781297317)) (node (lf 17071677) (lf 13080633310258) (lf 17071677) (lf 17071677)) (lf 8460291869348008) (lf 207763)) (node (node (lf 31455794826) (lf 6626774849970184) (lf 31455794826) (lf 31455794826)) (node (lf 28615181) (lf 6626366559638566) (lf 28615181) (lf 28615181)) (lf 32409246417) (lf 108628)))) (node (node (node (node (lf 69253) (lf 30117249096) (lf 69253) (lf 69253)) (node (lf 14641547789) (lf 6202226456402956) (lf 14641547789) (lf 14641547789)) (node (lf 107089) (lf 8316453383075878) (lf 107089) (lf 107089)) (lf 65922739)) (node (node (lf 44899979) (lf 34135407656) (lf 44899979) (lf 44899979)) (node (lf 21043474884114) (lf 7330600272815116) (lf 21043474884114) (lf 21043474884114)) (node (lf 65385113) (lf 8316592432643122) (lf 65385113) (lf 65385113)) (lf 34291441343)) (node (node (lf 13835) (lf 34156379256) (lf 13835) (lf 13835)) (node (lf 17070651) (lf 6626776460582932) (lf 17070651) (lf 17070651)) (lf 61196997) (lf 197939)) (node (node (lf 7661178405) (lf 15349720840234) (lf 7661178405) (lf 7661178405)) (node (lf 30657319109) (lf 16799269709932) (lf 30657319109) (lf 30657319109)) (lf 12814822679300140) (lf 218023))) (node (node (node (lf 37032581) (lf 7048439709847576) (lf 37032581) (lf 37032581)) (node (lf 31859235493) (lf 12253578421260) (lf 31859235493) (lf 31859235493)) (node (lf 43603) (lf 7330604299346986) (lf 43603) (lf 43603)) (lf 65400563)) (node (node (lf 21243958406) (lf 8953345766645800) (lf 21243958406) (lf 21243958406)) (node (lf 25683650215) (lf 8316999649232908) (lf 25683650215) (lf 25683650215)) (node (lf 104091) (lf 7331843665856572) (lf 104091) (lf 104091)) (lf 29672001)) (node (node (lf 10069198377858070) (lf 8742241948459066) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 17062723103) (lf 11704633152550) (lf 17062723103) (lf 17062723103)) (lf 61197991) (lf 197951)) (node (node (lf 14107828777) (lf 11013942417416) (lf 14107828777) (lf 14107828777)) (node (lf 14114132489) (lf 12116654317604) (lf 14114132489) (lf 14114132489)) (lf 34288819943) (lf 77848))) (node (node (node (lf 37556871) (lf 7260782894543896) (lf 37556871) (lf 37556871)) (node (lf 16537127) (lf 6696319497816076) (lf 16537127) (lf 16537127)) (node (lf 111315) (lf 8316591358901290) (lf 111315) (lf 111315)) (lf 33484826840)) (node (node (lf 20440228996) (lf 25817546806) (lf 20440228996) (lf 20440228996)) (node (lf 16257413657) (lf 6274519614903310) (lf 16257413657) (lf 16257413657)) (lf 30257033937) (lf 211225)) (node (node (lf 25812090008) (lf 8953353282838624) (lf 25812090008) (lf 25812090008)) (node (lf 34276212407) (lf 16240655521834) (lf 34276212407) (lf 34276212407)) (lf 32407670441) (lf 211285)) (node (node (lf 15965644998792) (lf 14315161690120) (lf 15965644998792) (lf 15965644998792)) (node (lf 8177095005538440) (lf 6697971986495524) (lf 8177095005538440) (lf 8177095005538440)) (lf 29679185) (lf 27692932136))) (node (node (node (lf 27017941639) (lf 8949358694788126) (lf 27017941639) (lf 27017941639)) (node (lf 29655601) (lf 6696731814679564) (lf 29655601) (lf 29655601)) (node (lf 31765077) (lf 8316592164207664) (lf 31765077) (lf 31765077)) (lf 65923773)) (node (node (lf 78361) (lf 33336389696) (lf 78361) (lf 78361)) (node (lf 25685227163) (lf 8316450161850382) (lf 25685227163) (lf 25685227163)) (lf 124647) (lf 198949)) (node (node (lf 30645766788) (lf 15349712975884) (lf 30645766788) (lf 30645766788)) (node (lf 17070649) (lf 31180509240) (lf 17070649) (lf 17070649)) (lf 120427) (lf 217441)) (node (node (lf 6588487181) (lf 12937530994696) (lf 6588487181) (lf 6588487181)) (node (lf 106063) (lf 7330466323521574) (lf 106063) (lf 106063)) (lf 32409232049) (lf 130174)))) (node (node (node (node (lf 75399) (lf 30118821966) (lf 75399) (lf 75399)) (node (lf 31856089771) (lf 5991532539160588) (lf 31856089771) (lf 31856089771)) (node (lf 13040393801) (lf 8319477040074790) (lf 13040393801) (lf 13040393801)) (lf 13096848487663700)) (node (node (lf 72205) (lf 7894516061208616) (lf 72205) (lf 72205)) (node (lf 25012299410) (lf 13075507343372) (lf 25012299410) (lf 25012299410)) (node (lf 12182189156897818) (lf 13081949796408) (lf 12182189156897818) (lf 12182189156897818)) (lf 17557083503806)) (node (node (lf 41760395) (lf 8949636793922614) (lf 41760395) (lf 41760395)) (node (lf 50690747) (lf 14313536385044) (lf 50690747) (lf 50690747)) (lf 62245541) (lf 198969)) (node (node (lf 6587436553) (lf 15971283161130) (lf 6587436553) (lf 6587436553)) (node (lf 30657317508) (lf 11429459545124) (lf 30657317508) (lf 30657317508)) (lf 32408717997) (lf 203659))) (node (node (node (lf 39131781) (lf 24467500056) (lf 39131781) (lf 39131781)) (node (lf 8315629705185420) (lf 13490529011724) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 109141) (lf 12942094397482) (lf 109141) (lf 109141)) (lf 66973427)) (node (node (lf 14177456166022) (lf 25814925356) (lf 14177456166022) (lf 14177456166022)) (node (lf 13081309170838) (lf 8319473550413836) (lf 13081309170838) (lf 13081309170838)) (node (lf 115421) (lf 8177093236006972) (lf 115421) (lf 115421)) (lf 199555)) (node (node (lf 25677872783) (lf 8739493974675520) (lf 25677872783) (lf 25677872783)) (node (lf 16545311) (lf 13079022697510) (lf 16545311) (lf 16545311)) (lf 64868007) (lf 222127)) (node (node (lf 22726658697) (lf 6624300948789256) (lf 22726658697) (lf 22726658697)) (node (lf 31327621831) (lf 8315628480913444) (lf 31327621831) (lf 31327621831)) (lf 34288291535) (lf 80926))) (node (node (node (lf 43851399) (lf 22590017566) (lf 43851399) (lf 43851399)) (node (lf 29130283) (lf 8385169370662924) (lf 29130283) (lf 29130283)) (node (lf 111255) (lf 12942899703856) (lf 111255) (lf 111255)) (lf 33355371)) (node (node (lf 28494080644) (lf 34139077686) (lf 28494080644) (lf 28494080644)) (node (lf 5624718865320136728) (lf 8315625528123406) (lf 5624718865320136728) (lf 5624718865320136728)) (lf 15491736383648) (lf 220441)) (node (node (lf 30115185304) (lf 14525078206472) (lf 30115185304) (lf 30115185304)) (node (lf 34275686047) (lf 12942925920304) (lf 34275686047) (lf 34275686047)) (lf 32407669417) (lf 221525)) (node (node (lf 15489579) (lf 6625950216243208) (lf 15489579) (lf 15489579)) (node (lf 104011) (lf 8316453114640420) (lf 104011) (lf 104011)) (lf 15195230769) (lf 88108))) (node (node (node (lf 13764332424324) (lf 8458014432464926) (lf 13764332424324) (lf 13764332424324)) (node (lf 32392960681) (lf 8385581687526412) (lf 32392960681) (lf 32392960681)) (node (lf 25473561) (lf 8601228238968880) (lf 25473561) (lf 25473561)) (lf 64338621)) (node (node (lf 9857679021582344) (lf 34143796296) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 25684698795) (lf 11703824700436) (lf 25684698795) (lf 25684698795)) (lf 28627557) (lf 207141)) (node (node (lf 27029031) (lf 14522669618212) (lf 27029031) (lf 27029031)) (node (lf 25954187937) (lf 13494292351036) (lf 25954187937) (lf 25954187937)) (lf 62773995) (lf 199017)) (node (node (lf 14641550885) (lf 7331286930716680) (lf 14641550885) (lf 14641550885)) (node (lf 32132931275) (lf 6626916315456550) (lf 32132931275) (lf 32132931275)) (lf 32407659185) (lf 30112530486)))) (node (node (node (node (lf 3412485) (lf 33348972656) (lf 3412485) (lf 3412485)) (node (lf 25412589197) (lf 6695219986180108) (lf 25412589197) (lf 25412589197)) (node (lf 30253883081) (lf 6697148158074922) (lf 30253883081) (lf 30253883081)) (lf 65399525)) (node (node (lf 23122482308) (lf 7895065817026600) (lf 23122482308) (lf 23122482308)) (node (lf 16655125669522) (lf 7331287467587596) (lf 16655125669522) (lf 16655125669522)) (node (lf 128733) (lf 16243057784888) (lf 128733) (lf 128733)) (lf 33354337)) (node (node (lf 12803069781130) (lf 8952248134058038) (lf 12803069781130) (lf 12803069781130)) (node (lf 97855) (lf 11704364717092) (lf 97855) (lf 97855)) (lf 118375) (lf 208185)) (node (node (lf 14103629321) (lf 29976719408) (lf 14103629321) (lf 14103629321)) (node (lf 60658375) (lf 6204153822991396) (lf 60658375) (lf 60658375)) (lf 122479) (lf 213919))) (node (node (node (lf 51718789) (lf 27688737816) (lf 51718789) (lf 51718789)) (node (lf 12867111) (lf 16376747056140) (lf 12867111) (lf 12867111)) (node (lf 11970669802988564) (lf 6697972791801898) (lf 11970669802988564) (lf 11970669802988564)) (lf 64868023)) (node (node (lf 39660179) (lf 34136456236) (lf 39660179) (lf 39660179)) (node (lf 16930540702870) (lf 11428945218574) (lf 16930540702870) (lf 16930540702870)) (node (lf 65119) (lf 8389848737566780) (lf 65119) (lf 65119)) (lf 208131)) (node (node (lf 7824008820896918) (lf 8741143242129472) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 33324599) (lf 16789874468902) (lf 33324599) (lf 33324599)) (lf 16270021161) (lf 209221)) (node (node (lf 31317118601) (lf 6624438387743752) (lf 31317118601) (lf 31317118601)) (node (lf 28104297097) (lf 6697284791723044) (lf 28104297097) (lf 28104297097)) (lf 17487022116046) (lf 26885001246))) (node (node (node (lf 70153) (lf 23126890526) (lf 70153) (lf 70153)) (node (lf 29117967) (lf 11426238319628) (lf 29117967) (lf 29117967)) (node (lf 126687) (lf 6697973597108272) (lf 126687) (lf 126687)) (lf 128747)) (node (node (lf 41759383) (lf 30113579066) (lf 41759383) (lf 41759383)) (node (lf 8471737899) (lf 8175025477673998) (lf 8471737899) (lf 8471737899)) (lf 58981) (lf 217373)) (node (node (lf 10280714513697284) (lf 14519710525452) (lf 10280714513697284) (lf 10280714513697284)) (node (lf 17480567059614) (lf 16378899782704) (lf 17480567059614) (lf 17480567059614)) (lf 32407655081) (lf 210267)) (node (node (lf 25009673866) (lf 6204150064894984) (lf 25009673866) (lf 25009673866)) (node (lf 31461054090) (lf 8319476771639332) (lf 31461054090) (lf 31461054090)) (lf 29676081) (lf 95290))) (node (node (node (lf 13766483841668) (lf 23129511976) (lf 13766483841668) (lf 13766483841668)) (node (lf 16518490708136) (lf 6626775386841100) (lf 16518490708136) (lf 16518490708136)) (node (lf 56994505) (lf 6697973865543730) (lf 56994505) (lf 56994505)) (lf 33618507964)) (node (node (lf 29167530633) (lf 32267886676) (lf 29167530633) (lf 29167530633)) (node (lf 25145726619) (lf 12940775290900) (lf 25145726619) (lf 25145726619)) (lf 30726757) (lf 207143)) (node (node (lf 31052353159) (lf 15349719267364) (lf 31052353159) (lf 31052353159)) (node (lf 25953925280) (lf 16380510395452) (lf 25953925280) (lf 25953925280)) (lf 65920747) (lf 207209)) (node (node (lf 8200149541) (lf 7331424369671176) (lf 8200149541) (lf 8200149541)) (node (lf 32132931215) (lf 8315766188303398) (lf 32132931215) (lf 32132931215)) (lf 16593399685296) (lf 32261070906))))) (node (node (node (node (node (lf 9735) (lf 33336389696) (lf 9735) (lf 9735)) (node (lf 14642600461) (lf 8599298724896776) (lf 14642600461) (lf 14642600461)) (node (lf 8389164252632206) (lf 6909078489036838) (lf 8389164252632206) (lf 8389164252632206)) (lf 64349875)) (node (node (lf 44898955) (lf 30108860456) (lf 44898955) (lf 44898955)) (node (lf 91699) (lf 8385994004389900) (lf 91699) (lf 91699)) (node (lf 59093657) (lf 8386823738390578) (lf 59093657) (lf 59093657)) (lf 33349183)) (node (node (lf 14864921995400) (lf 34150087776) (lf 14864921995400) (lf 14864921995400)) (node (lf 8809175004828826) (lf 6204151675507732) (lf 8809175004828826) (lf 8809175004828826)) (lf 26511909) (lf 201009)) (node (node (lf 30917873286) (lf 14523744937002) (lf 30917873286) (lf 30917873286)) (node (lf 22317573) (lf 16248977021032) (lf 22317573) (lf 22317573)) (lf 8812479994762410) (lf 197999))) (node (node (node (lf 9710085) (lf 8455127409114136) (lf 9710085) (lf 9710085)) (node (lf 25413638797) (lf 11428944694284) (lf 25413638797) (lf 25413638797)) (node (lf 32267148488) (lf 12254898578474) (lf 32267148488) (lf 32267148488)) (lf 33354359)) (node (node (lf 20725263) (lf 8741140020903976) (lf 20725263) (lf 20725263)) (node (lf 8470160935) (lf 8175849842965516) (lf 8470160935) (lf 8470160935)) (node (lf 128723) (lf 8175856285416508) (lf 128723) (lf 128723)) (lf 31777377)) (node (node (lf 38133573644) (lf 8459667458015290) (lf 38133573644) (lf 38133573644)) (node (lf 17062723127) (lf 14315704852516) (lf 17062723127) (lf 17062723127)) (lf 62771943) (lf 220475)) (node (node (lf 14107824677) (lf 16247776401468) (lf 14107824677) (lf 14107824677)) (node (lf 14114132549) (lf 8174478674646052) (lf 14114132549) (lf 14114132549)) (lf 6597710796861000782) (lf 205185))) (node (node (node (lf 10228231) (lf 34131213336) (lf 10228231) (lf 10228231)) (node (lf 12865039) (lf 6274107029604364) (lf 12865039) (lf 12865039)) (node (lf 8600133718083732) (lf 8386822664648746) (lf 8600133718083732) (lf 8600133718083732)) (lf 31773241)) (node (node (lf 76309) (lf 8738529217639468) (lf 76309) (lf 76309)) (node (lf 16255315497) (lf 6625951021549582) (lf 16255315497) (lf 16255315497)) (lf 114335) (lf 206089)) (node (node (lf 30241275545) (lf 8458844703336520) (lf 30241275545) (lf 30241275545)) (node (lf 25954186911) (lf 13079559568426) (lf 25954186911) (lf 25954186911)) (lf 6489413298765205544) (lf 210255)) (node (node (lf 12117354301576) (lf 11703821554696) (lf 12117354301576) (lf 12117354301576)) (node (lf 31327621769) (lf 14315683868708) (lf 31327621769) (lf 31327621769)) (lf 15195757105) (lf 25008567336))) (node (node (node (lf 9293627408781830) (lf 32253730846) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 17064493) (lf 6274519346467852) (lf 17064493) (lf 17064493)) (node (lf 111193) (lf 8386823469955120) (lf 111193) (lf 111193)) (lf 65922747)) (node (node (lf 41758343) (lf 28504533056) (lf 41758343) (lf 41758343)) (node (lf 5660817894048289818) (lf 6909075267811342) (lf 5660817894048289818) (lf 5660817894048289818)) (lf 120549) (lf 215327)) (node (node (lf 23129574020) (lf 15348102357004) (lf 23129574020) (lf 23129574020)) (node (lf 17071673) (lf 16241729263666) (lf 17071673) (lf 17071673)) (lf 8741766846058664) (lf 211297)) (node (node (lf 88621) (lf 7330462296989704) (lf 88621) (lf 88621)) (node (lf 28609037) (lf 6696735304340518) (lf 28609037) (lf 28609037)) (lf 32409246385) (lf 114784)))) (node (node (node (node (lf 71301) (lf 32264740936) (lf 71301) (lf 71301)) (node (lf 14645746189) (lf 6624438924614668) (lf 14645746189) (lf 14645746189)) (node (lf 21274185) (lf 8386822127777830) (lf 21274185) (lf 21274185)) (lf 8813030826419378)) (node (node (lf 53288587) (lf 8949360036965416) (lf 53288587) (lf 53288587)) (node (lf 21043475932690) (lf 8175025209238540) (lf 21043475932690) (lf 21043475932690)) (node (lf 8741146621743256) (lf 8319478650687538) (lf 8741146621743256) (lf 8741146621743256)) (lf 34290392767)) (node (node (lf 30235) (lf 7049680686969910) (lf 30235) (lf 30235)) (node (lf 16021037) (lf 8315626333429780) (lf 16021037) (lf 16021037)) (lf 61196965) (lf 202035)) (node (node (lf 5513169417) (lf 14525355555882) (lf 5513169417) (lf 5513169417)) (node (lf 28506688132) (lf 5992772710976548) (lf 28506688132) (lf 28506688132)) (lf 63298283) (lf 199029))) (node (node (node (lf 39129733) (lf 7259545943953432) (lf 39129733) (lf 39129733)) (node (lf 31855037069) (lf 21511565324) (lf 31855037069) (lf 31855037069)) (node (lf 109267) (lf 8175029235770410) (lf 109267) (lf 109267)) (lf 66974455)) (node (node (lf 27686409350) (lf 8953895522463784) (lf 27686409350) (lf 27686409350)) (node (lf 33199842983) (lf 8177086793555980) (lf 33199842983) (lf 33199842983)) (node (lf 128667) (lf 8176268602279996) (lf 128667) (lf 128667)) (lf 26405222015040)) (node (node (lf 10069198377858062) (lf 8953348182564922) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 16545335) (lf 12116950016038) (lf 16545335) (lf 16545335)) (lf 64872167) (lf 209815)) (node (node (lf 14105727497) (lf 5779876012365832) (lf 14105727497) (lf 14105727497)) (node (lf 5912387943877872708) (lf 6626778608066596) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 32409243343) (lf 25809682456))) (node (node (node (lf 43848327) (lf 7895063669542936) (lf 43848327) (lf 43848327)) (node (lf 11292175) (lf 7329638200133644) (lf 11292175) (lf 11292175)) (node (lf 114393) (lf 8598066337709098) (lf 114393) (lf 114393)) (lf 17144231350488)) (node (node (lf 14588969297028) (lf 30112530486) (lf 14588969297028) (lf 14588969297028)) (node (lf 10981929802813464) (lf 6626363338413070) (lf 10981929802813464) (lf 10981929802813464)) (lf 30257029793) (lf 213273)) (node (node (lf 30107057304) (lf 8953903038656608) (lf 30107057304) (lf 30107057304)) (node (lf 34276212383) (lf 16378094476330) (lf 34276212383) (lf 34276212383)) (lf 33481412297) (lf 212309)) (node (node (lf 15966585310344) (lf 16239307053064) (lf 15966585310344) (lf 15966585310344)) (node (lf 8177644761352328) (lf 6909078220601380) (lf 8177644761352328) (lf 8177644761352328)) (lf 29679153) (lf 30108860456))) (node (node (node (lf 22722974341) (lf 8457052359783454) (lf 22722974341) (lf 22722974341)) (node (lf 15183667753) (lf 7330050516997132) (lf 15183667753) (lf 15183667753)) (node (lf 23374361) (lf 8598067143015472) (lf 23374361) (lf 23374361)) (lf 65919677)) (node (node (lf 7656974857) (lf 34141699136) (lf 7656974857) (lf 7656974857)) (node (lf 25416263339) (lf 8386818906552334) (lf 25416263339) (lf 25416263339)) (lf 124651) (lf 199973)) (node (node (lf 30646815364) (lf 14522663851022) (lf 30646815364) (lf 30646815364)) (node (lf 17068593) (lf 31717382200) (lf 17068593) (lf 17068593)) (lf 29153899) (lf 220075)) (node (node (lf 14642600491) (lf 14311925772296) (lf 14642600491) (lf 14642600491)) (node (lf 14919441935) (lf 8174891259944998) (lf 14919441935) (lf 14919441935)) (lf 32408720081) (lf 25012237366)))) (node (node (node (node (lf 75403) (lf 32266313806) (lf 75403) (lf 75403)) (node (lf 25412589221) (lf 6202638773266444) (lf 25412589221) (lf 25412589221)) (node (lf 25469513) (lf 8390120662685734) (lf 25469513) (lf 25469513)) (lf 25579782195284)) (node (node (lf 23053) (lf 8457466018824232) (lf 23053) (lf 23053)) (node (lf 32529542323) (lf 16236615331852) (lf 32529542323) (lf 32529542323)) (node (lf 114397) (lf 13494268229688) (lf 114397) (lf 114397)) (lf 17556546632894)) (node (node (lf 49102491) (lf 8950049110786102) (lf 49102491) (lf 49102491)) (node (lf 49641133) (lf 16237689073684) (lf 49641133) (lf 49641133)) (lf 64342725) (lf 201017)) (node (node (lf 14105727527) (lf 16246161070122) (lf 14105727527) (lf 14105727527)) (node (lf 20746823) (lf 6626091413294116) (lf 20746823) (lf 20746823)) (lf 63298221) (lf 215971))) (node (node (node (lf 43326085) (lf 25004373016) (lf 43326085) (lf 43326085)) (node (lf 8316454742348940) (lf 14315162738700) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 15725791765) (lf 13079533875242) (lf 15725791765) (lf 15725791765)) (lf 64874167)) (node (node (lf 75283) (lf 30109909036) (lf 75283) (lf 75283)) (node (lf 16930540709030) (lf 8390117173024780) (lf 16930540709030) (lf 16930540709030)) (node (lf 113365) (lf 8317830725410876) (lf 113365) (lf 113365)) (lf 201607)) (node (node (lf 25677346447) (lf 8739906291539008) (lf 25677346447) (lf 25677346447)) (node (lf 33324603) (lf 15965240741926) (lf 33324603) (lf 33324603)) (lf 60657319) (lf 200005)) (node (node (lf 31317118629) (lf 6694669693491208) (lf 31317118629) (lf 31317118629)) (node (lf 28104298121) (lf 8597103459721252) (lf 28104298121) (lf 28104298121)) (lf 17487022118118) (lf 24469072926))) (node (node (node (lf 52240007) (lf 6415121812836382) (lf 52240007) (lf 52240007)) (node (lf 29120015) (lf 8596275604768780) (lf 29120015) (lf 29120015)) (node (lf 108231) (lf 13080339181616) (lf 108231) (lf 108231)) (lf 33355323)) (node (node (lf 8139287) (lf 26892341306) (lf 8139287) (lf 8139287)) (node (lf 10985779033821208) (lf 12251140482062) (lf 10985779033821208) (lf 10985779033821208)) (lf 15491736379552) (lf 211229)) (node (node (lf 84517) (lf 15349711927304) (lf 84517) (lf 84517)) (node (lf 34275683999) (lf 13492681738288) (lf 34275683999) (lf 34275683999)) (lf 33481411241) (lf 210263)) (node (node (lf 10492234943190538) (lf 11425701448712) (lf 10492234943190538) (lf 10492234943190538)) (node (lf 40523) (lf 8386821859342372) (lf 40523) (lf 40523)) (lf 29678161) (lf 24472742956))) (node (node (node (lf 13766479907972) (lf 8950595645378590) (lf 13766479907972) (lf 13766479907972)) (node (lf 32397157037) (lf 8596687921632268) (lf 32397157037) (lf 32397157037)) (node (lf 23368217) (lf 13080607617074) (lf 23368217) (lf 23368217)) (lf 62241469)) (node (node (lf 21649239701) (lf 30118821966) (lf 21649239701) (lf 21649239701)) (node (lf 25684698779) (lf 12116141563924) (lf 25684698779) (lf 25684698779)) (lf 30724709) (lf 208165)) (node (node (lf 10351222039006726) (lf 15347303339044) (lf 10351222039006726) (lf 10351222039006726)) (node (lf 25954181793) (lf 14318926078012) (lf 25954181793) (lf 25954181793)) (lf 65919723) (lf 201065)) (node (node (lf 8199099917) (lf 8175711867140104) (lf 8199099917) (lf 8199099917)) (node (lf 28105873039) (lf 6697285060158502) (lf 28105873039) (lf 28105873039)) (lf 16593399697616) (lf 34139077686)))) (node (node (node (node (lf 5509637) (lf 34154282096) (lf 5509637) (lf 5509637)) (node (lf 31855040141) (lf 7328538688497676) (lf 31855040141) (lf 31855040141)) (node (lf 32401366729) (lf 6908254392180778) (lf 32401366729) (lf 32401366729)) (lf 65399509)) (node (node (lf 45161098) (lf 8739490753450024) (lf 45161098) (lf 45161098)) (node (lf 93751) (lf 8175712404011020) (lf 93751) (lf 93751)) (node (lf 113307) (lf 16380497262648) (lf 113307) (lf 113307)) (lf 33354305)) (node (node (lf 16001549) (lf 7894518477127738) (lf 16001549) (lf 16001549)) (node (lf 17071675) (lf 12116681580580) (lf 17071675) (lf 17071675)) (lf 29151847) (lf 210235)) (node (node (lf 7663276581) (lf 15349722413104) (lf 7663276581) (lf 7663276581)) (node (lf 60661447) (lf 6274522567693348) (lf 60661447) (lf 60661447)) (lf 33350255) (lf 210303))) (node (node (node (lf 51726981) (lf 28494047256) (lf 51726981) (lf 51726981)) (node (lf 16540203) (lf 16789063919628) (lf 16540203) (lf 16540203)) (node (lf 32939281045) (lf 6909079025907754) (lf 32939281045) (lf 32939281045)) (lf 127609)) (node (node (lf 40708755) (lf 7893829403307052) (lf 40708755) (lf 40708755)) (node (lf 8739122729) (lf 11703823127566) (lf 8739122729) (lf 8739122729)) (node (lf 48671) (lf 8390123615475772) (lf 48671) (lf 48671)) (lf 209815)) (node (node (lf 7824008820896910) (lf 8952249476235328) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 17062194719) (lf 12117486886954) (lf 17062194719) (lf 17062194719)) (lf 16267907625) (lf 209223)) (node (node (lf 23800924809) (lf 7328125834763272) (lf 23800924809) (lf 23800924809)) (node (lf 31329718981) (lf 8175028430464036) (lf 31329718981) (lf 31329718981)) (lf 17486886587598) (lf 27690310686))) (node (node (node (lf 9808654857) (lf 8737565265909790) (lf 9808654857) (lf 9808654857)) (node (lf 29130255) (lf 6626088192068620) (lf 29130255) (lf 29130255)) (node (lf 126663) (lf 6909079831214128) (lf 126663) (lf 126663)) (lf 128699)) (node (node (lf 40185479) (lf 32261070906) (lf 40185479) (lf 40185479)) (node (lf 8202774059) (lf 8315762967077902) (lf 8202774059) (lf 8202774059)) (lf 58983) (lf 218397)) (node (node (lf 20079519484420) (lf 15346491738124) (lf 20079519484420) (lf 20079519484420)) (node (lf 17480567057566) (lf 16791216646192) (lf 17480567057566) (lf 17480567057566)) (lf 33481396905) (lf 212315)) (node (node (lf 31455795371) (lf 6626362533106696) (lf 31455795371) (lf 31455795371)) (node (lf 21272077) (lf 8390120394250276) (lf 21272077) (lf 21272077)) (lf 29663793) (lf 98368))) (node (node (node (lf 3938827) (lf 8456091629279272) (lf 3938827) (lf 3938827)) (node (lf 32258742440) (lf 6697144131543052) (lf 32258742440) (lf 32258742440)) (node (lf 65385173) (lf 6909080099649586) (lf 65385173) (lf 65385173)) (lf 33616410812)) (node (node (lf 11015690987656) (lf 33341632596) (lf 11015690987656) (lf 11015690987656)) (node (lf 33737762475) (lf 13078214245396) (lf 33737762475) (lf 33737762475)) (lf 28625477) (lf 197931)) (node (node (lf 24471752326) (lf 15972892200996) (lf 24471752326) (lf 24471752326)) (node (lf 25953919136) (lf 16243339876414) (lf 25953919136) (lf 25953919136)) (lf 62772939) (lf 209257)) (node (node (lf 6588484109) (lf 7331836686534664) (lf 6588484109) (lf 6588484109)) (node (lf 32132404879) (lf 12941557526566) (lf 32132404879) (lf 32132404879)) (lf 16593398636720) (lf 26893914176))))) (node (node (node (node (node (lf 9739) (lf 34141699136) (lf 9739) (lf 9739)) (node (lf 8199096845) (lf 11014211902476) (lf 8199096845) (lf 8199096845)) (node (lf 8389164252630158) (lf 7331290957248550) (lf 8389164252630158) (lf 8389164252630158)) (lf 65924851)) (node (node (lf 53287563) (lf 32256352296) (lf 53287563) (lf 53287563)) (node (lf 21035958691346) (lf 8597100238495756) (lf 21035958691346) (lf 21035958691346)) (node (lf 65385161) (lf 7331430006815794) (lf 65385161) (lf 65385161)) (lf 6885977045520137278)) (node (node (lf 15899) (lf 33348972656) (lf 15899) (lf 15899)) (node (lf 8809037429298330) (lf 11702189970452) (lf 8809037429298330) (lf 8809037429298330)) (lf 62247653) (lf 203057)) (node (node (lf 86569) (lf 28364533802) (lf 86569) (lf 86569)) (node (lf 11406619797654020) (lf 16798732839016) (lf 11406619797654020) (lf 11406619797654020)) (lf 121453) (lf 205711))) (node (node (node (lf 18098693) (lf 8947708622027800) (lf 18098693) (lf 18098693)) (node (lf 31856089741) (lf 11703822603276) (lf 31856089741) (lf 31856089741)) (node (lf 32271082190) (lf 6626916852327466) (lf 32271082190) (lf 32271082190)) (lf 31780407)) (node (node (lf 9505144613639174) (lf 8952246255009832) (lf 9505144613639174) (lf 9505144613639174)) (node (lf 5588619561984091158) (lf 8316587332369420) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 108187) (lf 8316593774820412) (lf 108187) (lf 108187)) (lf 31777345)) (node (node (lf 81439) (lf 8741142436823098) (lf 81439) (lf 81439)) (node (lf 17071647) (lf 15964972306468) (lf 17071647) (lf 17071647)) (lf 64869095) (lf 198973)) (node (node (lf 14103628297) (lf 16383604743228) (lf 14103628297) (lf 14103628297)) (node (lf 10890807817) (lf 8315216164049956) (lf 10890807817) (lf 10890807817)) (lf 34288819947) (lf 209281))) (node (node (node (lf 10231303) (lf 6556820569615384) (lf 10231303) (lf 10231303)) (node (lf 29123111) (lf 11288799365132) (lf 29123111) (lf 29123111)) (node (lf 45591) (lf 8597928898754602) (lf 45591) (lf 45591)) (lf 17144231350488)) (node (node (lf 22295061) (lf 8950597524426796) (lf 22295061) (lf 22295061)) (node (lf 16255315481) (lf 6626088460504078) (lf 16255315481) (lf 16255315481)) (lf 115297) (lf 208137)) (node (node (lf 30249665183) (lf 8952250549977160) (lf 30249665183) (lf 30249665183)) (node (lf 34276212411) (lf 13491876431914) (lf 34276212411) (lf 34276212411)) (lf 6489413298764681256) (lf 213327)) (node (node (lf 15966585310372) (lf 12116138418184) (lf 15966585310372) (lf 15966585310372)) (node (lf 8177645701663940) (lf 15964957601828) (lf 8177645701663940) (lf 8177645701663940)) (lf 29679209) (lf 25813876776))) (node (node (node (lf 9293627408781828) (lf 33327476766) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 29647405) (lf 11701116228620) (lf 29647405) (lf 29647405)) (node (lf 25473621) (lf 8597929704060976) (lf 25473621) (lf 25473621)) (lf 65918651)) (node (node (lf 48053911) (lf 30115151936) (lf 48053911) (lf 48053911)) (node (lf 25685227187) (lf 7331287736023054) (lf 25685227187) (lf 25685227187)) (lf 124645) (lf 217375)) (node (node (lf 30646816933) (lf 18812268556) (lf 30646816933) (lf 30646816933)) (node (lf 17071665) (lf 25274906680) (lf 17071665) (lf 17071665)) (lf 8742248285573288) (lf 213345)) (node (node (lf 6588487205) (lf 6626912288924680) (lf 6588487205) (lf 6588487205)) (node (lf 22825623128076) (lf 12116922753062) (lf 22825623128076) (lf 22825623128076)) (lf 32409244369) (lf 122992)))) (node (node (node (node (lf 75397) (lf 33338486856) (lf 75397) (lf 75397)) (node (lf 23801976485) (lf 8383657542163468) (lf 23801976485) (lf 23801976485)) (node (lf 25469519) (lf 8597928361883686) (lf 25469519) (lf 25469519)) (lf 125557)) (node (node (lf 44906123) (lf 7050091124785192) (lf 44906123) (lf 44906123)) (node (lf 25146779283) (lf 8315762698642444) (lf 25146779283) (lf 25146779283)) (node (lf 38427) (lf 8600953629495346) (lf 38427) (lf 38427)) (lf 17557085609182)) (node (node (lf 15482395) (lf 7260786921075766) (lf 15482395) (lf 15482395)) (node (lf 17070637) (lf 6626913899537428) (lf 17070637) (lf 17070637)) (lf 64346853) (lf 210231)) (node (node (lf 14103629349) (lf 14526160865322) (lf 14103629349) (lf 14103629349)) (node (lf 30654171780) (lf 6203878945082404) (lf 30654171780) (lf 30654171780)) (lf 62248621) (lf 200053))) (node (node (node (lf 43324037) (lf 7470652178059288) (lf 43324037) (lf 43324037)) (node (lf 6626779844921484) (lf 12940773193740) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 124627) (lf 8315766725174314) (lf 124627) (lf 124627)) (lf 65400551)) (node (node (lf 27690344074) (lf 24472742956) (lf 27690344074) (lf 27690344074)) (node (lf 25683644055) (lf 8317824282959884) (lf 25683644055) (lf 25683644055)) (node (lf 8811378329097370) (lf 8317006091683900) (lf 8811378329097370) (lf 8811378329097370)) (lf 13519473671716928)) (node (node (lf 21650814607) (lf 8953897938382906) (lf 21650814607) (lf 21650814607)) (node (lf 8471211551) (lf 22322114598) (lf 8471211551) (lf 8471211551)) (lf 62770887) (lf 211265)) (node (node (lf 14107824649) (lf 5990982246471688) (lf 14107824649) (lf 14107824649)) (node (lf 5912387943877871624) (lf 7330466055086116) (lf 5912387943877871624) (lf 5912387943877871624)) (lf 34288819919) (lf 32252157976))) (node (node (node (lf 52236935) (lf 8952244107526168) (lf 52236935) (lf 52236935)) (node (lf 29120039) (lf 8174063136557068) (lf 29120039) (lf 29120039)) (node (lf 111303) (lf 12255703884848) (lf 111303) (lf 111303)) (lf 33484820696)) (node (node (lf 28494080658) (lf 32260022326) (lf 28494080658) (lf 28494080658)) (node (lf 10985779033828392) (lf 12113701527566) (lf 10985779033828392) (lf 10985779033828392)) (lf 30255981217) (lf 214297)) (node (node (lf 15418974878872) (lf 8953905186140272) (lf 15418974878872) (lf 15418974878872)) (node (lf 25684700831) (lf 16790411339818) (lf 25684700831) (lf 25684700831)) (lf 33481412265) (lf 214357)) (node (node (lf 15966585309320) (lf 5992631513925640) (lf 15966585309320) (lf 15966585309320)) (node (lf 8177645701663880) (lf 7331290688813092) (lf 8177645701663880) (lf 8177645701663880)) (lf 29678185) (lf 32256352296))) (node (node (node (lf 27022144137) (lf 8738527338591262) (lf 27022144137) (lf 27022144137)) (node (lf 10703754299201576) (lf 8174475453420556) (lf 10703754299201576) (lf 10703754299201576)) (node (lf 25473609) (lf 8317004481071152) (lf 25473609) (lf 25473609)) (lf 64346845)) (node (node (lf 9855475836790792) (lf 30117249096) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 25416263323) (lf 8390117441460238) (lf 25416263323) (lf 25416263323)) (lf 32542149860) (lf 202021)) (node (node (lf 85543) (lf 14522665423892) (lf 85543) (lf 85543)) (node (lf 11263474171670576) (lf 32791128120) (lf 11263474171670576) (lf 11263474171670576)) (lf 28628523) (lf 197987)) (node (node (lf 8199099941) (lf 6697968228399112) (lf 8199099941) (lf 8199099941)) (node (lf 6020685853485732934) (lf 8315628749348902) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 32408720049) (lf 25817546806)))) (node (node (node (node (lf 19632032900) (lf 34145369166) (lf 19632032900) (lf 19632032900)) (node (lf 23264578189) (lf 10189287729164) (lf 23264578189) (lf 23264578189)) (node (lf 29663817) (lf 12117459623978) (lf 29663817) (lf 29663817)) (lf 65399539)) (node (node (lf 23122482308) (lf 8738940997632040) (lf 23122482308) (lf 23122482308)) (node (lf 32528492178) (lf 6697968765270028) (lf 32528492178) (lf 32528492178)) (node (lf 113363) (lf 14318905096248) (lf 113363) (lf 113363)) (lf 8989227831901374)) (node (node (lf 49100435) (lf 7261748993757238) (lf 49100435) (lf 49100435)) (node (lf 50690733) (lf 8316450967156756) (lf 50690733) (lf 50690733)) (lf 64342693) (lf 202041)) (node (node (lf 7661178377) (lf 16383600024618) (lf 7661178377) (lf 7661178377)) (node (lf 11477125175479814) (lf 7329778860313636) (lf 11477125175479814) (lf 11477125175479814)) (lf 62245549) (lf 199555))) (node (node (node (lf 51714693) (lf 25809682456) (lf 51714693) (lf 51714693)) (node (lf 8316454338906252) (lf 15964430192652) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 11970669802988612) (lf 15965762908202) (lf 11970669802988612) (lf 11970669802988612)) (lf 66973415)) (node (node (lf 13380115) (lf 32257400876) (lf 13380115) (lf 13380115)) (node (lf 16930540709014) (lf 8601223407130636) (lf 16930540709014) (lf 16930540709014)) (node (lf 49759) (lf 8388199470112828) (lf 49759) (lf 49759)) (lf 205711)) (node (node (lf 25677344399) (lf 8458843629594688) (lf 25677344399) (lf 25677344399)) (node (lf 17062196767) (lf 16240118650918) (lf 17062196767) (lf 17062196767)) (lf 8671741968485542) (lf 204101)) (node (node (lf 23800925833) (lf 7327988395808776) (lf 23800925833) (lf 23800925833)) (node (lf 29180138181) (lf 12254093272100) (lf 29180138181) (lf 29180138181)) (lf 16524813913294) (lf 25005945886))) (node (node (node (lf 43855495) (lf 8455815409192990) (lf 43855495) (lf 43855495)) (node (lf 16535055) (lf 5992769489751052) (lf 16535055) (lf 16535055)) (node (lf 126675) (lf 14317294481456) (lf 126675) (lf 126675)) (lf 130811)) (node (node (lf 14430743) (lf 27697650746) (lf 14430743) (lf 14430743)) (node (lf 95803) (lf 6626913094231054) (lf 95803) (lf 95803)) (lf 15491735330976) (lf 212253)) (node (node (lf 20072003291652) (lf 14527762571272) (lf 20072003291652) (lf 20072003291652)) (node (lf 13219823971486) (lf 15966582919216) (lf 13219823971486) (lf 13219823971486)) (lf 33483510473) (lf 214359)) (node (node (lf 25144153739) (lf 6626087655197704) (lf 25144153739) (lf 25144153739)) (node (lf 61710027) (lf 8597928093448228) (lf 61710027) (lf 61710027)) (lf 29678129) (lf 25009615916))) (node (node (node (lf 7048439726935172) (lf 8459663699918878) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 32397157033) (lf 6274931663331340) (lf 32397157033) (lf 32397157033)) (node (lf 31765017) (lf 15966836650034) (lf 31765017) (lf 31765017)) (lf 33618516188)) (node (node (lf 21649239689) (lf 32266313806) (lf 21649239689) (lf 21649239689)) (node (lf 25684694683) (lf 12253580518420) (lf 25684694683) (lf 25684694683)) (lf 27576901) (lf 197927)) (node (node (lf 24606232199) (lf 15348108648484) (lf 24606232199) (lf 24606232199)) (node (lf 25953657505) (lf 15968193531964) (lf 25953657505) (lf 25953657505)) (lf 62248651) (lf 202089)) (node (node (lf 14645746219) (lf 8316449356544008) (lf 14645746219) (lf 14645746219)) (node (lf 32132931271) (lf 7330603762476070) (lf 32132931271) (lf 32132931271)) (lf 16593399697584) (lf 26892341306)))) (node (node (node (node (lf 9703941) (lf 34156379256) (lf 9703941) (lf 9703941)) (node (lf 25413638821) (lf 8313701114325004) (lf 25413638821) (lf 25413638821)) (node (lf 32405562063) (lf 8174891796815914) (lf 32405562063) (lf 32405562063)) (lf 64342741)) (node (node (lf 23122482308) (lf 8950596987555880) (lf 23122482308) (lf 23122482308)) (node (lf 8470687283) (lf 8316449893414924) (lf 8470687283) (lf 8470687283)) (node (lf 114379) (lf 14319173532728) (lf 114379) (lf 114379)) (lf 33350241)) (node (node (lf 38124660748) (lf 8738943413551162) (lf 38124660748) (lf 38124660748)) (node (lf 8740697631) (lf 12254120535076) (lf 8740697631) (lf 8740697631)) (lf 27577895) (lf 212283)) (node (node (lf 6587435529) (lf 15972895346736) (lf 6587435529) (lf 6587435529)) (node (lf 54365831) (lf 11704337454116) (lf 54365831) (lf 54365831)) (lf 29679183) (lf 211867))) (node (node (node (lf 6907426824589445) (lf 30104666136) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 12867087) (lf 5851894561392652) (lf 12867087) (lf 12867087)) (node (lf 8600134121530564) (lf 7331291494119466) (lf 8600134121530564) (lf 8600134121530564)) (lf 31779433)) (node (node (lf 47000211) (lf 8456779360922668) (lf 47000211) (lf 47000211)) (node (lf 8739122713) (lf 12116139991054) (lf 8739122713) (lf 8739122713)) (node (lf 115423) (lf 8601229849581628) (lf 115423) (lf 115423)) (lf 222127)) (node (node (lf 7824008820894862) (lf 8742242753765440) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 33324575) (lf 12254925841450) (lf 33324575) (lf 33324575)) (lf 6489413298765219880) (lf 213321)) (node (node (lf 31319216805) (lf 7328538151626760) (lf 31319216805) (lf 31319216805)) (node (lf 31325522569) (lf 8315765919867940) (lf 31325522569) (lf 31325522569)) (lf 123505) (lf 32253730846))) (node (node (node (lf 9291426234108932) (lf 24469072926) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 10633247847371814) (lf 8174200575511564) (lf 10633247847371814) (lf 10633247847371814)) (node (lf 102039) (lf 7331292299425840) (lf 102039) (lf 102039)) (lf 66975475)) (node (node (lf 48050839) (lf 33334816826) (lf 48050839) (lf 48050839)) (node (lf 8471209515) (lf 12938336301070) (lf 8471209515) (lf 8471209515)) (lf 58987) (lf 220445)) (node (node (lf 20079520532996) (lf 14522663326732) (lf 20079520532996) (lf 20079520532996)) (node (lf 17480431529118) (lf 23932727346) (lf 17480431529118) (lf 17480431529118)) (lf 8742248285587656) (lf 215387)) (node (node (lf 31452124810) (lf 7330049980126216) (lf 31452124810) (lf 31452124810)) (node (lf 28615237) (lf 6204154091426854) (lf 28615237) (lf 28615237)) (lf 6633282059200667696) (lf 102472))) (node (node (node (lf 11278859) (lf 24471694376) (lf 11278859) (lf 11278859)) (node (lf 32262677164) (lf 6908250365648908) (lf 32262677164) (lf 32262677164)) (node (lf 56994457) (lf 7331292567861298) (lf 56994457) (lf 56994457)) (lf 17212680288444)) (node (node (lf 14864921996436) (lf 34146942036) (lf 14864921996436) (lf 14864921996436)) (node (lf 6697975103968410) (lf 16239310198804) (lf 6697975103968410) (lf 6697975103968410)) (lf 28625445) (lf 203051)) (node (node (lf 30917873831) (lf 14522670142502) (lf 30917873831) (lf 30917873831)) (node (lf 25953394848) (lf 16244145182788) (lf 25953394848) (lf 25953394848)) (lf 62772907) (lf 203117)) (node (node (lf 14642600485) (lf 8177086256685064) (lf 14642600485) (lf 14642600485)) (node (lf 32132402831) (lf 14315952304166) (lf 32132402831) (lf 32132402831)) (lf 16593130201264) (lf 27699223616))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x393ce4e18853972768b694accae62cc4d6335880113c0c6e64e54bf302983be2e2c9d20c2442b10a8e2a340816a4ac93b20da8f020ef8af22bf8b8a2fc4f03685842b340816a4f2843210a81164fe93b20da93fe2ed8f0110ac16a4f284325008d0210a93b20da93fe2e98f032ff8fcd26dc6860f1442b05a93ca4f6842a4f986d210c940238a9a222dd85ae12193f617993d22eb86223938e523598d6e3858f0268d89b626f8b1568dc5421445a2305a93ca1239405685c01a0429a354fec16a4f2848a4de52b305a9a164f24bf32fc916d4abda6e4fe50fb09b815538ac3ca05a93ca38a93e610083d2101936e4ef9402042940938ac3ca05a93ca38a83ca04a936e01a92ae4ac813e33a8cda6634f1f3c78f323ba4d0334083ca6884e2b500840a0f6936e4ef806a042813d369cf2e3854d7f35f8da5340ce2a4f64cf333c89363404e2b38a8a260b590fa4db9a6a4f980726954e2b69c8e296a3c0b22314e2b50090fa38a5a8b2928ac569dca4a2b04e6f39b8f233c38f2143ec06a43e845a69d82d535acd6a1885a77500816a4f28a1a4ff8ba60d58bfe44350fb05a93ca0b48a1a28993fe5008ba60d58bfe43e5a6b69c93fa69d8a265009a6a6a1c06a11482c969dc2ce10a9a756a0c0a60c04e0b3cc8e0969fc2fa0bf802227483c569eca2e0b35a774ef816a4f28ad211f9a76029937969dd3be05a93ca2b484820c08a625014f0705f9a3d35ecd7a3c14def3cb8ded69cc07a28c82d568dc2da28c9a364fe5a6b1f2936d696c0aa1ff8a5e1d04aeb2ba8aee2575a534ef93ca2b4847a15593f5074c9de00b82f6277802e31d81d215d4c2728b8c0a0b6801e14b416b309836205a5a470d89a420b489c62729a45690c016006830268ec9d20ef416b05a9a2368b93fa0b39a3a0b2540b2bc83bd309c16a4ec8c2650293f5684c16e143540b125940a4ef5a0700682d9502c4b212b9a1135ada523934c27309940a35a940228b816a0b6806a01e8e2b690936d386c06a0b64d6b4ec8d6a2f29406386849e4ef4e1b2f2940605a8af20ef811612d937935ada2205a84fd309d3b2386816a4f68c264f48e2a14e85464fd9a064f98d6a4ff837e28682d201a9a5935ad3da32189ea0cc8a3e35a9a6a29f5a6f01e8a321c75a6b05a9a6a2e7940169acb7e2898b322b98b8e501537f01e8a321c84d6b4f68c8627a8e1a4df8eea35a8f1e30a886621a93fa699c07a28c872538ace1a4df816a38a886a4fe9a6301e8a320b64e2b4ec9a620df93fe28f93da32189ea0c38e2a2df8a7e69a8ee938ada620df93fe05a93da32189ea0c39a6638a9a6b35a8f1e30a5a674f6859e1b084fd698ce1a4df816a4f69a2e4fe8a0221a9a624ff8c8630a833228f8f1e35a8e2a3ba859e29f86c22df84f5698c16a697ca1a0b35a5b4db9a5708e937d694cf2e37e4e272bc8b31309ce1a4df816a4f6816e30085421458e163598f1a3899a2e4fe8a0221a8c823094e2705a93da1508c02386937e05b85163858d663b98e260c3837e4ff89ea3218a3e1678a7e1b08b7e13f4e1b05a80723869402662ca260b64e1b386936e01c816a0b283624ec998a4ef812e040849a4de598b05a998a386936e693c10a0ef5a470c09a3300883bd386c07205a82da28c9a4137fc8a615d416b0f2844610f844210794024f9936e4ef8ade03f9a4668c93fa28c82d60c383620df93b24f693fe28f9a4e4df816a06889e6219887a5028c8630a8f1e35a8eea2a187461c7416b05a817e4f485ba15083aa37f8f26386850d693d36e08e93e5692c96a2215a33110936e1119a31691c07a690c7ca4fe5a3f302853168ec06a68dd36e2899a331f2940168bc07a28c82d168ac06a04d5a2732293d9688c6ea4e54ddf3bf8f263775a1f2c181220f05a1b28b8c0a14c801e0b65a17122848e684d37a5019a0f0459a0b2bf83bd681c5ce149852a00789ce0b65a033cf8dc13abca2233b41632248dca3ca8ead057c15e008816164fcc0a3105013404882e2069029404d01a20890111b1da0264f86c664b5a031b286d665159ff2af837e283846d67ec89a2258112046895d67dc11667ccaf20f1499f25f899e34789522004ad34ec93ca11d93bd2b3cad22718acd67bc97e21688f223159bf26099bd1dec10a108812d1d8c77a1d888c567acafe2db59e72c083bd678c60e333ccce33289dd669d9a60a087a3089802d1e5c7a22278795677cafa2bd895d676c91208059d72448205674cece2a3cf363a64a8b2a389b22a259cf3a78f2a36c59cb36b8f363b359c71ec8811670c9862318d1225759bf1cc880d66eccc634959b732e8cfd66cccc630585312ddcafe0f14b732dd89d22dc59af3708f3e365460331c86b5082c91608141fb08288a607e45e3178811e0f045ff180895a17f59ab2b78b15669c1c20888281668ca122af599725e820e665599f2c78b2e277599b08a8275665c646664c1b20954b8b50194022e293c9663c106043895d662c9ca661c0720b659830198131) (ReplayFast.packedGroup 6 0x239896f25b89911c4c96a1c45ab32619ab16e7c9166e75a572629a556a8c9866a8455b299855964fca2e64f5bdf29899e966ec98666e59c726099c5306c85e3064187218818526ac97e26a49a725f89a5268c97e268488b2168889220c85a2204807260880526bc97e26b480b2608809200c982200480f260880d204c9822044d2f2618d2d347c9863474d272618d25082c1be082427f262827d09cc98a09c4277262827509ec98a09e4d232618d2134ac98634a5b5b1a79b596c3cc666c35a471079a456c8cc96324887e3159b210a0c98a0a047371cd88c56f6c90e2ab8c8d6f5c05603847132168c3e1c45ab331b9ab16f4cc3e30c9ae96f3ccae5015bcb2c69b356f1c9821cc88c56f0ce3e3715acf16181ae6b35bbf3168c9d6eec1be0804bbf3238cee29c8b0e2ef5bb725e81aa0955bb30639b01673ccb632c89dd21cc8560639b0267388716dedb7a3245bab02e85926ea5baf2779aa63158c8d6e9cb226e94dbf3998dbd6eac18e0779a9a6c05b972599b956e9cb1a2775ba32599b31190c57a1905b9f3188c9d501c98a1aa94056e6c85621c5b9725f82962695b930639acd6e3cdae3985b8b2b99b35692c8fa6925b872458c956e0cc5a3254d730048ec635c5b7f28389dd6decbc233c599325e867a66446a326186a16ddc97a19c99913a2cf3e3a241e76639b41077c1e622381dd6d7c6766d75b732599b3f25f828a6cf5b6f2488241692c85a692464313486421b74f133c58f116dac8a62308c9521fcc5e2a48c8d1c4c71221f5b6333c9b623255a4b30e9a496cbc8da6cb5b6760587c652e5b632c88b1a6c65b5f0b88551380cf163805b5b26281ce08a828115acc1e33c456715988c215a5b5724d893a18159e326299e16d4c97e6cf5b4f1fd815d6b6c93a24a9ad96d2c98632b8c721a58d2138fcf3638f5b47215870621b5b430158135387cf3e3875b3f24289a56cec72a3aacf3e3aa88916cdcc6631b89dd6ccc97e21089022684e933c58e916cbc18e0785b2b25f9aa16c9cc623255b232a89b1e2775b171899b156c7cb1a32d8ced666c98a1a2999937ec85a37e4dd33998dd13cac95a33d4e233ca8e213b4ced2367cf2a3675b1b3178c562775b1732e8cf56b8c9861a682762568d21370dae23705b133308cbe2775b0f2178cbe3065b0b12a98c9221c85a2215b07216887d6c0c21a18582416a6cdae36659af08381aa6a6825503dd9ae07840f303c801603d5aff32b896633d42ef2928a0e0bb5aef316898630b8c3632b9aed6bec18e6afc8566af5af73169af32618cae3485aef3479aeb2d38b562775ae724581fd6b8cf3e3b25adf26286926b6c1ce09d5aaf2459aad6b3c8da2159acd6b5cc626b4c90e2ab8c9d3cecf3e3ce59e31a781ce66646a31a899e16b0c97e6b04e9b25e863e087825539fce9a3cd8e7d6adc9166ad4e9f3ca8e9d6b3c8760789acb3a68f363665ac73318c5a261868e3485ac32419aa16afc8766aece9e3ca8db20905ab70a181b607f5ab32928d1d6abc1be07f5aab3259aa730b8c362774daf3cd8dad6a8c9662695a9f08399966a6c2426a5cdc23cf8da96a4c8fa3255a570898275694c0520ad5a330429a09689ca6a29988c5688cafe2da59e3331940731c8d21500c9d24ffc09a0c053fb019813d4fdca0e2b053db2848ac110dca0e2cc43c304284360f04e0b3828dd94f4ca564fe53cb3228a7d4efcc8a2e38a7d4deca622da536f047895d050ca1e33d413b04e801a05052af24388c5459c9160804f032988afe68c830926fcaf20ee455b304855a26f83053bccbde2838a560dc8ac139ccae611b4e532f48ac1393ca560dc9a81267c89e228899d38acf0e3944e172928b69381c2661ab4dfb258888535bc1160ef4d6b663813d359c0160554d033b18e710eacb820ea4ca321a870d2b4c9d2276830a26fc02614d442b008802a0c289d614d43ab2b68b150bbcbc22b1416b3c08d022b4836a4ff93da10a93be0c3816a501853a6949a924f48ca20bb85ba4f9845611494024db83aa1678e3235b8ef22a287ca1d192ad0eacd022b4836a68993fd0bbcca205a842a5019a524f493be14e8f0238a82ee26f8ade144940238584563598e4e4f942ef328842a3c093be38a82ee115845a4f9936e03f8d6a0ea42ef05a9a923408ad20da82ee2ff91b90bbcd022b494060bb82f205a842a69493be4f2847e4de8f020b082c637e84520409a566784dfb10a93be05a93ca3408ca26a48e2a0c3936e03f83aa37e8d6638184dd328c16a4f286da4f64c9332488a23284f0305a93ca3c093f610a847a4ef4f0368893e64f6816a4f286da38a8f024594eef3c98eed501cad210a93be05a94064f25a932b4816a4f28d020da8bb64ff5a6b08c9a5708b802d688c16a4f28ad24f686d2184842a4ef8e2a4599a224f485ba45885fe1a19405688c16a4f2842a4ef9a2211e93f5688cad210a93be05a93ca1559407120847e501937a685ca624fec0a60c24ad310a816a2b453b328682d9)) (q (ReplayFast.packedGroup 6 0x45fdaf22289b2a6d28626305862e45f55ab6639dba04b551b12584a25f89a1656a517f1be84ee546967d45ed17a352917d546dd3e54583a63529169545cd4a46d5457515858e45783a6464545741883a641a50bb6d2862642e8c1659f517345c91a275691bd42eccae34986fa2f28ce26bc9b4a189862e31b8cae3498ae62db8c162309af66cd8a0e289813a5b190ba09f87f658f94560f89171515d51a5458bb274f50bb42e94560f8963d5b1d6c66478c8263b56c73228c7e63c518b2289b062889b35460d17245a8d4a45b50bb46291825b190b977cca260b35def25a8b2230f8ced77ad17246f83b6196968b0e99689779c06e778c10204c5ddf0428131776cbfe1fd8bed775c0722225dd301c807a2204d2f0c28c6e2988d2d773ccfa3cc8cf5772c5fe18182320ef5c3b70e8dc5770db067708885771d99e33e4c1714a8c163048d21770c0760655dbf24d893a18247b31ec802d5a6c47e124969959cc48a59c5dbb019806e2204f3332b9bca3cc5d93764855176dca0e0e447a3070827e09e81ca1e85db36cd8d29745c06a7455daf0408159239c8e66cb5dab2a09da73b08de9768c68a08a8605767c8a622f8799766c9da31041c308881c209d41870888185765c52e00a83bd08fc8ce3719a0236b8a8e3b2823e6e687c225b5d931238d0d763ca82762c0c2761cd8a3bd5d831fd884d75fc05604c5d7b1ea87e175dcb2a33e5d732599cad75bc22e14b5caf6bc8cae3198cf672b8cf975acc1614b5bd30729bd103dc18e236820e03d5b3b25c9b396e4c1ae6e45d670839bb5758cb2a33c5d5f1ca8161264c9da2cc40f706c80f62645d5b19683a661449a722989a5755cb2a11c5d4b7529d5a755983210394c5756c3ce0fe83f65345d570f783e253d5d4b752975a52183ea5cd5d4b75294821009741754c3ce0ff83f66215d4f0f783e66315d4b0f583d25245847633950e0fa9845751c072750ca2e0b656c719796c574fd1ba0e9916d74ecd324945d3706a80f66ed5d3332c8cf91d9c7821d988c574bca5229388c5426c8ce23688d24265d2b28b8c41749dcda673520f7489d0e4858d3e4835cdb2849cd9748d20a4808d324815d1f3f38d323f55d1b2ca8135745ca2611682d9743dd0e3529d1334d9211743d20234c9209742c98a26186bd078c1ae0785d071c19b99740c60667985fd73fc01a0ef5cfb20f89a910ec43a50258fb0ec89dd587d61e21a98f9069c626737419f069801e0675cf7295830973cc01a0395cef2419b2573ace5a36a5cbf259890672f5ce73079b812fcc1162fc5ce320199e9737c6861bc5cdb2838cf1735caba2145ccf7338cf1734c09a6f55ccf2f78c91732daea3475cc70188725730c4ee1bc4253052825172fccae3169af634786e66e08c9e33e9cbb30d8c2e2929ca572dc7066555cb33488d2a6e08c9e3308cbe2928a122775caf2878c4172aca1e729cae62775ca33318605727caba3275c9b1a59b123485c972d98b6227741932219b0633b8192724ca221c759930839991723c20e0955c8b1d088c5721ca2a1c55c8308382416f2cb226f25c7f23081fd71ec06e71dca2a1c84f2f1ca8f2d71cc91671bcab23275c6b32196d905ac74a29c875205a4dc3370896d719ccae718cc5a3475c5f2c38ced148c5223065c5b22788be0804aab2aa89dd715c8c20814ed73a48ed5714c1b60815c4b7128875713db9a712ca8e3b3896d711c65e0878991710c7322135c3f026838d240c90221089ad70ecdae08f4ed332e8cf9239ced22395c371aa82751f3c7021f35c332ac8c9170bc9022695c2b0bc8c7629b5c2702580e5708c6a67065c1f03980260655c1b3318d21705ce923735c133c98799077daca0775c0f1eb8b522005c0b08a82811d7c75e39fce7e21b5c0767787fa1ed5c031cc88056ffc87e6fed9ce33d416b05a839d6fdc0621c65bf32878c996fbc10204f5beb24189a1336ccda2575be723c9b296f4c1c200b46b309c822a1ac5b5f28a871d694c96626a4e0b0ad8e0a1374187070818567fca620c259af2c38cf1669ccae3494f0f0639b2e1c18f0d3adcd723ad4f4f31c8d213d2ca161c74f3f25888f22684f3732b8d1d3ccdbd23474f2f1ea87dd3c9c8ba3274f1701d871d3c3daca6e64f0b6738d1d3bec05a01888813b8d9fe2b34edf25e99ad3b6c98a6694e873149b5d399ca0a69443ab27983a9096c97a0964877215887521bc85621b425325e8251343c97634347df25c87dd1f8c9721f84e4b3998e4936eceda36e4d873c98d8538bcf2638b4e6b3cc8e69376cf323764e833c58e8535dcf3635d4e7b3cd8e81396cf3e39e4e3b3cf8e391cbce5a1cb4ec73968f4d3b0ce5a3be4e773968e75362cec63624ebf3c38f4938ccf0e38c49c33cb89c1358cf2e3584ebb3cb8f09395cf2e3954d933cb8d91270cede2704eb73b889c1249cec22494eb33af892539eceb62494d773ae8925224ceb2224472f39e872d004cd760045be328f82e9264c1b2095c97a09548e7) (ReplayFast.packedGroup 6 0x61497c2616906b151906946ccb2e04e50bb55383ca04e8cae0f090ba2878cf62728a2646c9dbe12f9b4a305948a5b1984e10394c95b1c3de0f89511522d73a5dc83ea522559f567979e0f89535583c3ca13e559f0fa83de52654db61f94da103974546cccae0f083ca6bc8c663499b4a46c50bb0f289ca12f83c26bc8c6632b8d266d28cfa33c8a2e04e90ba46cdd9646c50bb76f8c1642e554f0f09af23198cae3499af66cd8ae633e8cf225a8c41178d54e17894d20f99491178c3f2178554f54f97a60f89885549d5260fa840e5d3552753883de52850b713e906304c846d3ebd8f661384965f94d2f64585b66174b632798ba22c5454b64397ee125985504fc4be0f09af222e88a232b8d266d2854a2d38b622b98afe5498cfa76f8d2e2b48966005802202690b604f86f221383720d8879e42e901263f990e61585b63eb454b6bc9b3632b9af22288eae3499b4a6858c6e41882fe34b836e00580260f086f66bc88c22289af61529d72068893a08082820a6552731b82fd53ec31e0ca9759515cbc24fd425f097811205553db4f6945662583ea55354570fb841a53553db65398760fc952d46cddca546518b07c80e145eca260b451732ec8a8145bc7f62db50b713886f114fc8ce71244bf14f84be4188e0313a8fa512fc3c2152896614f9af612f86f2138918116ecc8a54844bf12f83c26bc8c6e6bd865e38090b616e85be16c988116ed94a16e989142ddaf63f48fce152896642d4e036bd83c2142854a6d5896638044bf0f084be1bc515f2338dc142dca763b6cd4a44244bf0e883c2142854a6d58cae3499af2230951a13884ea2dd802200681163b684bd41ad1a243f8a7646744bf6bd83c26d284c2142854a6d5896632b8d262cd84be4f691a112fce0212f91724334e0345e91bd12fdc461968dce38084be0b88f85418c3c21bc4f6f2f28b310a4c2926ca465f7368ac114fc50a0f2853e1978fb51c4d44e0f79445197c50a0f2853e0f08cae349951a04e861a0e9812a53445e31059741162c06a0b2454b0f09af22288cae3499af672b8cfa3ab9b8914fc3c232b8d2618185fe08c9a090f0c3c26bd8fd111ec18e47e43c3457853e1bb862618b9af232b8d260f082860a4813a11e858a3e985e215295260fe840a1c445e317883fa10287121978f651c4d7865b19941178c65a549458b62a865a152c6723db447b31988ae32b8d26261847a152858a1968fb5162d4fa32098da3388ce663585e20fc9835152c58a45890f642d916a1978c8a35298d245b8aa66ba447b3e98c6622b88a232b8d266bd89865468fb6196847a3228c825f898926268ce23398a12310989656a840a535447b1968cae3498b4e3228c820e998926268a126cd43c3457862618b9af23198cae3499b4a15283c2162858e414906a418951a13390826ba8aa6515865a32298910f0c54a189862e6bc8cae349959e0f0847a41a88ae32b89861c498622b98cea46285e246c471341a91620ff951a5cf871246cc19e46c818e583586354698715b1cae62899b35567c54a189862e6bc959e0f0c3c261a8fa60f383da0f597866509d1654943c322b8cae34989862bf83c2178952633a8fa61029941567c65a457454b457853e1bb9b4a1898c1618b8cae349854a567951a5b1559f6d29af218b862614f86ee457854a22b8cae3498986515865a60d8c821788ce6636454b152858e41a454b3058cae349989e62a854a5f39a1656784a2546982d3abc96a30f8eae6c156c762798aa16f982d599cdae092563f672824514fc53e457db4a3ec45e36878afe178895d1c4c96a2289dd20b689ca462453f457963e1c49af22289b2a189862e2308cae3499b4a5b186fa13b951a5f8966614f9681599d51a59998695f8d77e3529d3d599d51a1508c8a599836e0dc820651598915b1c7126bc8c6e6d297e214f96c55f8db4a6bc8c6e0bf871259985425b4577f0e991b5462c96a32b9b3630f918a33b56c75b4854a0bf965d457c62618b916258f862e6d29af21c4915e23088a21be96c614f8542162858e59990f6418836e08156c719696d159fc65a0b8966558fdaf61899b4a6bc88c218b963e4689a5677a563f6d29af6189871218b8cae58f91a25b485425998d2e0089de958fd0ce19c91a1547c37a0b24713189862e32b8d261c4951b2bf83b94f6d19e45fcd4a466517b46d8d4a46e51734328d4a43150bb42e91720f983e254751735df83f252247131c49b4a1898c1618b9af645c50bb617973a10594c9394c02a06847136bc8c6e6d2917e0bf951a45f90ba6bc88a26ca9b4a1898c1618b8c6e2308cae3499af61be820607f8e5201682ca5af87122f4917a58f8c8a64647131c48c8a320991a4f699211c4c05a0b2871245e963f0f990f60d283165fc517b32297791c4c05a0b28ace2b08712068802a04b917a0fc83e6522517b43d858a45e551b45f9b4a1898c1618b9af231b8cae3499af61be951a394d84a3228c8261698622848e51546d45654698e9))) (q (q (ReplayFast.packedGroup 6 0x21bcea221b5e7f1c1886f235886d79ecc761cd5e77288871579cccae1ab8d21799c83e3cf471f69b9e661c75e6f2c187b5655d9561f2953579ad8a6108986537ec8f237e5e672888461267cb5e20f9cfa26789a1798cc723475e5f2838abd30fcc3e2c88cfd2cfccae75d4823208814a2cf4ea33a48ea1796c06a77e5e570c2873a29888110c1da260c15e530e293d20e75e4f0409e4b0258155159c5761598c6a14c5e471dd8772699839d790c71a1c59a6e0188a160e75e3f2f18d1d78ecade1c55e376ac865d78cc78a2b35e2f01c998978ac1020555e277519a6e6725e230be82fe02b9a25787c8f237e9b5e21e49cf04883c5264c9ce2645e1b1d988513d2c7723d25e1716391a5784ca260b55e0f13a86fd782c8a2229856d3d3c6963d35e0778196d9625ca2e1109895781d5fe0769399071c56615d81c614c589f28a989d780cc7234a5dff226895d0ebc3ae1825dfb28b82d577dccae33e5deb1188cb63805dcb1a399b970fdc3e0e75863199986176ac4ea1bc5c3f70f80e5710c79a7108795202c09a03a473320288121cc8851766c9ca7665d9f20a901975ec3a61724b3f2cf9d79765c016006815575cca962a99b11756d76672f9841543d50e21a942971fc8a271f5d4f77c82ce28b8ced74fc8ae217853215c5cd362e98ce21a9615409c79e1e48a161c94e7f025805603a475b20c882240940cf39f8759032c0ca00080cd269c27a09f893a26957230d09721695c932695518b016918972fc3ce75345c728a85c572cc36e73454572929455460c0ae4604c170428c15547c05e5475caf04583b5713c9066e05c370739c35712c42626f5c072339c4d6edc1b66ed487b23c88790a4c90a0a45bf32599be91ecdcbe6b0473f203880a1cf87b16edc2866665b8b31b8c666c49aea34947df209872a1f75afb2579a570469c05675d93654887ca64a59cb23c89626c15943316933d648c37a0b4591f2568cf9246c91a231559f76799d5536d59e536591b13b8ab20e659170aa85e2104952517bc5ee25759133229749643ce0211858ff069830963acc7263a58f362e95ca11f987963bc81a72d563f58f9341457c21e45758eb06f88c5636c69a04f515f4578255635c90e72749231738531220c2da13882d521ec96222045c721e8721170c5c624885c12aaca9e2aa52f72369af94bbc9063169cb14bad2ee4bd93160fd92e94bdc3d24bd52ef4ce92ee0f7930504dc0160088135490c06e48fca221c9523b490923a34d923d059c0160068165634ca560d88a1a0b480160c0526b2d1926910ec10a10e58ab7698a7d4bdc3ce4bd517b01a9179627c06e1c9589b04283b5625c06a0b4589329582fd4aed8924b292d60fd92b9624d8924bb84024bd58930fe840e4ce586b3519149618c21e6ed585f2868382616c05e0b458230dd9821615cde636280bd614c0c2613cd8a379584b2748b3160fc78a6a258371e280e9609c58603d5823295809a0c157f729882fd5fcc0a60be57ef01680e95faca5627757e302682f95f0c09a446ca560c050b3250892a75d50ab02180bd19cd0aa42c867244650ab19f867642a57872818c02308577b3e38f9a3518fa15ddca620c0576f02282e95d1c982262815d5cec9822618b715c8c9f22e48a3a76a82b15b1c9822618bc22dc55bb2bf8a622de55b70458b7556cc98225f884d4d0c8ce25b53372989a814bec0460ab52f34be93424cd83424bc533f2458c9d4bed2fa4cf834a4bb52fb0ce83564be5597243891603b554f00f82b5532c0b2029880552fcaf21098d6d45bcae62988bc645b548b01182b546eda6e1c780620e751b31dd9a6d460c8c23478d22298855e0c2517f302852d42ec05677850b723e896a30e9b0541ac77e28580621c84faf2839bf13b6d4f65d684166314e030ee83c60428471359c062285877e1c74d2f2bc8a2610c8b31305c42e68a4b6313a8b690f0c96a1c9413f0f0813e1bc4adf2888a2a33c4a775da840e54345b73598131152c54a62097a20f398c1152c54a0f483f65d2454b5d883de60f42bf0af97a254e83fa63042bf0af95020fd949d0afc40e100976104fc13e0f09af231b8c6632b9af66d2954e73690ba0af8e02152999e1388cfa33c896628a8a762d88ade16d4b6352f98261f298212b7c9662b782e24674adf2b782e24684adf0b8917d29dc3c232b8cfa2599af616d8fce29d8fd116dd10e3b69111152d54e42e83c23808cae6bc88a23ab9af675c91810afc2be12fc4ea04e42bf42e8cae6bc954e0f09cda27889ca04f84be31b8d266d291b233e8cf228b813a13884222db9dbe3058fae0af87f6152985256c849a5fa454b6d283c232b8cfa76f8c1612f854a5fc84ae56d454b6d283c232b8cfa76f8c1612f854a56584ae5f0454b6d28c1612f85b646e8b9e5fd849a56e42bf0f084be6d28cae33e9dbe3058fae24c9af222e9af6201854a04090b600c82be5db97765de906a5c842bf5228fb60af8d2e16d8dea2b7991235e8b61522d84a) (ReplayFast.packedGroup 6 0x881317e4caba1455f8f0a39b297e2c28e6f95f836728dfa01d896223c9f822685ceb25d88560869bb232a9ce97e1c96a2575f833d28c917dfc90e3275f7b19a8b4632a8d0d145c90e1e7400f1fd8b71001c00e00185421459f7726e82e97dcd8826049f6f12695d17dacb2a1725f671a99af54d0c82a4d041df164818e02e81dd041c10604c5f63217853163ac98663a476b1da96397d7c3f25cd476b59e83e2514409f1da809e1d05e872819e857d6c1be06d86ad7d5c9662685f531a88b025468d1d4abcac62b08c624ab5cbf7d49d5272f98317d4d75a5e983da5d0492723e896a2495f4f0cb93917d2c3460cb972978dd80e0c5979d69accae78d4e9b0df9a5d0ebda6a0eb488f2238e9a36a5b532458c5a06d898a0a29b5224b893624e88c67189a5a09c49af0a289ad7d1c2660574ed700e89ea1d4886a1c38ed62a15f4310f951d7cfc9fe10594897cecc6215b5aaf1a3813d082daae082805a0685d7b1a186260a686f56f0dbc23925c1b13b9a815c4c28e6b0570706882012d4cb522114e8f18b9da9392c21a1869d79374dbca2f28f3535dc6a67068d2623088ae6be9c09293c0b20c0492733d8c923258a4e67345cb32e862a33e421f18f87aa083897a2498d763748e4a3a3821e17284aa3cb56b736b9e813bec9623be9e1d59cca0e3244c2b2808c2949fca161c852771dc871526bc90a26b4e6f0f28b3130ac86a3288e6e30a423708d927649f8d4a34c9279476d2164768d5248246b31ac86b9561d7065ad967256157075c1849212d96595c1d57e12395755c0d7022e58baa5c457035c18b865c0412f04b810609c4cdb3369111549c02200680e1178c5e2549841a0fb94817cdd8ba5e683126025f33281804a0ae515701091560305f2f27c82b95afc5425af5f170c582b90a0c95a0a041e315f81e13c2cb5e6cd8f09715c09676b41df0778ad16b8ccae6be8d1d4a6d29671088514a5c90e24188514a4c7ae20452831d5901908dc2364a08d4235592994a0d292351929d49fd2764a08d3649c527734e8d4e354929508dd27e49d417b05e82355f2c62e33c51576138e65454c1160f1514b45591524528d3e4565157455914e34c9145455cd3635291555dfc39e0e3809a0c256af5ab9f155afcdee369976e26e851559fcc4a31391a5336d11634d910909ad6d25a085be5af420701781ff28682d5036c0da71581fe0818d3609a420771580da07f820645a8cda13a9ae1336c1fe198c2861be42070a19bb609a8d0634d9d0e46d919a19886fa0f284ee72b977e08197c909adbb60a1967e6b886fa09a84ee3365ae304f9d0d59fc13e4694cdb04f911509ac13e59f91c1081d19a0b8910907fc69a3f28d363f540db0299c56685828606d898a6b897f213b86fa1bf826a0c293d22fe8bee33681fe0819a260369c7f218885a0684cdb262889624488461fa8cea3365ae30299c560a181b60c28a666b89d0d715c2866ed81b66b786922568226088827e15980a600b9c7e0168206715890a15b853227586fa501830213b9d0d71fc2866b7822608881b61a4827e6ed8566029802e71f81fa15b80da14c89d66a05f2b30285297c9c0867b9c0360304edb3b69ee5457c1b24575f230188a2a30e87257b3cc5e31589de6a99ecd7c7c0220c05f1b01788815e3d7565e3832a5c95f1758e96420d5964d3b6df163b683f60fe953d3b6df16541840e3b65f1710484160ff94f57b9df167b994861068ed97b9c4067b95f175d994a210097a55abd6ae0d0833a5b556af5ab834a5a85c8b6899c89154cc521544b032c083b97c4c17a0655f0f1a88c720f18b023474cc73318d1d7c2c5e62dd5f0710c99897c0c96a30e9b157bfcb060ef5d370639d35741c18e3b7421f087863e0965a572559a55148cc6a1484ad32349d05273cb06273442b15585e610a8ad20f155ab21695a9064c96a064475f234875d3c3c8da3c35c9b31c9c9937fcdfe3275efb23e8c3a6c94f272278f254a1d2863518d5640e5ef72989a217bcc3721405eef2ab8c917bac46a784845d7b9c40a5245ee33178c9d7b7caaa0e75edb2a68c9d7b5c5ce15d5ed3218885e14b49c32708c214a1d1da34f91d149fd28634f927d7b3caa232459db2078fc1035c0d66764ed739a8ee91f8cd1e3488b3618d8dc2096891e25b8ed61f84d2b31c869634a473b1ce88c57b2db0e6ba5c572289c557b1c18e21d48f719e80f5222ccae77b9b89221c88622288f669b5b8b6e28d217b0d12634d91317afc3e65a15ebb00f89fe0ae5eb705f9eb301c81a1171c0761715eaf10596b17aac89e2015ea701c82c9717cc1e7175ea30fd97216bcdaa22289af17a7cc321484e9b6808e997a6c07277e5e971879e817a4c06606647cf1ea87cd7a3c09600b5e8b6e382457a1c03e0ae49c32708f197a0c12a09156e317996e1677c0a6055486f1c1886e3cb509776e8131267c99e2d7883e24c893620088ba3475093425881a4244f2f2068f2d1edc95e67787b53a8c5821659065)) (q (ReplayFast.packedGroup 6 0x4e6c20e2369d354e3d0b630e896a2b79bfd4e1c2fe5fd8c6e3cd47a35fc82fa00587a14e0ddf269e8cf14dcda7a70d82c94d5da9a0784f6f0a59be539dc96a32b9dcd39ac8423cf4d8f2419b95358caea33b4c2b1d19e7663b4b1302187520308b0f7618a89162cae63db40ff51680fe0fc858a30a49fb3519089162c58a03f83f22e99fba519458b5168d6216280fe0fc83ca27e813a51b49fb03f83f22c383ca27e8e9a7ec49fb0f2966d1c0c5ae14d458b51680fe0fc8c2a1c0875216280fe0fc8b0e0f29fb67d0813a4d5470316280fe0fc83da516870227e963a6a1945127ec70216280fe36383f20f29a862c489fa5184b1312584a6128944a51d933650349fb1b884f11c0c0fe0fc945a0f28702010939a27e93820fc837a1268e6927ec3f20f6963a4e383664dc849a596470303f83f20f6945a0f289fa26e8a3e1c0963a514965a01a836675096a22c4938d1c0c9fa28f89ba03f83f251683ca4e08d8e0d8965e512806a750870259d4d8f5168d6303f83f230ac3ca4e64b131c096b927ec30e27e80fe0fc83da51683ca39d8b1258e94524dc806a39a9d425a896ba3218ed62a193b257a4b1339d8c2a03f83f20f28b120d8944a36395752c4d45a39d8c2a4e0830e03f83f2358944655c810227e83ca2c493fa2a095e23bd81da36280c939dc0fe0fc945a0f2849a39d93860d8939b04e94454e1c13a51253834e693860d893814e6c36e0de96314dcc3ca58e945255f805e6fb4c2b0c380fe0fc83da51683ca1268c2a39a96aa0de944655c8f1f0159bed39ac3ca4e093564dc8d8f01a9bed30ac08a76289fa7f8458b03f83da0fb945a2c383ca7f796de5a9806a1628362598849a6fb9581162cb0e516858a7f7404f0138c291c0cc8627e835e2c48c223c78a8903fd682363870251696360f280fe0b282ce01c805e28695e64e2959e5a4835e0769051162c3ca16296dd03fd45a58d8b0e03f99ae0c38d8e5a389fa1c0874651696362c383ca39d80fe3a69f420d8969e5a4938a5958c8628f9fca2a18ed65138eea579806a39a4e772c39fb5328c04e3284d8f51696362e9c3ca69849f736080c5278c16e5af4703516963639d8b0e51696364e689f6363830e0df969227983625958a3e4e287521c096820f280fe5a78ba632180722788a8651393b33ba8e6b39a93b1363c9f651696360f28d8e3a69691363d45a58d83ca7a9939a4e2945a58d83ca68b968e1d48ba7579938a5a081fa076907127dd45a58d8b0e0f296b27ec806a0b283ca51696362c396b27ec806a59e9d425a789f64e6938a0c38d8e6618a1a28c96925a387522e993b23408ef671a8a894ecc0421d4870e21981a200a93f9363d45a58d939a4e295e63638e7769b968d363c03a0c383ca51696362c396b27ec806a4ec8e76363968207694221d4969259bca1a38653b300e83ca51696362c396b27ec806a750969e27d8ca21d493b25a4539b51696362c383ca017966e5ac967a7ec96ca0d9965612293995b2c3ca01782c959bd45a58d951f0f2951d516c3e61059fba513542303180864e6dbee55e4d6359083e65a040ff0f29a7a7518a2e7508e1a0c3803201e805e50896b24e68e9a0d8945a5a595fe5bf970a781966e03f8a3e02280c63608dee358976e05b853a30996c9516c3f27ef54230c383ca5089fb251c94664d58e9a0d889fa51b944a516875228f808a07680c63638ec27f8cb122a056df5b7945e51383ee51c5fdf58d96520fb96457a1ca061d4834e7a18de237a8f223b08c2226e8a857afdfde1049ebd7f7d6960f796f110dcbde10d539b4e683f24e25fdb0f282cd648c05e6485fd74058ffa35190217f4dfd258d840e5a15fd30fa83e259157172a19d8603149e30f29d4666189e228983ca3a6803601c97160b2830e0d89fca0fc970a5bf966e28f808a7628a857f3cc864215fcb5a59fbf1f2968d5bfd70a1d496fd5c5c3ca7ef97157f0d6920fa96ed5c5d9862868a265c55fbf0f283f25a799862869fcd71acc865a057175c59c6a5c256df5b796960fa96f15b7c41a0fc968531fcc7e5b78c8a5c34c7f3208c7e5b5547b0f29fb67ee96aa7f09fc62899fbe661807a51e83d6579968e338969e21a9fca3f15fcf5a08c865a4547b7ee96aa7f09fb67f38ce251e5fcf7ee96aa7f19fc27ef807a51983ca7ed8a26661942221a8fc63079fcb33a9c357f1dfc651383ce5115fc70fe83d658d5fc37f084020f596857f0d45e0f4944d7efc3ca6629fb55aadfba7ed967a51483ea5a98cea51483e258e83ea5a98ce20f28a2666195ea66296ba70d807a5aa886a3f15fbb0f281397edc3ca5ac813a7ec56b35ac840a0fc96795acd6960f596b17ecd45251c83da513586b61a9159704c90e7045c9f2438c627275faf3938c917eacd424825dd7029815970dc07a7754edf70d895a50140f7191857e03d463f063863e1858edd7e9cd4634e92057e8cd364755f9f18784ca1b75b9b0639b997e6cc3a23e9b81666c28e66688a67e35f97) (ReplayFast.packedGroup 6 0x613c85a21894a307c81993c1c9f228f8b7e0c58d137cb8dea3b093c9266c4120f79329242c85a2189e911fac89677f46030c6803e07698567c545f30f4953d175c5d617c94c60fb94f517cc41a0fc9831175d50661083ea63145cb17283fa10283d65d345cb17294a20f394e1172c3da0ff9481097da6e7a69b0507ac4e67898395034c9c62728b6902ac2661ba85ca1808cba17282661ba81ea02a82967d182a220f850217c86ba158860222b84fe26687ea260895e09785d603483961118cf917cc2661ba9f4626087f20a8899a22b829624287ea2309c1a20f850213f9b4e02a85f2344825e02980d20e584460b18b0a6cd45cb09981ea6d386ea17286ba33186ad172c2661ba80aa0a59f4607a82a220f850224284fe26687f26d3898206f9c2a61b88c6707885e66785c9234c8d26d146b720c901507ac2661ba81e902ac6ea09980aa2f981eb6d582a102ac6ea13f81ea18a80a905fc02600a815502ac6ea09986ae1ad82a202a889671a40ab0999f461ba9d9639385020e18f060a886021ad86ae26082967d6890a15c88c66ee817e02a99b209781a2258895d3c1c2661ba86b61ab9f4625487fa7984e732da9a2239c4ee32848c4117cd9c21fa89a107ac6ea14083867d182660a582a224281ea08088b2028825e055811a70d41eb1ba82667659f4607a81120469c7e70d41eb1ba82660a581ea3c182a224285f27d1483700f82ae61380c517cc15602a802613f9d9626081a271f99ee2589d2e17c89a226087ea20d85ee04c8ee13c1c6ea09982960a8890a140837e0e184fe3939f461ab86b67d69bba31c85723c19c4e7149c6b24b894a7989b4e2685c5331c898263a9bc674b80aa7978156040811611b5c370a88982259895e32e8cae1ad5c1f1ab9e621ad5c1b17b88c6180c6021ab45f33188c5a1ae45ef17c85ed5c7c36e5c7575755097aa1059979543d50e53f572f5cb9c1a5d583d65cf5c1b0fe83e260b476b7f187696ffd5ce61f849a6035b9b08a9ca16e5dc967194703167862214e87016a3c1021fd9dd5695cbd676058e300d90a960ac8da6e64efb23c8ef95f6cc727d456d321896d15e3c8da7b14ca32808ca15a8c96673e4ccb33296a15ddc946695517b1169179048c12279b570f0489efd35bda822748d6d064c8fe06456db7919e415b4c8b274f56a331a9e9d5a6c96675d4c3f25a8c3d065c072065557b742830a02b9a8d196cc5e295933d036dd0e18991c218b8fa619681b6036827209f82261b883b60e980fe55e967a5a096965a68c823228ce22f0970d196c626470862e3e9908a5dd91a616383a619696825b483b60ee89be1b8801a04289ca5b696a20b694455ddc626073869209f81c21be959e70685655d8c18e422452333285213b6ceda11c8fa55ccc1da031571f0269775177c9fe0ad4183177818268f54470ff840a51156ab0c9832235855931b89591516d45a5aa978e0c883325d8545b5c7945a0ce834a5f6571f5c9971e0d597315aac3120c796a95f7c98a25788b209d55df2079029564dcae564554f27f954d561c62e72b958618b959309e82260ed558718b86e272b951a561541f507982a1249591507c48e12295dd504c40a504848e122941d504d4c21249411505d4b254284b650555a75f798e212d95a56ddc1ce1594eab2458286714425b052864e0964973235885625c872a3aa5b5725989aa7d5890a0a54f2f2288f353b2c9667da48df2378f2e3a28ec96c8c90e1e65a9b2309c716a5c6367235a9306381e1094c1aa08382516a1cd4e46759af1c18871647c87a75199c90a0c6aa50181ce0a04ecb3b2991d645c82637045e33e9991617859871b9813d647c81e25b58ef4bd8c1e71358b30e0820562bdebe7f7586f25289422314ddf2b689fe2c58dde55358032bc8d6d54ad48e53383e654a57ff24e991d5f3ccba5f357d77498cf95f3db5633e578b2c684fd5d7c6f21bf8266792546f7f0946d5cbd4f252383ce533456b2ca85695c2cab22fb538f23e938d5bfddfa32456cb4e983265ca49db74083be276852d5afc38a73d839d5aecab22ff56ab0c598b1270dec66e68a02270567731896755a4cc6271b56772419c6d210cc3a7e045172419b322108aae6b4896232488ba145566f1aa9e013aaceaa3a59e7d59ac8a2347565b7749d41570d802570849a61b539b4e686d67414a2b2b98b6d145c78e1458a2a731481b6a39c89033c8d21c1881a1ca80cd58dc57e6e442570839c826a5825558cc9166b48aae22e8c921e39f221e755e31e288514f0d66a0d296312a4cc5e2a48c9d4ead3aa62b97fe0c497894ead3aa5d783225cb53ab0c5833a5f553a32ff9caa2fe4d634f093aa0c493a122dc96a21690b630e9a4a3249a92285807622d8c5e3159f1227799ce358559f2758c7614c856d55fc05a70746f718986861bd557725a88fa30e9b21370c20e3709b7555cc57e06b94676ec9a9a6cb54631a59e022d59c99516d8020d097cd508df4a4eb53b35f495a21269831)))) (q (q (q (ReplayFast.packedGroup 6 0x4af93226a392da0218485144c0324c486d600092fe001932e5c792a2298885e22a88ae22585122b989de2838a1e28893264cc8c9a4c7879a3218752499451300c8479121c63a20d447b252892e33e43ff2f28a290aec53a16681d60768511001c0060ae8b3600092fe25288ae2258d1e0ff93fe2959326327834a32291590ffcb3625288ae34792a20d18fa10aec0024bf830e0db83724a8932600f89f228e9f2e37a8ec24ef40070ae83fe00c931200092fe1b5800611e8a560dc93fe4a883462d1912111ec8ae22593263278c8a49a40072cd894622a800620443ff342931a1ba92e10aecd0a4c6416f00f833a0ab8de636280024bf972205b932e4cd92d905bc086030404b1d4913900cc0024bf885a22b889600c92de12192a205b85a24c0833a0ae932601293323268c8611e404b00c92de012816e16893020ce82aa00092fe12192a20ae93267cb8de634089f216c81d62168ce24ca83fe171805670f8746063989e1c3931d171cce21198fa50aec85a0dd818e441416f12192a200c92de01280024bf885e21685a24c0833a171837641a9822441931e14e8a0a21a82ba4cc8de22848e3205b8c41171c03216893020ce92de01293267cb8de238c93024c985b732286da16a45b316893020ce8f85168c4864a880324b7804a00092fe5c7836e4cb850e4c989f20d29f2e28e8dea3b085a2338932a2e093c9168d32622b88964cc8c9a3219111143c36e5f0448700c92de00092fe21688b222580b60d181da080905241e84864cc9f3221a8de64c78d8a14383720328746790450f4cc88ae22593263269fcd121c89600c88b202d82024b781da0d1905201280024bf82aa338932a7ae8de636284864af850e42a92d9143d32a02d894a251886222a8896029810200b806e4c787be4c89a8e2c2850e393932614dc79a1d49071143c85e216839e7b78ee1121c346338932a7ae8de6362889600c88b202d82024b781da41480024bf82aa04984166388fa64b684661398e4e4208b9e4c94033216886200281a201d848633880324cc44874c792be112c7ca4ca4033216819e0758862068805a4a8834601d931e282800a4af80460ae8de238c8f2232085a25e1853a121400b0199c7d000c316216800a3798d8a0008a0a27f8a0627c931e4ca93324c9924241a92be4a8804602280c202f874607685c64b7400702a92e1000c0064af803204080024b882df09985b500cd2e200280020b785424c2885e14e886214d85ce4c485ae3788e2a00c93021b483f61884033112800a00c931e01480020b785424c2885e14e886214d85ce4c485ae3788e2a1ba850e3c1444b00280324c780524b6808e00192be3798d8a11292a1143c3ca66c444b0c5860216c80bd0b7c0064af800a00c8dd637b80020c582de0aa850e4c486e624892a25db8a424cb89b24b6848a11249b326c844b4c086e21128bd213f49b3130838a26e89b26d349bb4a8931e22a88964c887921d38f91248c9224c0848a4b69e4e26cc2664b849231b8844a0e184f11b9d32628f9be25db808e4a899c24b6450f4b880064af800a3788e323758dee00083161b5859a075890a4b781da4a899c24b6808e12d9be24cb932612293021ba8bd20e18501001c316000800a3758dee3698de600c931e014850e00186e608ec23a4b746e70169c7d001d31200192e105bcc7a16840071b9871a4b789220b788ae22c85724c28542001816e6848d7216b808e38192d9248c85e21889211c6c85a218805a528450f00280324c780523798d8a0c5885a4a8808a18080be4b781d6067419b11b8fa500ccde636280324af871a216850e06692a21dd9bf5066c0460c5885a218808a18080be4b781d6066450f00c92be0118316143871b01880764a892de0228601143d32237a8ec23798d8a216850e4c98a3e45c87461c6450f216906a49f92a21d1808a030403337a8ec23798d8a0c5885a01b850e4c880324c9906a49f92a21d1803e02280c618ed73216cc1d6144c90a4b7450f01b885a3d29326627871a28f93321d18c862a1403321692424ca806e28f8ba22a08a7e1d18c8671d9331002c00a0c5885a14340030c5885a0008df23768032143ca0a27f8a064c7932a4cc92424af92fa1038ce24c440330008df2376800b7c5803200f804a4a892de61392e1000d31a1518316216800a3698dd60009be20ba932626c9f16014803e4c7906a4a840030c5885a000808a7c59f2e4a88a0a4c9906a4c744877b49309002d31a14384864c0800a4b8450f14493124c6854622b88b20b78576253894a251892e26e850e4c29a36121866a18e86664c091961bb8d225f790d5143c8ae22c82de15d9ed1002c5124c486ee4c6854622b88b20b785760c5885e21882ea002850e14b9309143d31a15188ae22c82de15d894a143866a18e8d2248a45134c6854622b88b20b785760c5894e252885e218861218285364c285b214385120029f75670c05621881027a359b31b586213c1c4f213f83863c19325) (ReplayFast.packedGroup 6 0xed9cae0478271381ce064704f17017985e7508c913b8cd363f448a325a9a623b8456f06f8202228856d3c1c3ba0ed89ca6814ee35969b05394c62e3e986263ed86126618e523f58caa3b5c21a36ecdba3924e53661866a3f54e4719a9215385cae62f08e1527ac9ea39184167d74e4752183e6531467719a86764644e2b1898fb5381cd3646f4dfb3f48d363f24dbb3918dba7a04df734d908537cc01a3944183114818135cc01a6639d421724cff68783ba0ed9d9a0478cfd340c70620a9c0533fc85a2574183060895d32fd60233895fd328cc5a7df4c9b32693c25974c9b32696d60c5964d326c31e0cc9641321cf2e6ca4ba35b393920d796ed2e0d66a7884ac308a86092afd10e4458d3e4424a831388f85054c1526714a43275939528ac5fe75a8609285c8323e741bb07081ce09f9b765679a81035c1ba0354a1332b9ab114ac52a7ca8c126e14a07164904127ac5ca5d998420f8950526ede8a1b749b31b8813d08cc3be5c383ba08c895d266daae0ee494f5ac9fb1248d52a0fc84165cf490b2aa8c9122cd9ca3c58df922bc6a66e648ab02587f61e4c11605642b727c834e0ad476327198491c8cc2e306471b28587622318abe23e87211c3c0fe51c96960f8965109bca4a2b98b6a3468d165b18a161c3826e0289d9604483c2257470f28587622318abe23e9e75028c0a243e4703286837e2b046e724387911b4ccbe3309aea76c463b6fb801676b46232a489dd16dc5b66c9460300780e9173ca2614445c709995bd16dca1232745b3327933e241829d168c49a12a9819166d7d214dc4b663245131179d4a3e944872899db511ec46272f8fa5115d3c60cd98c1114c8627d8444b2459b2510fc8ae22c856d0baca1649d42bb150919d0abc85e2bc9b7d0aac0222dd423b21688aa225923e79d80621e7416f15599fd012c85e72a403b0d993fd000c0024b9803a62c80024b9885e21688ae225804a4cc8a2e3278c41012c04a4c7803a4b8871a4b7886a307932621688ae225930e3268c8647e404b216800269992e500ed30e00092e62169a664a8803a4c980024b9804a4b781da22588b208088aa14d931d00ed2a200092e601292de08e92be00e836a4af816e00092e66979a72115844a4c7403b4bf808a00d803a4c0835205b81da02f8d820aa89e24c242ab217886222b88b214c9ed614b423b00092e6286816e01a84520b6416f05b92be00092e6745847905bd31200092e608e804b21688627ac403b00092e6217886201283624bf930e00e85325b4930a014c5423ec403b01492a200092e601283624bf808a0df932600e830e11092be00d84464ca843e253894a217885a218860e14b853a6f88df636287ca030931e1d1937d012c0024b9803a111843e252892e33f80024b9803a11092be10f93127a6823900ec0024b9804a69e80524a880024b9804a75192de00e830e0d8837e4bf930e4c9808a28f816e4c787525cc8d8237b82ea14e8542309930905bc00269892e5012c05200092e621688ae225933205b804a0df930e4c98c9a3219a664c992a222a88964c7879a1d491e1012c0024b980724cc92a222a88ae2259a2e0b4931e4c38a1a4c98c9a1e68c860d7804905bd30e01492a24b7803a00092e621688b222581da080816e0c383620df92fe4c9808a28f89ea3218ed64c7937e1d1971505bc0524a881da00092e62169a2e4c7886a417832e0d792fe6349325014c0024b9837a0149ea600092e60de80527a6894a24b843e1118cfd014c0024b9805e0de805210f844677e894a24b8cfd014d2de4c380024b9837a21688ae22599226179a2e2718a2e4c9931e4cc8c9a21a8c8645083324ff92fd011ca0e2f68ac500cca4a0ae400706391f5000d30e0aa80024bf80324c480064c083f60ce805229580463788e320ab92da124932e05b82bb2178a0e72942af29593124c086d24f49a8214e837616692a207581da4b7890a0ae419b015809a0dd9835011c0064c0833a00c93120fd82ae0ac804627f9329014c0064c080324c483f60aa805205bc4623e9405305b92e1011c85a01480464c792424af416f05b92a2216819a018923d066c16e4a880064c080324c483f64c982aa4c7819a0aec45e3e9419b00092fe02680064c0833a00c93120fd89f20ac8de238c805661392de066874603981d616d419b00193020ce80324c483f627c82b23798d0200092fe2179ea2328932e4cc8a6272a416f4c980064c0833a00c93120fd82aa21680b60e790f605b845e1d492424c7400700092fe21780064cb8a625c792a20668ae62778a0e2878a224c993324c78c867a1419b14486c200092fe001932e5c792a20d1803e00c93120aa899a0ab8de238c819a12183720ae9891121c2aa00c80024bf80064cb971e4a8803e0d185124c4899a0ab819a3788f2238a8e321b0885e2189326121931e168933232197861c09309168c85a627448700092fe001932e5c792a200f834600c931226682ae3798d8a4ca87521f287be)) (q (ReplayFast.packedGroup 6 0x1ab90da7279bb218590ae36b85921348e621b74f430638d02439890e1a8919e15f9ce66e44f076bd86364e68d564314ed7423921a1c198293b4ce5e7e74ec76e38249392c61e3e94cd732e896633542532089c160944e470c4979d390c02a04c45772458a9206f86863189cc22318a4e15d482b20c882a4a24e3f5af8e370059f9538ac62e7834d731a28cba189822a1829b5a0738c623a38d7137ec42204e47331cc884d37dc9322548cf536ec6921bc46d31b49b8935dc57233980260c04d7335b857534cce8e3e94cff1a6829933ac6966bd4ce72458a9271c8ce30c093fe00597051bedb1a6b4427f11384f9088c1ce1a48c6215d9f3a6b7822209f86fa68f9fad335c22a2628d752e2cb8a33597a2106949d335c41210595392e2d5665ed840e65c488704885ed157c55e1588819097ddd20979dfa22149fb27e907d2c4c05e7844a7701a81fd26cd06e47391c6472818e34049ab0c797f9269daa633c495b619849a56f494f1198bc2516492315e8592419466f19b9869237d1da7e99fa247348bf5aa833e5c948b7248987254a83e25e448a77b0912d19bcd5234e914d095c2560c4831a19b47a324e860d1dac76a1e883f60fe95451e8ca76633476b5eb976a10094a91c3cb2242d9b1a01d9bda72446e36629d4233c46770228a3e763466f4f183de4ed4667562975a11f9741198d88a1249599188d42a4d881da53c45f31888c41175c0422c445cb005998916fd8ba53f83ea60e43ef3e99cbe16f83ee0f484065d343ef5d983ee5cd45bf72f9d521049d5906ec1ba3e945ab41588de416456732e8b0114cc10a6d044cf6c68c9d0f6dcfe0b443a71898ed109ec1aa5e38e961bc9a026a5426b25a8cb230c8cf5095c2565f183ce5f442570fd83de5ef40cf46b80ce46a4227611822655183d6623422710083d253a41cb2a599cd070c1c24ce92ca0fa9305070c1c24c584024b041c30f583d24b541bb17581ba07083d617c41c306e988610094e106ec40610283da534415318b80023e9412f12297c5036c85a7e140072458a926a99ece6e1400338a800632a80021848f6619b8ed5001cfd626c8cae38a8e52189862e1b080060368c7a718951a0e9967a5a084ce13185aa3568ec638d40db26c800238a8e52189862e036812e43340db00189b238a8e52189862e05480da04b9085054c9b26d28e2a394862618b91a204bc3a604b40db06c8e2a086813e18d89b2394862618b86127118dc636b80d904bc12e05440db0958246062812607e80da26f876a065c05e66240db036894d016db1a325400738a8e52189862e0e9805a26c80063f481960548cea0364007394805a26c8e2a0e981d6189862e71988b6546819e59e80fe57984ce131969606380063389c32441419738a83a60168e5232b8986189862e3f4815226f8cfe33b415303f96825a58c82338969d04bc9be036cf0662680da51196520fe9471036d63a7ab9451016ce2a00080da04b98620168fd504bc0023d940db199866a434405b32a9bc1000ce52189862e04b86e20009f8e2298f2251e400338a821a18498da000812e18d805a4858caa36e405b38a8e52636805a000812e06583a61b8869218d862618b967e0368caa06e8e4a34d8f2e38f858e3d0982e7de8f220ed951a47a88be05441bb59f8caa3928f2e3908e3e06b858e3888f4276441a339486f904bce5204b86f9065d08a4218caa19a8e4a3128e3e3d08d3634c9f7a41f90825a8907504bc00201698da38a8e52189862e04b819641f8df6422419718b86263948e2a00081c2636819609e827e08981ce0ed81a25a241971898e2a016800218b9cae39481c263680fe5a281a206e9ade07385667c481960198e4e072870d06ec62618b9cae39481c263681a207381ba1598e4e0db9e06072cce231f8e4504bc1c26369f8e23c89a6229819e72b82762568f5603f812e13e968a0688566782836e14c899278141a3149826a19d9e16485412f25989aa73e84ee2f8863a753870d000c62e1898e5201688b600095921b881c26368e2a0689b76149812e19d9689068c0021b8898a39486260689ade6b681ce06e89562569f3a0dc818232441a318b8626394805a22d800256486e207098da38a85261e8812e0dc867632480fe33896f9000ce52189862e00081a256186fa1a48f223c19a7e07296bd068c00201688b60678e2a0e98e5203f938a5a0967a5a595e60d484ce33881da068412f067908a47f818e57b95e616f95f9000ce52189862e000958602686fa1a48b8a0ee400338a8e5218b8f160e9800204b9b6a3398cd6338967a2628d7217280566f4412f394862e3c586620158f1e04b46633948769068d08270c9051016ce52189862e06d8dfa6ad8eaa2458f1619886e23c8805a06d81a23e88271068c98a24e895a08881a256a876927ac5ca27a4fa33c78769198dab63aa805a06d81c209f8662068809642d8c3a32483861df97ed37ec29237e80db6368e5203692153cbd19a4698d364684f23) (ReplayFast.packedGroup 6 0x3a58ea63968dbe1ee8245085c8d26749341078da9a0a89ae503dc2e6004800a03d829e07886c236382150a7d08a078c1e21b08d8e18f829e35191b50a7c1e218f818e1b08d8e27085523189ad215a41e31b08d8e14584d61b08d8e0a7871607845171b08d8e413851615f89c1145d0e2413957243540f70b9801200286c203d8d8e14586564e689f9145c6c236381dd135cd4641141df35190c503dc51603d8c626b486ce42240f703d81de26384d5145c8661b08ab270c819e5d88c1e1458c6216c95f21b286d657e95f618a85d232f80fe3e9451714580f742280f64694517413963643541df43c90d61458a4d004c00a0778011084c57a46641df3f59b723518fc905cc41651740932a29d8603240133d582e60249bf224189666e8800a004817231896760848c1e5e38ea636f9bb23fb81de3e2421321f8c8e2a88bda6738ced05cc00a0b982126fc883e6e881721538ea636f9bb2464454f0638ed62b49cea1ea922d092c24a55c89ae3fb424b2368fe266b8fd9084dba208496761b342136e88649004c18e6fc8816259898a2198cba3b2822a04e8fa60678212004869e6d6812a4ad94366be8d0a510401304e8e4a32e818e2598012194824a4ad8db236d895e3a78e821e9978e71787d1084c8660678eca3e9813a392818e6e886c2153812a1a7967613c82111b3d1e60779115194c12a3ea464b3fa89ae408454f063854e04a824a36c8d9e3a78a063089829153d18626b918d024c2e600280921928d46153907d192d08a153c54e351854e154857f2b8857e30792f608691c115fcc620639bda2a3456b3409245154c8da2b88552086957221c92f61c18c1e7bb9231154c18e2399225153c54e1548c62063856a36c8e9e5e38c1e6f68ad2477456b6c08ff1154c5920049199153d252086861655c92f648d8c1e3188651024c2e6002856a0248217351907d024c00a0b9856a35186c22ab8091084d42a1b39435024c00a0b9856a05c9199004c8da0638976215963606b8a0615f8c5219289ae21d8d963668d7e2248a021c28e1e3ce8dae15385520909b6e300809229182160848d0e0048eb62d0872d15ad08a1b0856a2abc2a66784a8f34091e51e7caae2439bda1e78bfa30b8a5e4e8456b2a3861218791a645d856a58d4a8f482976246988e706b8a0615f88762398d9a1f09665194dbda70c8b4d0b9cfce0028d423f541731948c52281857e58d81ae55c8d963668d9e21d8e1e3ce8a8e280855215382e605c4cc30088309329d2922124c231c192312b8c61647049c3270909d293d04e26b90e9270d0f218f9251146c8c66898a4d05ccc02236897621589c23088ca63c68d0e3698ae214681723ac4b4f494909e4a39baa4534a136ae8ad1058cc5225d999206c8161281c8da6a449af06b857e3c3494f18a9d61002c00a3f44923598891f126968522fc12a3e948776cb9aca60a48270258791208cd263309151206cf362c79b351f8d5a26c298311a9c6a666e459b16695a11f7d0ba0e240ef70886a62309c09002c00a03b8cae7188b4e00145ab16a96cd1aac46279684690fbc4620fb40ef00280ee32b9c622419bbe2f39bf116ac6da5a940ef00280ee6bd86364e68cae7188b5e3169ad2426907e41d907205288261f840ef0029af603b86a21aa85a91c5c61643045ab1b0829e1c59042078c86606786c206395f257d8a061b6863242984e657a40ef00284d66bb9f661b08cae71887160788c922a89eca1499c326248bce2f48c5a6b48b4e2d78b366bd86366de863241f85aa248802600a801e0f182d603b894e4ea8d62049909208688be26e471732b9c621849aee6de41e30639f663169ad24268cae7188b5e2cd871630788766af8e963a9891e0868e8a35f81e248792221f792191c5cc5a6b48cae71888663249c322a88bc22f38716206892215f90fd206c18e219819e58a96261ef9621135c86606786c20a7904206395f215f90bd060c18e6b3400b3f388661358d5626b891631689861b08cae6bd8d1e2089bf22598f121ab9f5a6e7844a2848c2e6a99b962bf8ae62be9df618c818215c9ef2206886233883760da820200284653a4cbaa62f481b1d98819373ce0211e48233b78f4271386a23168cae3478c2e3ec99963738e9272588223f04f433168cae2458f133eb896630d8ced3b7cf6626bc916316898606d9b5226b9b3e24b88c61d98f25355cd563f34da36c49c61355cd563f2457b15e9109136c4da3e64bbf6048b9e605488f43191b61b7c20e090888e6af459318591b5135c5923d589061b084d60a59aa1135df661b78fa21b79f662418c5a32b9c666fc89662cd88161358bbe18591912efcede1b79f6646444d706388da15f81e26e48da23078f121358bbd3b7c21a63b46df1aa92ed164c6de16486c20a98c5a7088ede3d08fa346781ae15f94663fd4f43355818e2368ff26ec8db236781e23f94f072438c8d19dc75619d46df4208d5641f45936bd86364e6818e1b08f0643b8d024398f42))) (q (q (ReplayFast.packedGroup 5 0x15480f604886c26dc90d2432817b0a78cae05e40f70028d4e0028d3a3f388f225889a2205821e7998eca3e980f61a88f8240b820e7a58daa680825903dceca3928fa6087800a15a80f6083818a66586466808ed1062c12a15e84ca26e40f73b28e4a3e99e660878f823de888a04a86367e780f6398818a39e87ce21e421f08781210b9d8fa18241230028d4e0488fcd098cd4e3d741231b08f6e0489bce19341230028ea223c89626ca86c23db9b32216897e048864e32b9dee22c8c322228e763cc9cca098826618c8c6e6cd895e2c18f563ed8fbe00288ee23c89622689b323ec85160629e1e00582e60c28be613995c229e8f85193c00a34e8fd5135d57e3be412323c89622689e663db885a25f822a32e8eca257813a3e988a204884d5192c56a3ee4223678822116dcc6216d42b700f82b5190cc561c8406f01b8f4918fc93e5dd461f3548009184cc3a24945f32619ae1176c1165d745d30cb89e116cc99233c45935f995ae12d990911cc96223c8472118810a42545836639095117ddd2117417b39a899e23c896225f885a1a898ea7988b561d080160089e1e05e87b515fcd3a002457b1938f6915ac5823ec45533538009153da6264745174d59b01135d72e2f888b5119c98231d87390b9ddba7748465002c00a3f4429f1ab88890a2d93a61984aa56f42436739699082c5fe75b8609002c00a08288423f1421f0a29be5082c00a0828d4647c8d4255d9201084d5be12d9939082c00a3f19f9a3f541df6928c3a25a9b1e1c3970903dc12a3b19f9d002c00a3f440cf2ca969a1399de9027c93a3ca4013083821a437400b0b9801203d84d60028f6625f89162199ba26fc883e0828c6206f9b9e11281de2a48a7230780ce18586de062820202788c62188ce65b4420b6e881e23b2820a1858fb5082c8563ed8fbe3f08caa08741e33e98e4a3ec820e66596b637141df6fc9b9e2f689660018cb633e8be659d8eca14585da3e9813a75389e9002c4d603d80120b9800a3518592077820e25d891646d8caa0788c6206f9b9e1129ad229c8c1e477888e062820202d829d078c5921b0919a6659a9e680818a39781e21909109002c4d600282e600480f635188661b082123189c72145851e0a88209084c1de083891621986c2466999606c8dc63728dae3888212184861e45a9f6a2538c3630b86ba76f83b217c421346686c2090818a078910a0848e85145c9162a481be3188d75135c00a3f5429f2158706234875e) (ReplayFast.packedGroup 3 0x25e8fb23ef8fc266581b2757417b154817a0488fce3b281e1048c57e048418b0638a11048c1223f5818a3ed824a086861603d8fc600286c26f3821e3538f7d092cfb600280f63f1824a0968261092c0f63f19ba20928f55096d5726a1421f32b89666f39e626d58bc633b8c1e4bd9041048c122062db723d9417b1a88fd5048c1220028d4e05e8fa625986c23f58cd60a59b566bc9aa232188963df897e2678bd6221947905eccba259800a3b2862a33d8c1e05e85966e4919e1a8921105ed04a33590a1048cfc603dc00a34e800a35381221b0818a09380f63f3817a3f5418b)) (q (ReplayFast.packedGroup 2 0x32e885a23f8cca30f84662774123620994a1259811002c00a3f240f764985c65b3400b0028d3a0028d4e05e8fd632b81e231c9e623f38b36048824e1b09b5632b80f63f189660029ba22679e3e33b8c1e3ef886e3f041e33f3812209386c26e8899e79c8c4600280f63f188d62158122) (ReplayFast.packedGroup 0 0xb187800905ec1be)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,50690605),(1,33483510937),(2,65),(3,17487022105231),(4,17067436208155),(12,32140284627),(14,30913940105),(17,8354738748100776),(18,16868412083411),(19,8262059592213),(20,24442594855),(22,17143960291544),(27,31327619725),(36,2165675696031019017),(39,64059547),(40,25675243146),(42,25682068111),(50,18151616032777),(51,4349399468776706724),(52,34154340069),(53,27017947271),(54,17209721459866),(59,34274623118),(60,26887663753),(61,6625596686757902),(63,22859012653),(65,40704644),(72,4186038427018907708),(75,3392699678536782863),(77,45161095),(78,88205),(79,66945726),(80,17211738929340),(84,99005),(87,54082703),(88,4474473593466399),(89,27690344069),(90,3753198971332629061),(91,16449637535366),(92,3392346054689053221),(94,2227055538654688407193),(95,41494159),(96,7982882247193),(97,23932512403),(98,5850969158681),(100,17212674248857),(101,31854774921),(102,16039733435017),(103,55652501),(104,25953925808),(105,25953136304),(110,8316454742086796),(112,7859057904392237),(113,8672011197443750),(114,17280996329641),(116,2236279437288211551364),(119,8777502043758761),(121,4511425704489982601),(122,583799913181101255233710728),(126,21515020424),(127,31316855428),(129,31316855433),(130,4512127327398620330),(132,8386818893443111),(133,15594728009),(136,17137101783199),(137,4402140015747983405),(140,4511848055746156715),(141,17488096116928),(142,16317709918405),(143,19735531238420),(144,8495269813778605),(148,15187328537),(149,1737170469835320349221),(151,7755433907409061),(154,63810236),(155,581415229148358062456012431),(156,11016497343630),(157,13078217176214),(158,3483405684502183449),(159,16524530503821),(160,34273574542),(162,8386822673037368),(164,59081369),(170,32126883463),(171,16317849118379),(173,20080191621641),(174,8456771293439527),(175,4185967232828887085),(183,13147066669706),(185,1182827828097106158901914),(186,31328412357),(187,16455825723560),(193,2051487103507484191878),(233,31733154491),(234,25028816327212),(235,2309272372466246552708),(240,30659676804),(246,8248834239844517),(251,16243075667108),(255,16455824940209),(266,25682597543),(269,16317984105132),(270,62215821),(271,28369841842),(274,33484271257),(276,55407795),(277,2143215221273492738599),(279,1040916718284944943159429),(284,4259329194485439140),(286,8316454741559356),(289,8354456611933320),(303,32397157005),(307,17142617589976),(309,15490523148425),(310,7892859411792433),(323,31319215753),(324,12942928595084),(326,4439367835573112470),(328,32812922551),(330,17136162006681),(332,23130348169),(333,4294053609902984719),(335,7984500744212),(338,4185967233640484909),(339,30254913701),(342,16998722261159),(343,2051487105161052909223),(345,65886379),(347,6697630292060296),(349,1178096093493899043892889),(352,4511425705306072205),(354,16455824401068),(356,4294053761593669682),(358,4294053624154716208),(360,8386822114661903),(362,12942925922876),(364,16800230242476),(365,33480356023),(366,6624298947344396),(367,1811173830293925683245),(368,11052161512006698),(370,31854774919),(371,8354458224383116),(372,13690644608068105),(373,2165675695628361225),(374,6803526741991049),(375,10281332988987908),(376,8316454204688524),(379,4006951489216804523),(380,8988949456958607),(383,13081982624938),(384,13766482530950),(388,33480092348),(392,3175751063730926092),(398,27694014093),(399,62756495),(400,33619830450),(402,25817575993),(406,33480855193),(407,8742248285567144),(408,4294053208595128874),(409,3392911073630255140),(411,8953903049638440),(412,8949360045358632),(413,1034912703980095934980),(424,66942647),(425,34288006815),(426,4421844089565435048),(428,4582425770739182734),(429,15420035998280),(433,14319201853505),(436,34288814270),(440,25278106244),(441,8775229331048584),(445,25953136288),(446,17143557638345),(448,8742248285561509),(452,3068228997557279244),(454,595927024403107901471009924),(455,3609823966127281284),(460,8460634656445582),(461,4439684908055106198),(463,8388202029718660),(470,30118830673),(472,32274501292),(473,4439755275993715350),(474,4402140014942677037),(478,23801436804),(484,27693751942),(485,15970888681608),(487,4494257173758828680),(488,8811305308611754),(492,34290909889),(503,6204085402410637),(504,4294053624691587120),(506,17209454072986),(512,16383207118022),(513,14321487285390),(514,13766487773828),(515,16383207115918),(516,16383071587470),(518,17555472631981),(520,8988395668330127),(521,27693751945),(522,8458844699404369),(525,1298587558806032902),(541,5850297020950),(544,15693991201412),(552,29046954149),(553,4584398364663119912),(554,16452051345033),(555,17548748612767),(559,88077),(567,34156429504),(573,4474263941430809),(576,32405557920),(578,17143962391721),(582,600790978725648272820088982),(583,6626365754330639),(584,6626366585862159),(598,6626363338420263),(603,47270113360),(604,2183901958442357270),(614,17554924198059),(615,34288812751),(617,17142886550716),(618,3392554749162181157),(620,7895894770921536),(621,8246431611442826),(623,31858448555),(627,53310635),(630,898987000796081023427722),(637,6992122648472062980),(645,16515248464424),(650,3429363253768696978),(656,34155127023),(669,31316855437),(672,25950509608),(674,12674635349135400),(676,33483509464),(682,17143691858601),(687,17487018151976),(688,8809175004828831),(691,17074703667368),(695,60132028),(698,8354875116201114),(704,33737496747),(707,9332120000696360),(708,31853726345),(719,17555870808237),(724,8495889228341960),(728,4584082397615973037),(732,34154340046),(733,32126883466),(736,2356471858189852823719),(738,4259573763872444461),(744,8175715096754217),(745,51726893),(751,4259573764133779494),(764,12530075127439),(773,44911245),(774,17212950832818),(777,16860746438821),(778,2189765556498677404220),(799,32810025081),(804,65399016),(806,15965241819177),(808,34290913481),(809,4331845700013886606),(816,30917873291),(817,34290130107),(819,33749059771),(822,17488091893800),(826,34290893495),(828,64084156),(831,8987433999614616),(836,1034912775656792148484),(839,34291182830),(840,34291182782),(842,34288009911),(843,32274470565),(844,32397163564),(857,61180553),(858,4511425704489982596),(859,11842745355919),(860,4494077950540206239),(862,208749),(865,203529),(866,207625),(868,199439),(872,17556949290212),(875,213789),(878,13288140005535),(880,6677621403167),(883,4259644135578880060),(884,34288818865),(886,201509),(887,2021525594702891529),(891,199463),(892,55650955),(893,64067260),(894,46487181),(895,8777844829810342),(896,4259644135578883748),(897,17488081895994),(898,1034821363151667218948),(901,34154076905),(902,30646815373),(905,16524543875243),(906,32397154976),(907,203577),(908,204601),(909,72327),(910,211771),(911,6415673073932936),(912,38607492),(913,1921853866328222618151),(915,31319215759),(916,50690721),(917,199487),(921,20075359784997),(923,16524545476653),(924,2347068377899075979404),(925,34288806588),(927,13766481484425),(931,32397163693),(932,3753621661748066352),(934,31319218341),(938,17137095488136),(939,33614573781),(942,199535),(943,204673),(944,208745),(946,32405550765),(950,16243075664012),(952,65076833),(955,203625),(956,17074301002407),(960,16448427742887),(961,17144231350473),(962,8988607743903951),(965,33465387657),(967,23123008137),(968,6556135951777430),(969,65392839),(971,17488091900982),(973,66972910),(975,59091664),(979,34291155639),(1003,17144229513944),(1028,32266358865),(1033,3898583485611839620),(1048,4258024621520000132),(1068,32405026989),(1069,65383108),(1070,37558921),(1094,31316856454),(1106,8953905211854888),(1108,31455794831),(1109,1299467443392221702),(1111,1750392832942435871),(1113,17131724417160),(1115,16455819415183),(1118,31853726349),(1119,32931145362),(1120,34291142295),(1122,11566520275590),(1132,28103232137),(1134,8178469260583081),(1155,34156437728),(1166,4584398364667838522),(1167,31865277060),(1168,31865277069),(1184,8458008256619017),(1185,34154315873),(1189,33483240145),(1190,4494045451200596104),(1195,581386830296207356271087766),(1196,16524814698668),(1198,7859057902819373),(1210,7859057904404525),(1212,15972895377449),(1229,32122162831),(1231,33484820633),(1243,4511425704497862283),(1244,15146918432933),(1246,17487022118055),(1248,25278107813),(1249,34273317031),(1251,33483500220),(1260,3392911073898690608),(1270,4258096021049998381),(1277,8742248823245992),(1278,23124581002),(1279,30914203273),(1280,31585291913),(1281,34291150495),(1282,31854777994),(1284,4293277228008235565),(1285,4293630721273126924),(1287,8390120671074353),(1288,1736990112672211292710),(1301,17074570515112),(1304,17555872907959),(1307,4185966819975155757),(1310,23666966573),(1314,10280714513697293),(1327,31856088719),(1330,14321487269511),(1334,3753621256284446765),(1342,3392910653373043239),(1347,2254039801739206746124),(1349,15418159063610),(1350,32126884011),(1351,23799861805),(1353,22588495497),(1363,10281332988987913),(1374,2273100447004601445543),(1381,8775843361131652),(1385,4295742474015004720),(1388,63028945),(1389,32126883471),(1390,17486879217319),(1399,16520352678481),(1400,16524005974665),(1411,32258740269),(1415,1811173899147758827570),(1420,17143550808729),(1423,3418736001299468),(1435,34288004767),(1436,33484298981),(1444,17143552896681),(1446,17212274735277),(1451,15966583996457),(1454,8777501774012585),(1455,6415673073930374),(1458,1736990112672209195556),(1462,14596632305833),(1463,8316453933619245),(1464,3393298721142766652),(1471,17142332344964),(1472,16386965454961),(1475,53303467),(1476,33479295647),(1479,32124522121),(1486,63037151),(1489,114319),(1493,2199420568770440624173),(1495,6803526734648457),(1496,17475181259285),(1499,10351222039006729),(1502,17484862279720),(1503,8178604278108836),(1506,16318107574956),(1522,32811090605),(1523,16243347257010),(1525,16249129646268),(1526,34273581227),(1528,24471752329),(1530,16661581514919),(1532,24471752335),(1533,32125833383),(1535,61962395),(1536,31854777999),(1545,2994939627847193),(1551,4331880749499502729),(1556,10313974195424260),(1557,10311773024685060),(1558,15691170269833),(1559,31317904009),(1563,17281662946454),(1572,31320527015),(1573,16860072462989),(1574,25009673869),(1575,32939018893),(1578,5282448598629926952),(1579,8316453934678061),(1580,61164169),(1589,33484804777),(1590,66945695),(1592,9291426235685385),(1596,3537448887293347900),(1599,8105693584379526),(1603,4259644135578884772),(1604,4185333083704415268),(1605,3418942028934687),(1606,8777495992421512),(1608,15691842407049),(1615,17075369240229),(1616,34290913433),(1621,3753903964982386748),(1632,39131786),(1634,31854774916),(1638,30249678495),(1639,32542936237),(1640,8742592823282888),(1641,66968766),(1642,12814822677698603),(1645,16799285475515),(1646,34288008379),(1647,16383207117454),(1648,28357499529),(1651,65916132),(1653,8317006100068408),(1654,54051409),(1655,22455852682),(1656,25146769567),(1657,33733826186),(1658,16524812852395),(1660,31858448010),(1661,31858448015),(1662,17209454042763),(1663,32125832838),(1666,32123213450),(1667,32123213455),(1669,32125832847),(1670,16861283309733),(1672,17487022116011),(1673,8142874722520726),(1674,23128775306),(1675,26486067365),(1676,32123213453),(1678,31049471626),(1679,32932193938),(1680,11842745355909),(1681,23801450149),(1682,65383060),(1683,31452124813),(1684,59089056),(1685,16454074589839),(1686,32130567823),(1688,51730597),(1689,55675557),(1690,8989089586313384),(1691,52529829),(1692,51728549),(1693,8742249091680424),(1695,12806295212199),(1696,30914203279),(1698,8460704588861608),(1699,16452050296461),(1705,33484559590),(1706,17144228728024),(1707,66945723),(1708,34291176167),(1712,65389216),(1713,34290893499),(1715,4087235710562836),(1716,33484825289),(1717,33483494071),(1723,34290920177),(1725,66974398),(1727,34289599164),(1731,34289608370),(1732,34291436772),(1733,32806896315),(1734,33485083876),(1736,8776878598490248),(1738,59093152),(1741,34290390244),(1742,7444104398663094806),(1744,23122482313),(1746,66945719),(1747,32132906127),(1750,25146769038),(1751,32935873156),(1752,17143962120380),(1753,4258024136435333158),(1754,65398935),(1760,34290919640),(1761,33484826777),(1765,17556950337743),(1767,33481125529),(1768,63292105),(1769,32543988454),(1771,8777020206598360),(1773,25953123993),(1774,14868009003144),(1775,34290913496),(1777,8670227180917398),(1778,34290393837),(1779,66940575),(1780,21380273284),(1781,11565310218886),(1783,16524806543015),(1784,10351428197436934),(1786,33479309520),(1788,65389264),(1790,16798482282684),(1791,3753621256553406524),(1792,14321487286926),(1795,16592989691590),(1796,17142341011592),(1800,34290103967),(1801,13764333998724),(1803,30256763552),(1804,33484300969),(1806,38527313932),(1807,4186389445971357828),(1808,4331633838806894728),(1810,31858451115),(1813,27686410889),(1814,26749511816),(1817,66974446),(1820,17144230531737),(1822,16864778488461),(1825,32939020485),(1827,38402539030),(1828,31862131332),(1829,17556010027215),(1830,17554396512951),(1831,33472999081),(1835,25009673871),(1836,12185801661065),(1837,3753903957592805948),(1838,17144095824617),(1840,16587347818665),(1843,17143962106033),(1844,2254040225876890908720),(1845,8777432656093865),(1846,61196988),(1847,13288141057712),(1848,2217922836815307953806),(1851,33484292791),(1852,13764332950150),(1855,31452124805),(1858,29980718262),(1860,17486991122529),(1861,62212749),(1862,16593240528004),(1863,66707577),(1864,17488096116832),(1866,17075377121445),(1867,8213862748890262),(1868,32676886716),(1870,4583551318849011770),(1872,32928516740),(1873,32928516757),(1874,6626779440683053),(1877,8492376602790028),(1881,38402539033),(1884,17557218513577),(1886,7894587353676952),(1887,37033097),(1888,16524811281039),(1893,41492101),(1894,33350342356),(1895,16519547372113),(1896,8809381163263135),(1897,185125),(1898,16587347818669),(1899,27686410886),(1904,8600134121500818),(1905,8812754063423661),(1906,34288009915),(1910,8495682662785167),(1911,44898948),(1912,37558916),(1913,51715725),(1916,31854776485),(1917,34287499452),(1918,32927468164),(1926,2273281190090261504662),(1927,15490523146372),(1928,7825802244214951),(1930,21243959942),(1931,31854774933),(1932,8742248280051849),(1933,1921853942472090087977),(1934,28506688188),(1938,21243958409),(1939,21243959945),(1940,6415673073933960),(1941,7297070828166278),(1942,32927468173),(1943,8742248823246024),(1944,34291178679),(1945,32405564111),(1946,3392803513667969066),(1949,31865278661),(1950,4169151857939541654),(1952,38133586458),(1958,32927468181),(1962,14940098106510),(1965,28501166741),(1971,33485087466),(1974,17144227934409),(1975,4494115950930774152),(1976,33481150168),(1977,9293627405898246),(1978,3392911280600848516),(1981,17487022085799),(1982,65383095),(1984,33476149947),(1985,31854512772),(1986,16449637537418),(1987,17555458446986),(1990,15693991201417),(1991,30914203275),(1993,9293627406424585),(1997,1811173830022269007913),(1999,20080727443981),(2001,27699004047),(2002,3392558803611570697),(2003,3392345773233689127),(2009,34290890399),(2010,32404240045),(2011,4185964888292611623),(2012,4185966820780986428),(2018,30254924447),(2020,8775229331034760),(2021,37031556),(2022,66974421),(2024,17068233376320),(2026,17484841533505),(2030,72237),(2036,6626366317419021),(2037,17484864389192),(2038,30645766701)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s24438,get4 s24438 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s24438 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5c78d2a5f84e6700886a22dd4dcb6419512105977118ac8a6367862a359874e3724e4b3928bbd396de4a0e54e1f3878e59398d6f22e196f5397d34a2e19351396d9722e19975392df722e78e23621849a5754e1f2e38b9e65e4b8334a8b81382c0562024e033728baa5e998160c59935373c95a34383165984dcb78d992d371ca4a2dc8b6a0348afa7009a890f9d86664d83e65e04dbf2148a9a4a64d7735d93e536dca5e2014db32298a81369ca82367cd9e50897f9367cd9e0c69f4a5e04d9f4e983164f54d9b366996a2e79965366cbaa2ec9971365cd9665b8b8665a4d972e58baa65e47930298791363ca3201e82d613982d935fc6ea62b4ad33c99f91291d3ba12593dd1d2c74a29148a72b488a664c83165e84d775e7831a6034d6365e981612c994d281ca066034d3b34e93a5355c4a2354c6ea5b74d2765c98820fc953932fc74a6568a471d593e11d3ca466578a4632f44a31288d251d2c74a1d393e9256c95a5fe4d4f5c78bd233b467700d867527cc9e627c97a5248c9225604d434dd849a4ee44a3128958e1259599128c4ae12897c534ec3e64ee4d2757198061269875347dad200180f1343d7425ca849a56248a72298ad1072dcda0724d0362084a66524cef33b97a24e9835e5e04cef33b83460d293e933bd9320d393d5339d97662084aa5744ce3250894a72c97e24ff809a03a81be1e19e79229c3320c7978119bc66e22945e317894b90b4da8276589c60b44cd755094ba12794d1333c5a2332c9fe078c0aa0784a8f291996a2a3953d32fc7c254f4cab5178c6e5914c8f65d84b265242ff69f82fe0ec8cc62719b35321ca3a2c14c6f28f89f229f9da65224c5765d84b6574482366e8821314dad63c988122114c473008c3f1ba817130cd5d650684165624c2354c84165e64c035e5994e105952d2dec2fa0bf802268e4a7b1788a7a1058b5765e84b65754b4f3478cc62c04b4302a81712ceca726054b3728098152c5d7a20f998812c1c9f20d398aa0ad4ae34ee93f212a9375078c1e259849ff2b889fe60684966224ae361d995212798052b5ce7e20e9c552b4d8125ca834a5fe4aaf5fc966e67749ff12c84a65f143ab2b68b160ea89fe5e84aa32049b222114a8f1f0995d29ed7aa12d958929cd4ba1059729178d54212d941911bc46e1784a6f65a8a4f5e7841654d4a4765587c61ef9531284ce4e12a95d5168c5a260697c612a958d168ca12168849e5764a1362284b65664a0b61f83e65e74a0765b84b65734a035ca83e65f1425f23c825d27ec3460c593c64ff97d1224c30e279889238698320f299aa3bf8eee2a28a7e1d18a3e71e97d262e83661d493c527adb1a63549e30c693c5270cb9e63049bb7968cf1260c98233c49af0378299268d3ba11d93ad198c7b63228661264c1f607b88c5260c47a1aa938125ecafe269497711e8afe373494f36e9b9e0a6493b12295d5249d75e0e643430d083120ca97a10d0d72a0d09811134cf9e1349005081c05e08196fd23bd80e1ef9809239d87e11d980d236c6a256d48d72eb8bba65a48d32869a7522dcbae2ed997122ccafe5fd9f1e73783c5052c14a560489310b9a31223d7da3c0447f0579c2256d412f04b959a11d958d04bc47e04b488b4dd847e4ee48870e38a625df487f5ca848a5624467119839d191c7ca1f198ba19198bd21ec266120475f045875d21cd54212394b91c5c116677470b1c28716606486f3cd8235219c1160284857607980a21a9605210da6a08d446b4d993ee1f293e106ec46a06e47d36a99b1a327889e29b435b0d6832660443230c893d50d4c3525fe47cf40c9d1240d47bb1ee93ea0d499311eec35a0d593d5198d5be11f9865120c662120847e57647b7620847e57447ab0c897810cfc33e4e9835a5e8433f0d0833e4fa47a75b2833e0c493ad1d7c266677473b3b686df01586dd1c2c48e1c2449306684924dd472f347872329983091c5c48a576470f2eb8b9a65e470b124958d1b7ddde11e42df04282dd1b6c6da5d697aa12495891b6c3ca2df86da0f28e6637a8d7a2828b7e02d847a1c2870e2b58b161b798c51c3c10a3808eca211813200596be3c281a6237470b5768dde57546db00f995e64a98ba27f86da38246df282803e1248e0a1b699391b5d7fe33c80da31046cf2b9842608cc9be32e8231003cbd66d385c60038a5a70846bb2bf86ad148cef229583722838af271289de6249aa614846af1089a4d1a7ca622bf9a32643830a1a88b69195ca622bf87f656d9a161a88b79194c5463f7464f1138139191c77269b46332f695e118acbe6578461f2898446648461720c9d9d171c7f667a44db40c84da40045970aa99fd052cf720528ffd160c0de211457f2c79aa515ec7063dd456b2bc89ce4db83c5154c0fe5bc451754897820f8986505cd6f205c9645119c05670f445f1c192610b9d7aa55083e2622429f1179ee90a5c7ca65642632168581096ccce0b9424b2ce8b4647b421f0fe9781078d6f61279685) (ReplayFast.packedGroup 6 0x4eb958e02198160df85de1a886c63e984222dc87c51b1c9c21a8c15a0c6837e13986533e9813a2ce45df0e193ae56380860df972a00f98160c38a023e985de1398de636287c61df8c3e598431b05683860df831a4fb99361b1846e54f88223e984e613889e22d58a4a68895b61a896f202a994e1b286512d5c31a05683864fb86c654f88223e984e6138837e11b89e2169c5a635849e3022830e5758b5629299ea1f596f2247c0fa0a982a2075824e36098e1208c6c60c6812a54f47af1ba96f11b1c31a7ee8fa6108988612695d61a0c49665385a702a96f10c6c15a0e1837e1eb89e23e984e23718baa2e1891e11b8e620228b720c685ae5ea8fa616b993a138830e5538de238c96f602a82a6208995207582361b2854631e85a516bca4a171431b0c3837e1eb8fa61388baa11b8d9654d992e5e78a4a68895b67cf831a34185ae37580aa0a88e561b1994609385461a04b7311b8b86056830e3808e860a982a2075824e2dc97aa562949229299ea03e98e21f58d830538d923604b73075815a0c3803e5538de63628b713a1d646030d54e3798d8a00f8b420304e032ea830e5e78e020c68e7307582a5398d2a64aa93e64fc8a4a68885c64dd93920a982a206d84ae4f78d1a786491f3718b8605689e23e984e21eb83860df84222478e6269596f602a89fd398cbaa61f831a02a8496651491f2ea815a0c38d422c2891e398958a1269741398c08a00f954e3798d8a30f4e0300f98565534dc705689e23e984e21eb87c536fcfa6369c4e21f14d9f02a939130fc2a60758b730318b431d188512c2d5ce126987d247c91e56049e305687ae0df83ca7ee846e2788b865d58a4a2bf9a2213f846e2b3c3ca26649e30df841611b83ca1eb89e22929a2254697da46785421518dca1798c01105d7821059521278c37e5d584b23008b420df8a79270c3ca13f48b764e84b264947c700290051ebc37e1398bd23e9813a5d584b630c84b21eacb4230046472358e92631412f04b93b118ac8b627098c5115ddda7d1415b0568f850d4c70e0d498c50d5cf3619b432b53d864663143170c597590c9c4560ca83264fa43532e198c90ced7d20d493ad056c33a18a87aa4eb815a5f497fa0d598b260447ab056862a0d497d118ac33a0568ace0c8432f7a68cf10c8c32e0c983210cbd3c60cb98a50cec15a18a97d25ca833a5fe462b05683161ea97590c5c3160c498a5128c7a627897590b8c08a7b9415b05687ad078ca2e33c415b07882e2128815a62c8c5a6508e79056c1e20b8815a18a8db50b8c4a230f82e21f18acf01788d377e8cf11f1ce0222942e330f81e20569b4a04f919e1ba82e259844a312887af30f815a2a084f9128c1e205684a2234862b1ba9af5128c1e230f815a04f9a6a0cdc6ea2e841e31f1815a33c8a2e7c6815a2b38a82078862a30f815a2b3884e1f18cf269c841e28b833630b8dbe2778cb61eb8b0a69584a21ba88d35989f4e5b343370cd86ea27f9a56128433739888d20cd41e31f18cf20568a2e7c687c669c8ace056862a30f910e213841e33c8a2e07887ce30b8dbe2778cb61eb8b0a69584a21ba966212695812b3d3821f1c15a1f1862a30f88522b3878a36c4acf0568da61f1cc3e13e477f6058baa603462b3718e8637187c60568cf230f862a39c8a5a292877e30e8c9e2a3890e721462b3658c3e371862a443477f2a088a63678ace1df8a8d1f1d3823e98dc61f18c022ce846e30f8b7212c97551f1c15a37186ea1f18a8236d8e8769c8a8d36dd64659883165b347c737187c668b8a8d1f1cdc61f181592dcd70e2dc9a226838db537ec2ce0b289ca73f4d7712c975668384ae30c4c3f05684ea4e08c3d332c5425b04c3f05684ea3e98dc62ce8cca2f58c3d332cdc611b815a13a8a8e2b78cca682951a00683c20e94ccb371815a13a8fa62ce8c3f5d584b231147c730f8fa50cdce962ef431b5ba8baa5bc415b140815a0c6841e4e0431b3a0831a2f488a50c6cdc60c68be6229431b2fa8a8e3598d766d983360c697a61f194910cdd3ee1f19365078d7c6619832e4ee415b3a08dc611b8cf23a18dc611b8cf228b8dfa05681e22f486d20cd80aa59841e307899a5056cdc611b8cf228b8dfa3328bd22f588de36382d61e580160069a5a0569c0e2d6cb5a2694a47402900e34d90010cdce9602a8a460cd81213a5d6ee0cd9391332ccca37ecdc611b8cf237e8e870179df937ec5a22f48bd67dc8dfa60594ba1f1980d37ec3363504dc737e8dc5373c00a49c4dc73ac90ba3a58ea62a08e963a98442371813e1ba8dcd371ce963a984423a18eb633c8c363a58ea63a18eb21108db2168983e3714eb736c9cda69d85a13accea63a584423694ea73a185013a8c00a44a9126352912d3a7c00a44a912634f91313a5c4fa3a1cdfa3a18e8b6258cf13a1c4be3338bd22298e830029101251c0ae4ab476721487662518731380ce0278c8d9d330ca6633083b5399ca625fd8e660c04e7f1968e7b327890e03c4e6b)) (q (ReplayFast.packedGroup 6 0xe2806a3058319072c00e05681ca0ae8eda1178382168c62a1f1445f07282ba10b800e06e845e0d4862a2bf8a4a269455325785ee0478b75117c1ca0ae842e003815a0e68eda06e8a9e2ae9a6e0028cf230e897a49b845e62e848e658442f00287c6473800a35291d50dec3821b742bb0ae81ca003815a0de862a73586450dec1ca1f142bb00382ba75f90ba042812d0aec1ca00387c618a800e072823632b813a33c9ab266887460ae806a10b831b04c810204b42bb056800e072823632b8cfa25a8fc604e87c60f28cf2627830e11e810a04c80660ae831a1c38bae76089390c6d75a4f19616022818e20d42bb003800a0c688d647441cb003812205681ca0de82b912dc00a4008f5a3f1818e14f437b3b684b670c8a2e2fb81ba2bf9b1a6b4837912dc4b62ff4547122941912dceda00291b20a5d00a6758c8a65c829654e44af63194f61f298b90aec00e07282b90dec1ba2fb8afe2ff8b5a21141cb00381220568ab22ad8eda0de82c212b8bce0029a6e400900a34d81ca675900e798864912bccf26d78a8d0dec00e0488fa60de8bce107c12a21c94f50deceda6988a8d0c6d8c662f87be62e42bb0e68159084c00a25d80ee0524123048806a778800e04e842e04b4123003873a056838a003c15a0c6800e6058bbe604812213b84e23e9821229c837a5fe8c8a5fe93ae40d8c9275196060768f5e0acd166230933d084c15a16481230c6800e2ef87c6003981605684e63e985ae29c94ba1f28d8e602400f0c6815a048800e13882123879a0e0ac8b9e57584ae16842b357484ae65286ea5bb4213056831a154812200382b213882126839cae12d82ba64d8d62179868610742bb0de84e272b9a0e0c382ba28f89e6169877e02288b63228a7e3b98dee6f8853a15185421b298f5169c4e26839cae1ba85e61a1919e33289c10aed93232385e61a182ba64044b71389cae0458fa635d8c021a28e59084c15a154812200384e208495d612d84ae65e994e54685e61a19936107c2ba6414213056831a154812200382b2138830e107837a169821254685de13888bd177d41a54884ae54b88ae1a182b9084c9e628f82121b145a73e9812a54e441f13886523e942b3042877a16e80560e5400f04885520c6815a0ac8d9a387841e00395b5107ce1e13f841e0f286ba366830e169997254f97a628f89f25228dea3b099363228b422a145a738784fe10786ba366830e2e795d254e97a27cf8de636285a64fa87ca214877665645a72d09f250fcccaa32296cd048c31a17785a6056812211b837a0c6830e0ac84e23e983f26218496168c7ae65343f33498a3e0fc863a16889e629f8ee637b976e1518d524f645df048815a17784e23558fa5177c31a39282b315487c5048c15a16482b2048868262141230c685520ac81222e787c516ec44268a45a73669a56387412320881210acce2205682b2164c4e204e42b315482b211084fd0acc5520c6815a0c385922e78a3e27984fe0f28d0e2568c8a29f8eea37682b1164df6e62045530c6815a13985ae154859265c85ba68385a516ed3464d284e65c38b7e0c395d616e837a4fb993632285d612d84ae657997a653807a28c951a0f085ed16ec4e62df830e1779935164c15a139855216b84ee2df831a0c385926839cae19d837a1ea808a23b8a3e27985ba00d89c23228a7e3b98ef637b8d8a5db854615080be07582a65b896c1270c8b602a96cd16ec9e628f954254885ba12c8a7e22b8ee61508dee6f848ef65d84b2652882302a96ed1eada0e1dfd3f212c86a336793dd19dcfa635d87a9164c55216b815a13b84e62df831a0c386a20de85922f5951a1df808a2088a3e27986763228a7e3b98ef637b8d8a5db854615088ae00d82e21d580be07582a65ba48af54485e654b4677548867664b4823574993212b994a5bb85e60a8990222b9b5a1508fe63f78d463fa477f4fa93764f58a3e279808e3228a7e12b8ee64f78dee1799be215093cd164c15a0c685ae15486a20de84e62df830e1b18c5628f89e6084c2123228a7e3b98dee5db853a15085921b2cc2633c46c74dd84b64fc46a31398fa62df86530c38b8a10585df3e98c3202389f228f8c8a29f8d7629e8ee6300951a37b85e66f88542372455316b815a1398fa62df831a0c3846e349837a15498864fb953e64d808a322849e65e8bd665a87562c39ee5154c55216b815a1398fa60c68d2628f846e0de8b7e0c389e618e8a7e3b98dee0fc976e16885464f680aa5b745a317795210fcd3660fc93b9154ce2205685ae11b837a1398fa60c68d2613b8b7e0c38d4218e85a22f58b0a1d5855239c809118ecc8a16e85df0fc986516bc15a0e1c4e604e431b0c6815a19485de0e186a218e85ae1df87c518ec652056831a177838613f83ca605863a36f46a3056831a19485de0df981611b8cce6959de623b463b2e198190e1c3860df84e62f98fa62ce8b3604286ae18e96624fe9c0e71682a5194c15a0c6837e1388651177c15a0e1831a) (ReplayFast.packedGroup 6 0xd1993905ed3f24a993764aa84ba4ab93de27289b5031c06213e40b712e8c45018c00e0249a4603184ea0188d4e2988e6625e866d018c0c601880b605e80920b39f0e00883790b3c0b6024842213a82ba0039a4612b417b024842213a82ba0039a460bf84ad018c092031842213a82ba00382ca01887166a0879227189d2275915267882a66e78cf205e8c41018c0c602484220ae83ca2df800e69180624ff82cd018c0c613a809210882ba0b28bea00389d229a8a660bd831a03a801a01883c66d682a251787ca5b940eb03a80e21e181be61b8cfa42c892e79e431b031809210882ba0f28b7e0039a460b3d3664e993f20b3831a37a42cf02480c610882ba0039a4633b9f3d0b2c00e0249a465fc97e20be82fe4aa93f24a9937602b9e2212e93de1ac82a62458cee19b42bb0038a562f9911a0059cda5f583c22a340c7003809203181472989f1e68240c70318123003809213c8bea2de970e35b8cf2048830200883b60ef85363149d99048ccf22fa970e27189d227583ba14d8c5231040c7024800e6908fa66918be644680220ef99e6272813629387be0728c21024c00e031809211b8362298830200588d103dd596327403b64889c600e40c7003809211b83620318e1e04882ba03d85020ca80b6003809211b836214081460d7993a61984a60cd9925051d976024800e11b8362140833634040f70038122024846e0d880c60ae84ea0b2814602d8e820b3835e64e98661298ba203d82a10b3d9762088d010b2ce82339835e0a242bb003809211b83620ae805e00e89c60b542bb1178ae1048c092003846e0d881220c080160b2412311b89c60b340c7003809211b8362446801607f4093024800e04e83ca11097a6048830e0dc836e13984e265c99364fb82b6322803e3798dea3628ec20ae85a66a395d62d0808603181d60a996f1169d972366996a1d58a890aed97265e8e1e321412300385ba024988604e85a611097a60ae9972387850204883290aec13a11082ba00345a711097a60f2800e1698bd2298971e2f599720c093ee65a80820ad803e0d3875661445a713a8b7e11097a60f293464d2800e65e8a1265c8bea28e84be4fb9cb238293fe5f881be1e19a2512fc34e2c18c7a19b83560eacc724e141230d29935024c00e0488a62024813a13885a5048c00e04883623a24123003809204e84e20489cb238293fe5f8891206f8a6a299986e33e892a0ea4123024812212f8e1e04e8cee0cac4e24434093048800e0ca809218e9a8e177463b024800e0ca971e048850213f830e0d883ca17787c62e797a24fa95d200f954e0218de63628c3e5bb45df36687c5171c2820f9ce360c240930ca8bd62df800e5c78122171830e0d884e63e98b1634e83e62828756322809239c98ad171c32a00385bb29885a738d830114adb9e1968309117d3ba11793f10cac1220ca84c338787c50cac3860488bea003832a0408ad62ab85ba12bccee5de445f12986a10cac1222fa84c200384f2110832a72c8e0a4ff97e20158ce206f878642c8cfa0eac92e689432b387800e0ca8e360dec00e0be830231d8f350cace360f28ae20c08a360ca99765ea8b060d38c7a19b432b0f2832a574958a0d38ddd0cac3ca12a97426208b063229e690c6cd7a0ea42bb44680160089061056d02a2d19039048c00e0dc808f38d9119003c2ba31e808e605800e5f48bae002815a0c381223b694ba102831a0de98110c6c08e04894ba0038eda0ae98160568aba0ca42bb023981600397d22eb800a056830e0ae8eda52e840a0c698125fe8c8a0dec4de3838eee2a287460ca431b60594ba3b69b661f2832a603877260242bb12b800e05682ba0de8c16117812d0aec31a0ae44af023800a12b98125fe8c8a40244af003815a12b83821ce44af003815a0e6808e605800e05682ba3b694ba10b8ab60cac7ca69b9809072c3c233e408f003812206e81ca0ca86fe1bc808e2df835218a86462928afe1718b6a1a59ac61a6829a14a85a6014d8a601498a1023c15a00381ca04881ba0ca85de3b6805e0e08c9228b863a12b815a00381ca04881ba0ca85de3b683821bc85da02398d6317897a1c2463b1bf86f22fb8afe27a863a0a69b1a71c463b0a1868a0aa80e5177c1ca003815a0ca81223b6991a0e68aba12bc85269b8a8d0cac00e0488eda06e84ae2df835218a864629285c60ca85a72eb893914dc96a0e944af12b800e04885a6072408f568808e14d45a717786f1023c1ba0c398c662998c25688a3e32289e60238a7e3b98dee6f8853a15098a27c285e600a852512bc00e04881ba1698bee2ff815a12b88aa0e644af169800e2ff81223b6815a0e691b212b854612285ef57587ca57245a7003812207286f216985df3b685af40d90321f388e21a598da77d919e3df896a3709a66205874d169c00e0488eda0568ab669b85a612385ae2f38a8d16bc87265e87ca65845a70ca8ed9117c102249437b003815a0ae837a0e3431b003837a05642bb056800e))) (q (q (ReplayFast.packedGroup 6 0x4800e1bf87ce443894e5f88035018ddca34a82fe62640370cf975a4f1834e630402f004803e0d4800a44a847a042800e00d8cee5ab92f202680566f581ee46282a200b81f621881860c1851e1569b9e21b403700f8352004800a44a800e29584d25d689fa62940130238092003806601b803e1bc801206e80d60b180622ff8a6200d91ba5b6876e20e885a56e868e5188d1a55e4037003808e02480120d9846a00f800a024830e023800e0d9806201986f201b86fe11580122df81ba03583ca02d84de3838d862988036021830a00880822dd80be1a281d60a6408700d803e1bf8dba0a681d602f808617b941900dc04200d9531035cf021a19519004c08e01a8132043809204e82c6041806600f800e1bf80d636e86f21a180622538c16049806e1158bfe2058a622df8cf242c99ce0368fc603a8662004963e48140eb63198c26298c8a22440d7023806a003806e02bca627e58309024c00e01b8a62019803e02488b206e409300385ba01b4063023800e01b8a62019803e0da88b200f81ba018808f003806e019803e3b6897629886f21a183e501bc00e00f8bee2fd806e03a8066286836a29586fe446989202b8dba0a6808e2b2844a7a69165023c32e035406f00f847a019800e02386fe1bc875e2fb8aa62ad8ab20c38eda2fd806e295809204e408f00f8bee003808e3b640ef12e98b502dd3c656898a662e98c232285d5019c0660538b5e00f80b62ff800e298800a05c8656052828203b82aa0c24173019814e2d7803e02d8bfe0038a6200281ba6a385c6052414f00380660538a620028171053c00e00f80b62ff806606e814e2988e360c288de2699c9e2d4417b6c6933d053c03e00380660538e66260414b0a88149053c00e019803e298800a05381ba05cc97a291414f00385ba01940fb22293c502dc06603e8aa602d803e003836a11e897603080ee2d782a208440b700f800e0da847a2bf8a62277800a02d40fb019803e002800e03e81ba3b68afe2868e6602d97e903ec00e019803e03e911a399801607f847903ec0662f3800e29880fa56e911a53289325f540fb00f8a7611e406700f8bee019800e00f8eda0da88d2005911903ac36a1e2805e20240931b6819a4f184924fc4067003803e2fb80ea0248c162fd819a0199d727988e3d03ac066003803e2fb9cda2959b127989891019c092305810a0e8800e00f8bee2fd819a0498816295800a73680ea2ac8ab604e8cf25ff90b25f58132307892e24c896a211806603e871679487f205382a60b79bba15b88ca1428c0a096923a086824636a8dae38e8ece170896e19a9279053c1ce09d81fa158891903ec81271684b503ac03e2fb80c7023800d02dd0024038cf230b9fa1024c03e2fb847a018c06a003836a7e5911900fc00e0249a4601883720db80ea00f86ba6f78a621f59a2222383ca13880c202d97a665c93ee031953e57582b6021824e03e8dd6364814d030c8da68540b7018800e024803e03a8a62688888e0f2836e0dc830e69180b62e78d9a4fa95d25e8808603040b7018800e024803e03a8a626888da6223403f00380620dc8e1e0db830e0249a4605c84e23e9813a5d58b8a27c8a3a02d97a664d93ee00f8d1102dc00e0249a4601881721388fa60dc813a5d58b8a28e89f2387830e1058ada3228a7e3b98eba02d8fa62fc9cae1e486861f58c023428b4902dc00e0248062138813a3e99a4602d8c3105cc0ea00380620dc84c103ac062003809269184e613b8fa603a86ba3c09a0e5469b5a05c40eb0188b7e003836e0dc830e0249a4603a97a665c99364fb997a00f89f228e8d1103ac00e024806213980ea0dc8fa613b9a460728b8a1058c8a09c9b9e05e42730029009072c38601841730a8817103ac06213980920038bf25c3836e0dc82720c2801600880b204d83b60ef99e627280ea2fa81ca2a84273024800e01884e63e984ee69189c62748a661ab83ba0ef801a03a9c7205ec2a605c40eb018800e0dc84ee32e81ca0028295018c00e02480ea05e8061048ca5644680b2251406303a80624d1934a00384fa0b38a56446989202c80ae0bd40eb018800e0249a4603a86ba3538a625c78e6656e8afe4cd8bd6051953e0c093ee1f58b6257594ca02080ae0318956247827103ac06265e800e02480ea13a8b7a5f6812213a8d6e5758b7a5c38be6446996a53280221f683b640b8686342994d03ac06265e8b7e003809269197a64d1934a13c83ca10882ba65c8bea28e84be4fb82ca02693fe5008a6a29980c607380ea146801a1e183c603c899267840c70a896f1018c00e0248062031817b2988e6668840c701880c605e82cf387800e02485020ca9a460b38d2a33b93fe29987ce6e78e790b3ce1e0ca800e0249a465f88ced05ec00e0249892446802202b80b21438e4e29580c6018850205e82ce2e18e5e4d382f773692ad0b3c00e0248502624911a0089f0e02b80b23939a460ca82ce0bd8c621d9893e1cc42f7295865d0b3c80e05697aa) (ReplayFast.packedGroup 6 0x6e18299016daa6016429705e815a003802a2b98b6a0a584e21d8429705681710a0c15a483427734b812d096ccd21fa424744381970658bba2ec98c1087d9ce306999d065d8be2ed996505ec15a2af800e0918a26087819605e4247087819605680ae2af4197003821e065821236c815a13e42334ee83e24e94197087815a0038e9e0658505087c00e3858029086c0ae2898179065c446229415b0038b2a056419306494f505ec0ae07f805e0b5415b003817a065815905ec00e00a8bca3e9813a7528bc202b815a0e3800e2c88bc22b98cda05e940907cd8820f59539056c15a003802a2f28bc20e681ed056c02a0038bc22f2839207f8fa62f18ae62c8813a0af8cda4e39b1a3f1879e78e8f921d29cb503ad4ba11d94d1039d11e44f8d4644d407b0f3987900ac07a0038af200a80e6772806e0ee40e701e800e07c802a003807a039811601b9409039c02a03a800e01e815a2bc8f3601b9b363e9848614c80e5056c15a03a802a719884202b8ea107ecaf26cd8cc667d40eb00a800e01e8af210980ea77283b903ac00e01e842603a84fd07cc15a34b41cb2bc8231039c0e616683fa21f402b01e800e00a8af2072815a48341cb05381c905cc1724a19faa40041d70089cf1064c0ae5f4975a31b98c1056c0ea0038b2a0568fa505ec17a549415b00380c610740eb003807a52f8b2a3e98af21ab812a178402b003807a00a80ea10c8c161078fa503ac07a003802a10c8a0e2bc837e0f640bf2e6954100ac15a0038a0e00a807a2bc80ea08680be17686324838aba2a79b1a6a98c96227880e4048a0502fc15a359800e283802a01e8af208680ea10e863207e81926c685da02f890e2a69aa902fcac6294880e40480be3e7419345281d602f87c27cd402b0038b2a00a40e753d854652e402b0038bda2f7821a056807a2bc82462ac8a962ad85da0ef8022006802a1cf87420038af22f786f20ef801a0088fa610e92ba0938a0e27782ae1bf80e62648c063038c123cb876a1bf81f235981923f182725879cd22158542087424f1a183b9091c00e056807a2bc8246001800e2f78fa614c8cda04a81d5091caf254983bd086c15a086800e091807a109863207e8171091c21a0038a0e3898079086c8de056807a0038af22839b1a2ac800e2bc8d1d075d4f652e8312524415b03a838a05680ea0248abd056c00e2ca80ea3e9813a10740eb003807a2bc842610d4087093827501ec086003807a01780ea289815a09141cb1f48c91056c08662c807b03a9c6608681d603a800e0218a2609682823248f260e6888230b807a0729c122bb88522009012659996e2e381590a0c25a03a8aba021837e0869a6e21490b607e90323f1901a1859cb5096c21a021800e0969df211181fe2af425b0a0821a0968abd0a0c00e02184463a6421b003808607580ea64681ed03dc05e03d41d703a800e0218a26075821a01782473249d422c787d1086c0ea0759c66086824607f839a3a741ff0c981fe5f442470868086075839a00381ef2ca9df1075c0ea719821a09181ee2ae81d507bc08662c82460a041d705c81ee21481d50a0c21a03a9c660968e9d091c0ea086800e0218ab22ca917a091421b03a8086086837e324800e1118a265e287d109dd8ca2e398c1093cb9a2ed997507fc32609d40eb0938cce07f800e03a806e3e9424f093920d09dc35a4eb427350c953221a9545096c3220ce42572ca86e1093c00e33381fe2ca824703a8fa507fc00e745808503ac0ea33583d607f421b021800e084c44677c41ff5f1848e62241fb07581ef2e58bba63241d762f8b9a65b40870218cce14487de04b41cf1ba810d072c90a2aa87d105cd28640c41431cc817224c8952050419b30b85b105ccb322bb8731042c2a6043408733385120428086003817204b89fe2af869a78a806e04d41876f28f3505cc00e3338149053ca1e59c414b031851104cd7a254e83e262041275e598760f8952d042c086333851202486fe1bc810a21e9e4e04b410f7f4945d021c0860438e9e7198ea1043ccce02180ae2109c660429286136410b0c597d1021ccce021800e2ca8fa603a84ca3e3410719b9b360d540870038cce021812d03ad7d260c849e63240c72ca813902fd8be391980d02bc3425f494fa630409312887a65f440872ca8fa675281026d084a2095972901bcb2e206403f6a99bf900bc78a03c40133308b4d003c01200f800e00b81ba3b68086024806e02b836a1bf86f21a6829a65085ad02bce667728d2a69f40930d4862a0da8e65021c03e00b81ba004800e7bd83523f3402f00f800e021809202f806a00b86f21a580ad00bc01200f802e00380be0da85a102fc086004803e003847a38d869d024c00e0218a6200b801200f9ef611e806a0da862a1f186fe5ce80d22908b6a2be8af61b5894e02b408f12087e1021c03e0d480123f3406f00487c500bc00e16e89ba00b4067029826678a40631ee98c2629835e4f1402f00f800e11e802e031806200f8352)) (q (ReplayFast.packedGroup 6 0x6188dd087c02a0038a0e2958da205c40af02b93c5086c02a0038a0e29582a22c78139081c61249041ff6a98df5012c04a201419377c800d05ecb1a011411f04797a9016ca562b1890e016403b339828a0d7834a2b8803a0b9811f56284aa5d040fb2bc8522502970e04780f9059c3aa3cd415b327890e05e412f0938b79044c06245240fb0538c926c68cde0968c9d037c2324d940af4ee83ce4e9407b5e6807a62e40ab0538da1020c666298830e67f8886020809a797874645580f9028c7620c240936c69aa6087405f2b99379014c19a6a98909012c89e22e8fad011daa6324402b056802a0118b5e01280520039dae0408016746405300a800e0118bca014804b056802a0118b5e0038bca028805e1448826003802a0118bca0178bc202b838e012405f0038046028805e02440a3011815a003802a2d78bc22f28ae607f80a20e48512012847e6838b266cd404b056802a0118b5e3e58f9a0038bc62f2881e01240a3003802a0118bca0568b5e2b98a266cd86d2028847e7d18111028c00e289802a0118bca2b980a204b84320f640a3011800e00a8bc22f28399024cb2a662404b62f95ce122980d011c04a011800e024917a02888423a880aa02b40a3003804a024917a011802a02a80a202b80527608196134914628598bd028c00e0568046012809202a9af6316802a2b98a4a0bb890e2db805204080a200c9bc502ac44e13d409301280461408091025cb6e6eb9aa6059409301280460038092210821a3a840930128046056802a0039af6024863e76080de3168c7a0f280aa06584d2064820602580f5081c1fe3e740ab3168ae629282ee00c8b6e24387fe6f1826e1b9886602a4093003802a0568c5a02489c62898a1e3eb851237d889e4a59ce1024c04602480ea056800e00a8ae621392962d99bad024c02a003804a2b98a4a0bb80926a98df67008b6d024c02a003804a4ac804618c812e10c80923a040df68385ce4ac40ab0818511012c00e011804a02a80cb11384fd02ac04a0c3804600a800e03280de13f83ca1119a5602a96ea5bb96622ec83f102ac04600a800e13f815a32b80aa3488a5a319999d037c0ca0128046056802a00384fe1098b2e037842e3248ca230b9c964049bfd037c00e012804613f8426214827603782a62484277003804a01184fe11180ca0e5417f214857e0a0416737d9ea9032c04610b800e012804600a8a4a0ff80ca1fd815a6bd8aba02a87c65ba882e1ad40cb012800e00a8a4a0ff8a0e01180ca011815a003802a2b9842e045c03e24c82dd032c8522ae842d012c00e0129d161f780c9044d6625a984765a140cb003804a014c43a04b404b011802a0128112032851200a815a01495b6045817e7d98166792839105fc04610b416700382ae00a9a0e2cb95b62b98b6e1fe815a3169af617982ba337821d014c00e00a8ae62db815a0128046014842d032c04a011800e00a8ae60328b6e044ca4a03ac1961f140cb011842e0038d2e00a815a2d9812e1ff87fa03a8ca20128196003802a2b980462898d2e4ac82c21c790b66a99bae245819e37380ca0ad882903ac00e00a8ae62898d2e04b815a6bd8c5a00c826e1849aa63f19b8606782b5012c15a011800e00a82ca144884e2148b661f9842e6bd8aba0a08cde01282b9032c8e662f40536a98df60b38805011c046056800e04f86ea01484fa1118db62a0405301184e204e805201184e23e9800e056813e6ab9c4a073405301184e2003802a28992b1011c046003816600a805251581960bd815a636800e0148a2634b812e76582d5014c15a00a9b4a0148886003802a2928166797805205698da1bf89ae0e24053056802a04f8d1a6369b4a6ab800e2898d2e014812e057817e72585262179b0e33785f20448925014c02a0038a264ac83ca7458d2e011815a6369b4a6ab830e05986c23418a4a79783821d1827605f80ca14980525f440cb26880ea0a5919e1378e0e3848d863af82e20328d5a16397f90a5cbba2394167011815a00a800e0a581660aa81960bdc0ae3e742ab2b98a4a6368a0e0a886fd0a5c04605686f21a68696003802a2b9814e1bf9ac60a8861229282a9059dac6289917a34b92b26369b4a7ba8296059812d0b7c80633782cf2279b810addcd2215847661e961221a988d011c02a21387ee1f9815a2d99d82214800e01182b62b986f21bf869a1a3812e0ee8b76006811e3458d1a2618b2e66780da21787260a689122649c410b2c02a760827600342bb2618d1615442b72b98a4a4fd9e5e2db878a1fd82760e242972d98ae628982b5011c15a01199421bc8cfe1bf4047056800e00a8a4a0a580461e09cba6e042b70b5801e1499c966a99b0d0a5c15a31698d621442833168f0505ec00a26c415b0a5828205e815a003802a2b98e162da8a5a0ad839a0e38c9e4cf805e2439c250adc00e00a8e160a5817a0e6838e0179f0604b42ab1bc8636003814e0659b1a3f190323fd8f7e46798d6185915d0a8c9de6c68c2e) (ReplayFast.packedGroup 6 0x14a85122bc9b1a056404b1bc85da1bf80661444047004802a011804a6bd8171012c0120129e5200a800e15580527198cae2b986427b74053004802a0118171012c02a00480a60da852a01182a6004802a00385aa05c9006719916e065404702986f21bf875e0198266144836a14a829900ecc2e3348cde6678d6900cd3fe299809a446852a39e401300a8032026800e004836e5c7861e4ff94025f8911a0598a6a29980462ca8be23e984f202b813a00e9c4a69086f620280e207d878e08e899204a92d500ecfa604c82e613c8516322810e1ba8126342803a456404700a8032004836e5c78166026911a500800e18784fa10980ae452811e339834a0a2401300a8032026800e01180124ff911a29881660128b2a08c93fe271985a500813a144812e1bc404b02187cd004c0460038012012823200a80320dd80120128bfa0038b1a2ca86f21bf80c60d9809a14489be093970e1a29e561608299012c00e0048b1a2ca8b2200c802a0d983760118a622219ba6673804a237888e052404b31a885e3e9809a1bc816e0938c1a14492ea33781e5004c03200a804a0dd8086011802a00387ce10b808e6ab806e34a8011012c03200a83660dd80460038ae629888862da9b4a10b404700a8032026800e011940244680ad011c02a00c809a00383760d9852a0118b2a2c69ece0a5826e0758059011c03200a837600380460218fcd011c3763248ae62989aa500cc00e00c8b2a04e800e00c802a0128dd20148b2a2f28bde3e980463368cee6918039012c05200380322c68b2a2c8804600a804a020917a04d911a0c080362988105020c04a014800e00c8b2a3e9804600a808205988dd012c05200380322ca802a024843a04d804a0c04093014800e00c8b2a3e98b1a011802a020816633684c602395a2632812e03b40830519df2752405300380322ca813a00c8046003805237484ee237405300c8046003805223781860118052237830e00380322ca8fa62df802a2f08bc62239d4a69880921e580b663c84ca05a8ff9014c00e00c8b2a00a805202389be502970e00880822fe81a60c29e5629a88462ca86f21bf839e1a29a620258799020ca5663f40530c3800e00c8b2a3e98b7e011802a2f08bc6730839e0359a621e580b607c80526d285ca67f405363c816a405902234d901d00cc04600a803210b920e6d2938500cc00e014864e0148046020803210b4083003843a0234033003805210e804600a8ae62988b6a6d2813e32b918267f803204d845a0e7403367f80b20058ae62988b6a346973a283836a00c871a2cc83ca02098f1014c04610b802a014836213880ca3e9804600a920e6d2813e6ab801207340cb3e9802a0038ae62988b6a04f899a0734053011800e10b920e6ab8052023806e26f4053003802a011842e4839b4a6ab805232b918204f89862b98a622db8d1a67f859600580b21448a2672586fe217826a2318092032923e065879663c816a40640cb10b920e6368852025c9120a640931ed98c1014ca560da830a144802267c404700380462ca813a014800e0118b2a4e38b1a0248bde2f28be24e08fc633b8f260a58f922038c2a3e54093014800e011802a024911a0c082fa29882822fe81ee314851206989cd024cb2a0058022095805b5028511014c00e0118b2a04e800e00a80460148ab22ca8fa64e38b1a01683627338be2374829605e8cde7218a92225889a07294da32f9fd5016c0462ac800e00a805a2fe8a6205e405b0118ab20038b2a00a938e2f181de29a96da2a8970e02340532ac8b2a2c68b2213b9c320e78cde095801a502803e012ca62023404700a800e011804a05c9af6059938632b8ae62988b6e155814e1909b95012c046003804a032805a011805203a405b011804a014800e4a68a22081404b011802a003805201681727198ae62988b6e02581fe012405b0118052003805a03e84fd016c04600a800e05c9c662b98a622db817e066888e1448a266e5405300a800e2958a0e2ae821e2b98e162db885204540470038046014827e003802a0118052016809245e8036091409356c929a4a592422169efa7884053011800e7458052164839d014c00e10e802a0dc86f21bf821a1a68e160234047003805200a805a024814213e8b2e2c79b1a1118c92327804633b8cd2225889a2988b822af41430658275024c00e00a8052016809213e80fb2cb8b1e4a584cd024c00e00a8052016885224382a200a800e2cb8b1e4a69a726eb9b1a00d8a623cd8abd016ca56283911a6248ac600580b27269efa243805a3858b1e0509025014c02a003805202484e20d88fa60a88ad203e813253680de2ec92810a8c852328805e0504093003802a01480920658fcd024cc9230e96da4a640530538a560dc836a1bc85122bc842a02480510a5c14e1be40af05380466c68e7d01ec0ae152875201e42830038186018977909dc0623e7426f71c9ad211941df2fe8b222c681de07f9bae227890e79d8aa1096d5de40c4233)))) (q (q (q (ReplayFast.packedGroup 6 0x4f9a6a1ba8c7e3f4409f18b8cf22ca809e6d2920d027c0ea18b86f233c8b2a0278df674280ce0368cae1af800274840eb18b8cf22ca80e76ab920d018ca9201840e3241896618b86f21af9c6601e9df66ef8a4a15f408f252894274b99cd019c6f207184e2048845210f405f25f8b2a0209ba2017808e33c894a32c82c231088f2799855e0189e1e1358a9601940df6739dc5035c26a725403304f86ea32b9aae261862e00c40c71bc84260824033216896a23f826a3ab8cfa00c8b1e6cd89de01b9ab203140cf00a8fc9032ca9e7b840c72988a5e2648399030c1ae161982615e887502ccc5e2439ed9029ca821bf405701580a6492408f27282c602340a774e924d01dc85a23e896a30e90b6692826a33d8cf277080766678942724817602940876e88b2a0218471016cb2a6bb97c900cccae261862e216896a23f826277d856a0a74023008801a0eb40072ca86aa0ec8005009c9166b58c6211281be5a4820200c857268f8026180402b00a805a6ab80ad016c02a3f1805a1899ac62338fd602880b224580066d88b1a30783a6085892a24b8fbe15d96323ec881637040b30838f5606381aa08f867e723402b3ed802a3f188ce02c805a02b9b4a26380523ec8fa63708b2a13a88162fd8b5e67640b300a8fc6233805a02c8c5a7198cea6b48b5e3ec8fbe6458fc102cc02a3f1800226380523e98b2a18b8e8e33c8c1e0858fbe6b586bd00acfce0288cae3d38fc6233805a00a8fb1016c0023d9402b20c8dc1000c02a63680b2028805a6ed800238140b713b9479000cc7a00040b3028898e016828638a80b1000dbb60a181b638a8f2246f91620018eaa3c580022c698ad029cc5e1cd405b0028fba636805a1a2822a0298f5626280a23a3862632e860a3e980b65c380d902dc13a3f1819e730818e3ec8f8604a858650b405b029805a3d540b30148fa5016c98e3ec8fb602880ae0148fa618b8b2a13a938e33c8fc6307818e6b3853e3e188165ae40570158d3e01640a71a480a202680a635c80ad029c692028898e0298e0634c8053000805102bcee23f540a71a4898e0888e8e3948fa6003861a3ed40a33f38d3e3f5409b73084ee06840972768a29024c0523e9408f2c9990d017ceca0174087258825d020c0365a6407b00d9afd019c1ea0e6406300d8241017c036033405b352925d015d25a34d9255014c61a003404b58698de21a98e5011cc4e25c403f083818900ecf3e3f14037054802b0028fb9004c12a51c400f003802a00d803a0db801213c8b2a140401300a803600e836e00493fe29a97e2003861e5c794be3938e6a00c80462f884ea00f8fa61a48f1e04981320b98d0a1458c8a40f404700a803600e836e00c8e6a483403f05799de046880100ec00e00f80363748046237803e00d800e2c68b2a011803a00494be001813a0428fa500fc04600d8502011842e00a804a0bc803601180120038e4e324814e337803e2c784fd012c02a01180120299a160c28a663cd8171011c03a004800e00d94be00a8e4e0118be213b84ea37497f23e980c6037813253687560128cee336404b6b58cee3e4404700a803600480464cd816600e8e4e33b8abd011c03a004800e00d94be00a8e4e1388fa60129b4a017805204e851604c82e63228b8e4a78d0a01140536d2805e13894be3939c9e0538f26214813a2cc94da2bb8802404404b00d84e200a801200380a60284047073812500ec02a00d800e0d8821100dc00e00a801200e8036011804a029911a4cd80522fe8b2a35b8ad6144405300a803a0049336059800e00d804650080a644680ae08d404b6a08a6627180a6446933661680f60598b2a08d40472c4804900dc02a00e80126a08a66029911a01193360038166014917a10e80360d58e9e2ca938e2fe8fa6490807a76b883a039405300a803a004933605980a64468046003805214480366008b2a3a74053011803a00380623a78b2a0644047011803a004802a0038b2a35b97f204e851236e82d1011c02a004803a4cd80a60039a825fc911a0598a660448c9236e8c9e3348cde67e815500ec02a004800e00e80460d980660d9804a029823632b8052144805a793405367d80561c54047004800e0118052019c14a2ca9801014c03a00a8012029805278a806608d8cae016d4060164067014802a00480a678a804636e9e51016da161cb405703086a5014c0120038046144802a600803a2cb805208d80c207e4053004802a003804614499f602981a65af4047011803a00a8012003805208c9a162378b5e6f3815d014cb2a1bf86f20999d961b8404700e842e003802a004836a00e80a61bc804602187ce1a587223cd40472b98a622da8696685403b00e9c323078ab200a8012029852a011800e4e3817a2988bfa20584b5011c03a2ac802a00480a61bf852a1bc82660a6403b00a80120118366029837614a8c9200380525d180560409e4e67084666f4803a2439a25014c02a011837600380120d9804a3248c3a05380a6) (ReplayFast.packedGroup 6 0x88e6d020c02639480222bc8062001814634b8e6e0608a0e0209a2204a80060af80ea3f340832bc80060608fce39b8a0e051806252f80f204a9a221cc80865588b8e5564027009802205480b602086fd02dc1521bf8022054800603c80262bc818234b806252f80d202d408352f815200180f225f9a526ca8996020889622786ce20440eb2e380e902dc0861cc816d009c02600180b6054806204c8005027c09e0b9414f5398b8e537402705486fe3f380060098a2604e80c605480620df812a51d8b8e51b402705480060188025027c09e0fa83de52940bb01f8cee02cc0b20d283de05a40b302c83ea029835e4d640b305a835e4e740a702e9521021c81602199be00b40a302880a610383ea05a83325c640a702e80a602c4133031802501fc13201f83ea053416b5cf94ce1039865034c0d204e41136c58111047d56a65e840e5ee40af25f885a25880ad035c0060358c8a04c40d7001811e035414f0f7949d047c00610383ea64440f32bb8df62878e6d00ec036259803903ad54252983f654240e353394f20f49521035cc8a52783de53740bb53383de52340af046811e4db80e101fc07e537409b00d800d01ec0360524047053801a7c1403f00d86f100ec16a33e40230028fba00180223d9803a7e2828e7ee89023f18fbe1c1800604a80366669e3a3ed861a54c403b00880ea3d940230028fba00d80226ab8fb6024800a3ee80226d28fb206c803639d8fc61ec9ba2267807a3f48fbe3f08c1e01140230028fba0268fca0a48f5600f8fb20088fd21639ba23ef88ea3f580067ee803a04a883e4b380d63f040230028fba0268fca0a48f563f5803e3ec867a00180364e38fc604a8021026c00a3ee803602b938e00a403f3f5800a3ee803e0168fc900fdba23ef800a3ee82923d5800604a9fba00f861a3ed86860268f8603c80ba19f936900fc00a3ee80067ee812a0a4820e3d59ba23ef88ea06a803600f9e824b48fc636a9efa7998fd23f08c4a6ce406f01b90b500cc5fa00c41832b38005037c0de001417f6738cf905ec9361e8403b16388f600e417706e81167524023063802105cc106043862105bd6ea51a840e592416b0f28565059c3ca4dc40330f28031001c0063e940970f28095058c3ca37e415f0f28199056c3ca153414f0f29409052c3ca1b841470f28761050c3ca228413b0f292b104dc3ca162412f0f28e99048c3ca386411f0f28b01046c3ca5c341170f29e2d044c3ca26f410f0f2985d042c3ca68241070f29d45040c3ca68640fb0f28c2503dc3ca67940ef0f282d9038c3ca0ed40df0f283bd024c00602440d71ca8161033c0d603384020f4935d035c0de10083ea03540df18883d253381da50940d760b81da58240cf4d883ea4ed4057003861a01540c705480064e0404b031804a1008406555956e21a943d012c04a106950d01dccba01d40c77348272102962e657886a65f40c328981e102cc33251f40a70d2831e52d40a3028834a26a40a35ca83325e0408f29b808e104841a526409f5d4840e539408f5ec840e55740871d6825901fc40e5d240771a28ac101bcade18440677e68029018c00604e405f52094ce0d294dd016db4a00a9efa02b40335c385f61fa40277f4871204340230839c3a759400700c80222ca862e33c800630e97120334007001803218b80222ca8cf230d8e2a009805a0a6402700c802213a81a6318862e2ca8cf230e802671c9e9a37c9982755400700c862e0088b2a33c8c36001805b2418061001c03218b80222ca8cf213a805a76a8e2a0a689161af80a6001402300c80225c4809d00bc616405882e40c4023027829218b803201d8fc66b0890625f802200b8c6273b85b63278c1e30b80661ba806e3d5402f008809e0a4862e00c80763f1890625980e2138802e3078f863d581823ec402f3249b6a33d9cda0234023027829218b803201d819e2599bea2419ac232e9b160e98c2e30d8b1e008809e25983a600c9b1630d8c2e3078cba0a4862e01d8fc66b0890603186361ba80de02980b20218f560308fb1008cc62069868632784e2113844601780220ba802e01f822e074409f02780a23f240a730b8cba032999e6a997fe0ec860e06e846245f82c2390409f00c9f9a03340873d8827a3d440832599a5270b8849017c4261ba860900ccfd200c805e13a9d1d00cc05e13884ea00c896618b9b4a04f9df669a93861ba844632680a5017c05e3f4406f09e8f65017c62e1bc80321bf828e259808601b8b3e1af803201b808232c8cb62ca809e021862e1bc8292017406f02780327478c1e18b86fe0a389660a49df62cb806e3d58fce3d9827a0948fc60358fc1021c9666ab9f6a747405f017990e0219d2900cc03213a920e00c84e213a862e69a8fca18b813e1ba80a61389b4a4e1802a25a9df61118c9903ac0023f2403300c80db02b8fc900cc62e00c8e760334033483862e1bf98da0a68032033409f18b809e01e8cf22ca9d1e3f4409f027862e33c84e22ca920e)) (q (ReplayFast.packedGroup 5 0x3f19eb6012401700d800606e800e1a2814a005801a037810a274830a765807d003c042000802a003951646f402b010802a01991b500ac036001802a33c404300d8091004c0e600d8006010813e004800235f83ed004c036001804204f814a01a800206e86ea004402b00980224838c3a014802a46d404300d805500ecc6237f402700080260188006056896200d83a602b846d009c03a013802600180ee006800200d8966010404f009800600e9fda048808a259802600180360008cf2021804e24180c9022c03613b800206e403b0019fba00e408700d896605f403b0018036000803a11b402700d80c2000803673689c600180360188b8a008803611b80260018fce68880832e38b9e047407f01f9412166841a505407f50795a500fc9ee1d48a3e00f8a85017d7023f3405b00d8cf1013dd9a3108e6e74c404303d8cf9004c0fe004403f1d48ef636282e1009c036259800277d400f0088fcd000c00604a80220008086009806200181520518e6e04e80c62bb800e01b80aa2e98fc600f861e0df9c123c980ee045801600682b2010885200b943a20095620929761010c28e6fc8156329403f001800e00080c6021813a3f3815201b8fc62e9830e39b808201886f200f807e0da85be1c18041003c002021800605180c604e8e6e0548082009806200386ea2e9805a0c3836a79787463f38043038807e16f80420898c82013817650a404301f92c604381c20388cde041805e0108aea17a810101fcb9a01f94e5010c5be50a94ee4d894b201085d202289f501fcb9a0f49541017c10e041817203380bd016cfce00fc05e00f400f0018fce0218002031813a0548082018800e017805a0d8814e01f955212594c101fc07e129954901fcb8e3f3405f01783d254e8b92550405f5398b92537405b00180620038fce021813a00fd5022e39509003c00605180021c0803d000c0860208026018800602d86ee1ba813602780d200084ee3f38b8e01f837212984b252b4003001808602d80261ba813666980022df960d000c006018808200980b61bb808604d809e1ba80d234280a61b08fce2f7807e0358002003853a017400f001807e00380a25f880b9003c6720a3914d000c006263805a00380b2000867102cc0a25f880b1034c12653583de525405f3428d5e3d18e2e129805e16740b701880260208e5214440872838a26020802601880063948b22144807e1ba813e3f38b8e034809d020c08200189660448af20018a1e) (ReplayFast.packedGroup 3 0x4b8ba60038cba031807a0c384ee0d8801e0199d96006802a00486ea31e808a00e83ea503849a512403b513968e595803e4e2401b031800601e800e32e8066765801a13b8046046810a01387321ba805d007c00601e8072007801a003805601185f6179805a01f803a64f4057003800601d801201582b275e852d00dc036020408b00d946d021c03605e407700d807501fc036025406f00d808d01ac03601b406700d9da1015c036057405300d8b89013c0365f3404b00d8ed9010c03611b402b00d85fd005c00200d97fe00381a600d800e32e80062e9801618180fa66d896a))) (q (ReplayFast.packedGroup 2 0x7ee804a01084ee3f3801a0329a2200d80522ae802e214806d006c90e4a5802e01b401700880065838012018800201240130188026007801a005800600380c67c0896a05084ee00c8011007c01a0058006003801e13b806a25a801201183a5007c0060598162021401b0058006547809a) (ReplayFast.packedGroup 1 0x28fba009800e6ab80da005800e6b180120018002))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z622:=zu 12 0 [13,14,44] (by decide)
  have Z625:=zu 12 0 [13,8,44] (by decide)
  have Z627:=zu 12 0 [13,4,44] (by decide)
  have Z628:=zu 12 0 [13,28,44] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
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
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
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
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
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
  have Z1595:=zl 30 0 [31,28,26,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1892:=zu 36 0 [37,38,44] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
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
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  intro h8 h16 h26 h64 h72 h78 h87 h90 h92 h102 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have u17 := (R (R (R (R (zp true [7,25] [16] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90)
  have u81 := (R (R (R (R (zp true [7,25] [16] 1 0 (by decide)) u8 8) u26 26) u72 72) u90 90)
  have u33 := (R (R (R (R (zp true [7,25] [32] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90)
  have u97 := (R (R (R (R (zp true [7,25] [32] 0 1 (by decide)) u8 8) u26 26) u72 72) u90 90)
  have u14 := (R (R (R (R (R (zp true [7,13,25] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u78 78) u90 90)
  have u23 := (R (R (R (R (R (zp true [7,22,25] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u87 87) u90 90)
  have u38 := (R (R (R (R (R (zp true [7,25,37] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90) u102 102)
  have u46 := (R u45 (R u38 (R u14 (zu 45 0 [44,37,13] (by decide)) 14) 38) 45)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s24438 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u72 72),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1109,(zp false [3,39,53] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z2043,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z2043,Z2043⟩,bk49.2.2.2.1.1⟩,⟨⟨bk65.2.2.1.2.1.2,(R (R (zp true [19,25,31] [] 0 0 (by decide)) u26 26) u90 90),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R (R Z1252 u72 72) u87 87),(zp false [5,23,51] [] 0 0 (by decide)),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨bk107.2.1.2.2.2.1,(zp false [24,29,51] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(R (R u126 (zl 61 1 [63,57,53,45,29] (by decide)) 126) u128 128)⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [25,47,55] [] 0 0 (by decide)) u26 26) u90 90),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1514,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z1514,Z1514⟩,bk49.1.2.2.2.2.2,(zb 22 3 (by decide))⟩,⟨⟨(R (R Z985 u81 81) u87 87),(zp false [20,23] [40] 1 0 (by decide)),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1731,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),Z1731,Z1731⟩,bk113.2.1.2.2.2.2,(zb 53 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (R (zp true [11,14,25] [] 0 0 (by decide)) u26 26) u90 90),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1133,(zp false [5,9,54] [] 0 0 (by decide)),Z1133,Z1133⟩,⟨Z2092,(zp false [20,23,53] [] 0 0 (by decide)),Z2092,Z2092⟩,(R (zl 57 1 [56,59,49,41,25] (by decide)) u90 90)⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(zp true [19,41,59] [] 0 0 (by decide)),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1362,(zp false [5,29,54] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(R u64 (zu 63 0 [62,55,31] (by decide)) 64)⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u46 46),(zp true [28,31,62] [] 0 0 (by decide)),(R (R (R u14 Z694 14) u16 16) u46 46),(R (R (R u14 Z694 14) u16 16) u46 46)⟩,⟨(R u23 Z1577 23),(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),(R u23 Z1577 23),(R u23 Z1577 23)⟩,bk49.2.1.1.1.2.1,(zb 28 2 (by decide))⟩,⟨⟨Z1002,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),Z1002,Z1002⟩,⟨(R Z1833 u97 97),(zp false [17,20,29] [] 0 0 (by decide)),(R Z1833 u97 97),(R Z1833 u97 97)⟩,(zu 54 0 [52,62,38] (by decide)),(zb 62 1 (by decide))⟩⟩,⟨⟨⟨Z88,(R (R (zp true [11,25,55] [] 0 0 (by decide)) u26 26) u90 90),Z88,Z88⟩,⟨(R u23 Z1152 23),(zp false [5,17,20] [] 0 0 (by decide)),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2203,(zp false [20,29,51] [] 0 0 (by decide)),Z2203,Z2203⟩,(R u64 (zu 59 0 [57,63,27] (by decide)) 64)⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [21,26,59] [] 0 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1420,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),Z1420,Z1420⟩,(R u109 bk107.2.2.1.1.2.2 109),(zb 3 0 (by decide))⟩,⟨⟨Z776,(zp true [31,55,62] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1595,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),Z1595,Z1595⟩,(zl 51 0 [50,49,55,35,19] (by decide)),(zb 37 1 (by decide))⟩,⟨⟨Z1031,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z1031,Z1031⟩,⟨Z1880,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z1880,Z1880⟩,(zu 55 0 [54,53,51] (by decide)),(R (R (zp true [7,14,62] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (zp true [14,25,28] [] 0 0 (by decide)) u26 26) u90 90),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1201,(zp false [5,18,54] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨bk107.2.1.1.2.1.2,(zp false [23,29,51] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,bk109.2.2.2.2.2.1⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [25,28,62] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1487,(R (zp false [6,27,51] [] 0 0 (by decide)) u92 92),Z1487,Z1487⟩,(R u49 (R (R (zl 48 0 [49,50,52,56,32,16] (by decide)) u17 17) u33 33) 49),(zb 14 0 (by decide))⟩,⟨⟨Z921,(zp false [5,20] [46] 0 1 (by decide)),Z921,Z921⟩,⟨Z1625,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),Z1625,Z1625⟩,(zl 51 1 [50,49,55,59,19] (by decide)),(zb 44 5 (by decide))⟩,⟨⟨(R Z1093 u81 81),(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u38 Z1956 38),(zp false [18,20,24] [] 0 0 (by decide)),(R u38 Z1956 38),(R u38 Z1956 38)⟩,(zu 55 1 [54,53,51] (by decide)),(R (R (R (R (zp true [7,25,38] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (zp true [7,35,38] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1113,(zp false [5,6,18] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z2048,(zp false [18,29,51] [] 0 0 (by decide)),Z2048,Z2048⟩,bk113.2.2.2.2.1.2⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [19,25,59] [] 0 0 (by decide)) u26 26) u90 90),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R (R Z1276 u17 17) u26 26),(zp false [5,24,29] [] 0 0 (by decide)),(R (R Z1276 u17 17) u26 26),(R (R Z1276 u17 17) u26 26)⟩,⟨bk107.2.1.1.2.2.1,(zp false [24,30,51] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zu 62 1 [60,58,30] (by decide))⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R (R (zp true [25,55,62] [] 0 0 (by decide)) u26 26) u90 90),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1519,(zp false [9,20,29] [] 0 0 (by decide)),Z1519,Z1519⟩,bk113.1.2.2.1.2.1,(zb 23 3 (by decide))⟩,⟨⟨Z990,(zp false [20,29] [40] 1 0 (by decide)),Z990,Z990⟩,⟨Z1771,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),Z1771,Z1771⟩,(R u38 (zu 53 0 [55,37,21] (by decide)) 38),(zb 55 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (R (zp true [11,19,25] [] 0 0 (by decide)) u26 26) u90 90),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1138,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z1138,Z1138⟩,⟨(R (R Z2101 u72 72) u102 102),(zp false [20,24,30] [] 0 0 (by decide)),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z341,(zp true [19,55,59] [] 0 0 (by decide)),Z341,Z341⟩,⟨Z1385,(zp false [5,30,54] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk109.1.2.1.2.1,(zp false [29,30,54] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩,⟨⟨(R Z746 u16 16),(zp true [28,47,62] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u23 Z1581 23),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R u23 Z1581 23),(R u23 Z1581 23)⟩,bk113.2.1.2.1.2.1,(zb 29 3 (by decide))⟩,⟨⟨Z1006,(zp false [29,54] [46] 0 1 (by decide)),Z1006,Z1006⟩,⟨Z1853,(zp false [17,20,54] [] 0 0 (by decide)),Z1853,Z1853⟩,(zu 54 1 [55,52,38] (by decide)),(R (R (zp true [7,11,19] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zp true [11,28,35] [] 0 0 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R u23 Z1158 23),(zp false [5,17,29] [] 0 0 (by decide)),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u43 Z2225 43),(zp false [20,30,51] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) u128 128)⟩,⟨⟨Z500,(R (R (zp true [25,26,28] [] 0 0 (by decide)) u26 26) u90 90),Z500,Z500⟩,⟨Z1430,(zp false [6,18,53] [] 0 0 (by decide)),Z1430,Z1430⟩,(R (R (zl 47 0 [46,45,43,39,15] (by decide)) u16 16) u46 46),(zb 6 0 (by decide))⟩,⟨⟨Z822,(zp true [47,55,59] [] 0 0 (by decide)),Z822,Z822⟩,⟨Z1604,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z1604,Z1604⟩,(zu 51 1 [50,55,59] (by decide)),(zb 38 3 (by decide))⟩,⟨⟨Z1038,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z1038,Z1038⟩,⟨Z1885,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z1885,Z1885⟩,(zu 55 0 [54,51,23] (by decide)),(R (R (zp true [7,19,35] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,(R (R (zp true [14,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z175,Z175⟩,⟨(R u23 Z1206 23),(zp false [5,20,29] [] 0 0 (by decide)),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨bk43.2.1.2.1.2.1,(zp false [23,30,51] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R u126 (zu 61 1 [60,57,53] (by decide)) 126)⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [25,31,55] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1494,(zp false [6,29,51] [] 0 0 (by decide)),Z1494,Z1494⟩,bk113.1.1.2.1.2.2,(zb 14 5 (by decide))⟩,⟨⟨(R Z932 u81 81),(zp false [5,29] [40] 0 0 (by decide)),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1636,(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),Z1636,Z1636⟩,(zl 51 1 [49,55,59,35,19] (by decide)),(zb 47 2 (by decide))⟩,⟨⟨Z1097,(zp false [3,24,39] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨(R (R u38 Z1967 38) u46 46),(zp false [18,23,29] [] 0 0 (by decide)),(R (R u38 Z1967 38) u46 46),(R (R u38 Z1967 38) u46 46)⟩,(zu 55 1 [54,51,23] (by decide)),(R (R (R (R (zp true [7,25,59] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (R (zp true [7,35,62] [] 0 0 (by decide)) u8 8) u72 72),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1124,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),Z1124,Z1124⟩,⟨(R u38 Z2052 38),(zp false [18,33,51] [] 0 0 (by decide)),(R u38 Z2052 38),(R u38 Z2052 38)⟩,(R (R (zl 57 0 [56,59,61,49,25] (by decide)) u26 26) u62 62)⟩,⟨⟨bk65.2.2.1.1.1,(zp true [19,31,38] [] 0 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1293,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),Z1293,Z1293⟩,⟨bk45.2.1.1.2.2.2,(zp false [24,53,57] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩,⟨⟨bk109.1.1.1.2.1,(zp true [26,28,47] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R (R Z1541 u26 26) u62 62),(R (zp false [9,27,33] [] 0 0 (by decide)) u92 92),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,bk113.1.2.2.2.1,(zb 26 2 (by decide))⟩,⟨⟨Z994,(zp false [20,39] [40] 1 0 (by decide)),Z994,Z994⟩,⟨(R Z1781 u97 97),(zp false [17,18,24] [] 0 0 (by decide)),(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R u126 (zu 53 1 [55,49,61] (by decide)) 126),(zb 57 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (R (zp true [11,21,25] [] 0 0 (by decide)) u26 26) u90 90),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1143,(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),Z1143,Z1143⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [20,24,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk107.2.2.2.1.2.1⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R (zp true [21,25,28] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1404,(zp false [5,39,54] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨bk109.2.2.1.1.1,(zp false [29,33,54] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 0 0 (by decide))⟩,⟨⟨Z753,(zp true [31,35,55] [] 0 0 (by decide)),Z753,Z753⟩,⟨Z1585,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),Z1585,Z1585⟩,bk113.2.1.1.1.2.2,(zb 31 1 (by decide))⟩,⟨⟨Z1016,(zp false [3,5,23] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨Z1866,(zp false [17,23,51] [] 0 0 (by decide)),Z1866,Z1866⟩,(zu 54 1 [52,62,38] (by decide)),(R (R (zp true [7,14,19] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [11,55,62] [] 0 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u23 Z1162 23),(zp false [5,17,53] [] 0 0 (by decide)),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨bk107.2.1.1.1.1,(zp false [23,24,29] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R (zp true [25,26,59] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R Z1437 u26 26),(zp false [6,23,29] [] 0 0 (by decide)),(R Z1437 u26 26),(R Z1437 u26 26)⟩,(R (zl 47 1 [46,45,43,39,63] (by decide)) u128 128),(zb 11 3 (by decide))⟩,⟨⟨(R (R Z827 u72 72) u78 78),(zp false [3,20] [40] 1 0 (by decide)),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1611,(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),Z1611,Z1611⟩,(zu 51 1 [49,55,59] (by decide)),(zb 41 3 (by decide))⟩,⟨⟨Z1042,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z1042,Z1042⟩,⟨Z1889,(zp false [17,29,51] [] 0 0 (by decide)),Z1889,Z1889⟩,(zu 55 0 [53,51,39] (by decide)),(R (R (zp true [7,19,62] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(zp true [14,28,62] [] 0 0 (by decide)),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1238,(zp false [5,20,53] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨bk43.2.1.2.2.2.2,(zp false [23,53,54] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(R u126 (zu 61 1 [57,53,29] (by decide)) 126)⟩,⟨⟨(R Z588 u16 16),(R (R (zp true [25,35,59] [] 0 0 (by decide)) u26 26) u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1500,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z1500,Z1500⟩,(m.sepC 49 (by decide)),(zb 17 3 (by decide))⟩,⟨⟨(R u23 Z941 23),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1653,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),Z1653,Z1653⟩,bk49.2.2.1.2.2.1,(zb 48 4 (by decide))⟩,⟨⟨Z1101,(zp false [3,29,33] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z2020,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z2020,Z2020⟩,(zu 55 1 [53,39,23] (by decide)),(R (R (zp true [7,26,35] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u8 8) u72 72),Z35,Z35⟩,⟨Z1128,(zp false [5,9,29] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨(R u38 Z2063 38),(zp false [20,23,29] [] 0 0 (by decide)),(R u38 Z2063 38),(R u38 Z2063 38)⟩,(R u126 (zu 57 1 [56,61,41] (by decide)) 126)⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(zp true [19,31,62] [] 0 0 (by decide)),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R (R Z1305 u81 81) u90 90),(zp false [5,29,33] [] 0 0 (by decide)),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨bk109.1.2.2.2.1,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R u64 (zu 63 0 [62,59,55] (by decide)) 64)⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [26,35,62] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R (R Z1566 u78 78) u90 90),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,bk113.1.2.1.2.1,(zb 27 3 (by decide))⟩,⟨⟨Z998,(zp false [20,57] [40] 1 0 (by decide)),Z998,Z998⟩,⟨bk107.1.1.2.1.2.2,(zp false [17,18,51] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,(R (zl 53 1 [52,55,49,37,21] (by decide)) u102 102),(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (R (zp true [11,25,35] [] 0 0 (by decide)) u26 26) u90 90),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1147,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z1147,Z1147⟩,⟨(R Z2177 u46 46),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),(R Z2177 u46 46),(R Z2177 u46 46)⟩,bk107.2.2.2.2.2.1⟩,⟨⟨bk1.2.2.2.2.1.1,(R (R (zp true [21,25,59] [] 0 0 (by decide)) u26 26) u90 90),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨(R Z1410 u92 92),(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [29,51,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 0 4 (by decide))⟩,⟨⟨Z772,(zp true [31,47,55] [] 0 0 (by decide)),Z772,Z772⟩,⟨(R u23 Z1589 23),(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(m.sepC 51 (by decide)),(zb 33 4 (by decide))⟩,⟨⟨Z1022,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z1022,Z1022⟩,⟨Z1875,(zp false [17,24,29] [] 0 0 (by decide)),Z1875,Z1875⟩,(R (zl 54 1 [55,52,62,38,22] (by decide)) u87 87),(R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [14,19,62] [] 0 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u23 Z1166 23),(zp false [5,18,23] [] 0 0 (by decide)),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨bk107.1.2.2.1.1,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R u126 bk109.2.2.2.1.2.1 126)⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [25,28,41] [] 0 0 (by decide)) u26 26) u90 90),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1467,(zp false [6,24,30] [] 0 0 (by decide)),Z1467,Z1467⟩,bk49.1.1.1.1.2.2,(zb 13 2 (by decide))⟩,⟨⟨(R (R Z905 u17 17) u26 26),(zp false [3,39] [46] 0 1 (by decide)),(R (R Z905 u17 17) u26 26),(R (R Z905 u17 17) u26 26)⟩,⟨(R Z1620 u87 87),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),(R Z1620 u87 87),(R Z1620 u87 87)⟩,(zu 51 1 [55,59,19] (by decide)),(zb 42 5 (by decide))⟩,⟨⟨Z1077,(zp false [3,18,39] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨bk109.1.1.2.2.2.1,(zp false [17,39,53] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(R u64 (zu 55 0 [51,63,39] (by decide)) 64),(R (R (R (R (zp true [7,25,26] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨(R Z192 u72 72),(zp true [14,47,62] [] 0 0 (by decide)),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1248 u72 72) u87 87),(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(R (R u126 (zl 61 1 [60,63,57,53,29] (by decide)) 126) u128 128)⟩,⟨⟨Z602,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u26 26) u90 90),Z602,Z602⟩,⟨Z1507,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z1507,Z1507⟩,bk49.1.2.1.2.1,(zb 18 1 (by decide))⟩,⟨⟨Z971,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z971,Z971⟩,⟨(R (R Z1673 u92 92) u128 128),(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,bk113.2.2.1.1.1,(zb 51 3 (by decide))⟩,⟨⟨Z1105,(zp false [3,29,54] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z2029,(zp false [18,24,51] [] 0 0 (by decide)),Z2029,Z2029⟩,(zl 55 1 [54,53,51,39,23] (by decide)),(R (R (zp true [7,28,47] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u8 8) u72 72),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1110,(zp false [3,39,54] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z2044,(zp false [18,29,30] [] 0 0 (by decide)),Z2044,Z2044⟩,bk113.2.2.2.1.2.2⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (zp true [19,25,41] [] 0 0 (by decide)) u26 26) u90 90),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R Z1253 u72 72),(zp false [5,23,53] [] 0 0 (by decide)),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨bk107.2.1.2.2.2.2,(zp false [24,29,53] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R Z616 u92 92),(R (R (zp true [25,47,59] [] 0 0 (by decide)) u26 26) u90 90),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1515,(zp false [9,18,29] [] 0 0 (by decide)),Z1515,Z1515⟩,bk49.1.2.2.2.2.1,(zb 23 0 (by decide))⟩,⟨⟨(R Z986 u81 81),(zp false [20,23] [46] 0 1 (by decide)),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u38 Z1742 38),(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),(R u38 Z1742 38),(R u38 Z1742 38)⟩,bk113.2.1.2.2.2.1,(zb 53 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zp true [11,14,47] [] 0 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1134,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z1134,Z1134⟩,⟨(R (R Z2097 u72 72) u102 102),(zp false [20,23,57] [] 0 0 (by decide)),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,(m.sepC 58 (by decide))⟩,⟨⟨Z300,(zp true [19,47,55] [] 0 0 (by decide)),Z300,Z300⟩,⟨Z1365,(zp false [5,29,57] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk109.1.2.1.2.2.2,(zp false [29,30,39] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u46 46),(zp true [28,35,62] [] 0 0 (by decide)),(R (R (R u14 Z695 14) u16 16) u46 46),(R (R (R u14 Z695 14) u16 16) u46 46)⟩,⟨Z1578,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),Z1578,Z1578⟩,bk49.2.1.1.1.1,(zb 28 4 (by decide))⟩,⟨⟨Z1003,(zp false [29,53] [40] 1 0 (by decide)),Z1003,Z1003⟩,⟨Z1837,(zp false [17,20,39] [] 0 0 (by decide)),Z1837,Z1837⟩,(R u23 (zu 54 0 [62,38,22] (by decide)) 23),(zb 63 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (R (zp true [11,25,59] [] 0 0 (by decide)) u26 26) u90 90),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u23 Z1153 23),(zp false [5,17,23] [] 0 0 (by decide)),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2204,(zp false [20,29,53] [] 0 0 (by decide)),Z2204,Z2204⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨Z455,(zp true [21,26,62] [] 0 0 (by decide)),Z455,Z455⟩,⟨Z1421,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Z1421,Z1421⟩,(R u109 bk107.2.2.1.2.1.1 109),(zb 3 2 (by decide))⟩,⟨⟨Z809,(zp true [31,59,62] [] 0 0 (by decide)),Z809,Z809⟩,⟨Z1599,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z1599,Z1599⟩,(zl 51 0 [50,49,59,35,19] (by decide)),(zb 37 3 (by decide))⟩,⟨⟨Z1034,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),Z1034,Z1034⟩,⟨Z1881,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z1881,Z1881⟩,(R u64 (zu 55 0 [54,53,63] (by decide)) 64),(R (R (R (R (zp true [7,19,25] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨Z165,(R (R (zp true [14,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z165,Z165⟩,⟨(R u23 Z1202 23),(zp false [5,20,23] [] 0 0 (by decide)),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u107 Z2241 107),(zp false [23,29,53] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,bk109.2.2.2.2.1⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [25,31,35] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1488,(zp false [6,29,30] [] 0 0 (by decide)),Z1488,Z1488⟩,bk113.1.1.1.2.1,(zb 14 1 (by decide))⟩,⟨⟨Z922,(zp false [5,23] [40] 1 0 (by decide)),Z922,Z922⟩,⟨(R u64 Z1629 64),(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),(R u64 Z1629 64),(R u64 Z1629 64)⟩,(zl 51 1 [50,49,55,35,19] (by decide)),(m.conC 4 (by decide))⟩,⟨⟨(R (R Z1094 u81 81) u87 87),(zp false [3,23,29] [] 0 0 (by decide)),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨(R u38 Z1959 38),(zp false [18,20,29] [] 0 0 (by decide)),(R u38 Z1959 38),(R u38 Z1959 38)⟩,(zu 55 1 [54,53,39] (by decide)),(R (R (R (R (zp true [7,25,41] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (R (zp true [7,35,47] [] 0 0 (by decide)) u8 8) u72 72),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1114,(zp false [5,6,23] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z2049,(zp false [18,29,53] [] 0 0 (by decide)),Z2049,Z2049⟩,bk113.2.2.2.2.2.2⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [19,25,62] [] 0 0 (by decide)) u26 26) u90 90),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R (R Z1278 u17 17) u26 26),(zp false [5,24,39] [] 0 0 (by decide)),(R (R Z1278 u17 17) u26 26),(R (R Z1278 u17 17) u26 26)⟩,⟨bk107.2.2.1.1.1,(zp false [24,30,53] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R (zp true [25,59,62] [] 0 0 (by decide)) u26 26) u90 90),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u14 Z1522 14),(zp false [9,23,29] [] 0 0 (by decide)),(R u14 Z1522 14),(R u14 Z1522 14)⟩,bk113.1.2.1.2.2.2,(zb 24 0 (by decide))⟩,⟨⟨Z991,(zp false [20,29] [46] 0 1 (by decide)),Z991,Z991⟩,⟨(R (R Z1778 u97 97) u102 102),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),(R (R Z1778 u97 97) u102 102),(R (R Z1778 u97 97) u102 102)⟩,(R (zl 53 0 [52,55,49,61,21] (by decide)) u62 62),(m.conC 9 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zp true [11,19,35] [] 0 0 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1139,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),Z1139,Z1139⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [20,24,39] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,bk107.2.2.2.2.1.1⟩,⟨⟨(R (R Z347 u72 72) u87 87),(zp true [19,55,62] [] 0 0 (by decide)),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1397,(zp false [5,33,53] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk109.1.2.1.1.2,(zp false [29,33,39] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(R u64 (zu 63 0 [55,47,31] (by decide)) 64)⟩,⟨⟨(R Z747 u16 16),(zp true [28,55,59] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1582,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z1582,Z1582⟩,bk113.2.1.2.1.1,(zb 30 0 (by decide))⟩,⟨⟨Z1007,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z1007,Z1007⟩,⟨Z1856,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),Z1856,Z1856⟩,(zu 54 1 [55,50,62] (by decide)),(R (R (R (R (zp true [7,11,25] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [11,28,38] [] 0 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u23 Z1159 23),(zp false [5,17,30] [] 0 0 (by decide)),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨bk107.1.2.2.2.2.1,(zp false [20,30,53] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R (zp true [25,26,31] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1432,(zp false [6,20,24] [] 0 0 (by decide)),Z1432,Z1432⟩,(zu 47 1 [45,43,39] (by decide)),(zb 11 0 (by decide))⟩,⟨⟨(R (R Z824 u72 72) u78 78),(zp true [47,55,62] [] 0 0 (by decide)),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1605,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z1605,Z1605⟩,(zu 51 1 [50,55,19] (by decide)),(zb 41 0 (by decide))⟩,⟨⟨(R Z1039 u92 92),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1886,(zp false [17,29,30] [] 0 0 (by decide)),Z1886,Z1886⟩,(R u64 (zu 55 0 [54,63,39] (by decide)) 64),(R (R (zp true [7,19,38] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,(zp true [14,26,62] [] 0 0 (by decide)),Z176,Z176⟩,⟨(R u23 Z1210 23),(zp false [5,20,30] [] 0 0 (by decide)),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨bk43.2.1.2.2.1.1,(zp false [23,30,53] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R u126 (zu 61 1 [60,57,29] (by decide)) 126)⟩,⟨⟨Z565,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u26 26) u90 90),Z565,Z565⟩,⟨Z1495,(zp false [6,29,53] [] 0 0 (by decide)),Z1495,Z1495⟩,bk113.1.1.2.2.1,(zb 17 0 (by decide))⟩,⟨⟨(R (R Z933 u81 81) u90 90),(zp false [5,29] [46] 0 1 (by decide)),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R u64 Z1638 64),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),(R u64 Z1638 64),(R u64 Z1638 64)⟩,(m.sepC 52 (by decide)),(zb 47 3 (by decide))⟩,⟨⟨Z1098,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),Z1098,Z1098⟩,⟨Z1996,(zp false [18,23,39] [] 0 0 (by decide)),Z1996,Z1996⟩,(zu 55 1 [54,39,23] (by decide)),(R (R (R (R (zp true [7,25,62] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (R (zp true [7,38,47] [] 0 0 (by decide)) u8 8) u72 72),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1125,(zp false [5,9,20] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z2054,(zp false [18,51,53] [] 0 0 (by decide)),Z2054,Z2054⟩,(R (zl 57 0 [56,59,49,41,25] (by decide)) u26 26)⟩,⟨⟨Z247,(zp true [19,31,47] [] 0 0 (by decide)),Z247,Z247⟩,⟨(R (R Z1301 u81 81) u90 90),(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨(R (R u45 Z2312 45) u46 46),(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩,⟨⟨bk109.1.1.1.1.2,(zp true [26,28,62] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u126 Z1549 126),(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),(R u126 Z1549 126),(R u126 Z1549 126)⟩,bk113.1.2.2.1.2.2,(zb 27 0 (by decide))⟩,⟨⟨Z995,(zp false [20,51] [40] 1 0 (by decide)),Z995,Z995⟩,⟨(R (R Z1782 u97 97) u102 102),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),(R (R Z1782 u97 97) u102 102),(R (R Z1782 u97 97) u102 102)⟩,(zu 53 1 [55,49,21] (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (R (zp true [11,25,26] [] 0 0 (by decide)) u26 26) u90 90),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1144,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z1144,Z1144⟩,⟨Z2155,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),Z2155,Z2155⟩,bk107.2.2.2.1.1⟩,⟨⟨(R Z352 u87 87),(R (R (zp true [21,25,31] [] 0 0 (by decide)) u26 26) u90 90),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1407 u92 92),(zp false [5,51,53] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u126 bk109.2.2.1.1.2 126),(zp false [29,39,51] [] 0 0 (by decide)),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,(m.conC 0 (by decide))⟩,⟨⟨Z758,(zp true [31,35,59] [] 0 0 (by decide)),Z758,Z758⟩,⟨(R u23 Z1586 23),(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),(R u23 Z1586 23),(R u23 Z1586 23)⟩,bk113.2.1.1.2.2.2,(m.conC 11 (by decide))⟩,⟨⟨Z1018,(zp false [3,5,29] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1869,(zp false [17,23,53] [] 0 0 (by decide)),Z1869,Z1869⟩,(zu 54 1 [50,62,38] (by decide)),(R (R (R (R (zp true [7,14,25] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (R (zp true [14,19,25] [] 0 0 (by decide)) u26 26) u90 90),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u23 Z1163 23),(zp false [5,17,54] [] 0 0 (by decide)),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [23,27,29] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,bk45.2.2.2.2.2.1⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R (zp true [25,26,62] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1438,(zp false [6,23,53] [] 0 0 (by decide)),Z1438,Z1438⟩,(R (zl 47 1 [46,45,43,63,15] (by decide)) u128 128),(zb 11 5 (by decide))⟩,⟨⟨(R (R Z829 u72 72) u78 78),(zp false [3,29] [40] 1 0 (by decide)),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1614,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),Z1614,Z1614⟩,(zu 51 1 [49,55,19] (by decide)),(zb 41 5 (by decide))⟩,⟨⟨(R u23 Z1044 23),(zp false [3,17,29] [] 0 0 (by decide)),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1890,(zp false [17,29,53] [] 0 0 (by decide)),Z1890,Z1890⟩,(zu 55 0 [53,51,23] (by decide)),(R (R (R (R (zp true [7,21,25] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨(R Z189 u72 72),(zp true [14,35,55] [] 0 0 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1240,(zp false [5,20,54] [] 0 0 (by decide)),Z1240,Z1240⟩,⟨bk43.2.1.2.2.1.2,(zp false [23,53,57] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(R u126 (zu 61 1 [57,45,29] (by decide)) 126)⟩,⟨⟨(R Z591 u16 16),(R (R (zp true [25,35,62] [] 0 0 (by decide)) u26 26) u90 90),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1503,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z1503,Z1503⟩,bk49.1.2.1.2.2.2,(zb 17 4 (by decide))⟩,⟨⟨(R u23 Z954 23),(zp false [17,20] [40] 1 0 (by decide)),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1654,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),Z1654,Z1654⟩,bk113.2.2.1.2.1,(zb 51 0 (by decide))⟩,⟨⟨Z1102,(zp false [3,29,39] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z2025,(zp false [18,24,29] [] 0 0 (by decide)),Z2025,Z2025⟩,(zu 55 1 [51,39,23] (by decide)),(R (R (zp true [7,26,47] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.2,(R (R (zp true [7,55,59] [] 0 0 (by decide)) u8 8) u72 72),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1129,(zp false [5,9,30] [] 0 0 (by decide)),Z1129,Z1129⟩,⟨Z2080,(zp false [20,23,30] [] 0 0 (by decide)),Z2080,Z2080⟩,(R u126 (zu 57 1 [59,61,49] (by decide)) 126)⟩,⟨⟨(R (R Z296 u72 72) u102 102),(zp true [19,35,47] [] 0 0 (by decide)),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1306 u81 81),(zp false [5,29,39] [] 0 0 (by decide)),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨bk109.2.1.1.1.1,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩,⟨⟨(R Z665 u78 78),(zp true [26,47,62] [] 0 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1572,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z1572,Z1572⟩,(m.sepC 50 (by decide)),(zb 27 5 (by decide))⟩,⟨⟨Z999,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),Z999,Z999⟩,⟨bk107.1.1.2.2.1.2,(zp false [17,20,23] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,(m.sepC 54 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (R (zp true [11,25,38] [] 0 0 (by decide)) u26 26) u90 90),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u23 Z1149 23),(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R Z2178 u46 46),(zp false [20,29,30] [] 0 0 (by decide)),(R Z2178 u46 46),(R Z2178 u46 46)⟩,bk107.2.2.1.2.2.1⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [21,25,62] [] 0 0 (by decide)) u26 26) u90 90),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1411 u92 92),(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [29,51,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 0 5 (by decide))⟩,⟨⟨Z773,(zp true [31,47,59] [] 0 0 (by decide)),Z773,Z773⟩,⟨(R u23 Z1590 23),(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),(R u23 Z1590 23),(R u23 Z1590 23)⟩,(zu 51 0 [55,59,19] (by decide)),(zb 33 5 (by decide))⟩,⟨⟨Z1025,(zp false [3,6,29] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1876,(zp false [17,24,30] [] 0 0 (by decide)),Z1876,Z1876⟩,(R (zl 54 1 [55,50,62,38,22] (by decide)) u87 87),(R (R (zp true [7,14,35] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R (zp true [14,21,25] [] 0 0 (by decide)) u26 26) u90 90),Z141,Z141⟩,⟨(R u23 Z1167 23),(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨bk107.2.1.1.2.1.1,(zp false [23,29,30] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(R u126 bk109.2.2.2.1.1 126)⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1468,(zp false [6,24,51] [] 0 0 (by decide)),Z1468,Z1468⟩,bk49.1.1.1.2.2.1,(zb 13 3 (by decide))⟩,⟨⟨(R Z906 u17 17),(zp false [5,9] [40] 1 0 (by decide)),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R Z1622 u87 87),(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),(R Z1622 u87 87),(R Z1622 u87 87)⟩,(zu 51 1 [55,35,19] (by decide)),(zb 44 0 (by decide))⟩,⟨⟨(R (R Z1089 u81 81) u87 87),(zp false [3,20,23] [] 0 0 (by decide)),(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨(R (R Z1939 u97 97) u102 102),(zp false [17,51,53] [] 0 0 (by decide)),(R (R Z1939 u97 97) u102 102),(R (R Z1939 u97 97) u102 102)⟩,(R u64 (zu 55 0 [51,63,23] (by decide)) 64),(R (R (R (R (zp true [7,25,28] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R (zp true [19,21,25] [] 0 0 (by decide)) u26 26) u90 90),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1249 u87 87),(zp false [5,23,29] [] 0 0 (by decide)),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨bk107.2.1.2.1.2.1,(zp false [24,29,30] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R (R u126 (zl 61 1 [60,63,57,45,29] (by decide)) 126) u128 128)⟩,⟨⟨Z609,(R (R (zp true [25,41,55] [] 0 0 (by decide)) u26 26) u90 90),Z609,Z609⟩,⟨Z1509,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z1509,Z1509⟩,bk49.1.2.2.2.1,(zb 18 4 (by decide))⟩,⟨⟨Z982,(zp false [17,29] [46] 0 1 (by decide)),Z982,Z982⟩,⟨(R (R Z1674 u92 92) u128 128),(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,bk113.2.2.2.1.1,(zb 51 4 (by decide))⟩,⟨⟨Z1106,(zp false [3,30,39] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z2032,(zp false [18,24,53] [] 0 0 (by decide)),Z2032,Z2032⟩,(R (zl 55 1 [54,53,63,39,23] (by decide)) u128 128),(R (R (zp true [7,28,55] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u8 8) u72 72),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1111,(zp false [3,39,57] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z2046,(zp false [18,29,33] [] 0 0 (by decide)),Z2046,Z2046⟩,bk113.2.2.2.1.2.1⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (zp true [19,25,47] [] 0 0 (by decide)) u26 26) u90 90),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1254,(zp false [5,23,54] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨bk107.2.1.2.2.1.2,(zp false [24,29,54] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩,⟨⟨(R Z617 u92 92),(R (R (zp true [25,47,62] [] 0 0 (by decide)) u26 26) u90 90),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1516,(zp false [9,20,23] [] 0 0 (by decide)),Z1516,Z1516⟩,bk49.1.2.1.1.2.2,(zb 23 1 (by decide))⟩,⟨⟨(R (R Z988 u81 81) u87 87),(zp false [20,24] [40] 1 0 (by decide)),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R u38 Z1749 38),(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),(R u38 Z1749 38),(R u38 Z1749 38)⟩,(zl 52 1 [53,54,60,36,20] (by decide)),(zb 54 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zp true [11,14,55] [] 0 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1135,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),Z1135,Z1135⟩,⟨(R (R Z2098 u72 72) u102 102),(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,bk43.2.2.2.2.1.2⟩,⟨⟨(R u23 Z320 23),(zp true [19,47,59] [] 0 0 (by decide)),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1371,(zp false [5,30,51] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk109.1.2.2.1.1,(zp false [29,30,51] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(R u64 (zu 63 0 [59,55,47] (by decide)) 64)⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u46 46),(zp true [28,47,55] [] 0 0 (by decide)),(R (R (R u14 Z697 14) u16 16) u46 46),(R (R (R u14 Z697 14) u16 16) u46 46)⟩,⟨Z1579,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z1579,Z1579⟩,bk113.2.1.2.1.2.2,(zb 28 5 (by decide))⟩,⟨⟨Z1004,(zp false [29,53] [46] 0 1 (by decide)),Z1004,Z1004⟩,⟨Z1849,(zp false [17,20,51] [] 0 0 (by decide)),Z1849,Z1849⟩,(zl 54 0 [55,52,50,62,38] (by decide)),(zb 63 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (R (zp true [11,25,62] [] 0 0 (by decide)) u26 26) u90 90),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u23 Z1154 23),(zp false [5,17,24] [] 0 0 (by decide)),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2206,(zp false [20,29,54] [] 0 0 (by decide)),Z2206,Z2206⟩,(R u64 (zu 59 0 [63,51,27] (by decide)) 64)⟩,⟨⟨Z459,(zp true [21,28,59] [] 0 0 (by decide)),Z459,Z459⟩,⟨Z1422,(zp false [6,17,29] [] 0 0 (by decide)),Z1422,Z1422⟩,(R u109 bk107.2.2.1.1.2.1 109),(zb 3 4 (by decide))⟩,⟨⟨Z810,(zp true [35,41,55] [] 0 0 (by decide)),Z810,Z810⟩,⟨Z1601,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),Z1601,Z1601⟩,(zl 51 0 [50,55,59,35,19] (by decide)),(zb 38 0 (by decide))⟩,⟨⟨(R Z1036 u92 92),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1882,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Z1882,Z1882⟩,(zu 55 0 [54,53,23] (by decide)),(R (R (zp true [7,19,28] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R (zp true [14,25,55] [] 0 0 (by decide)) u26 26) u90 90),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u23 Z1203 23),(zp false [5,20,24] [] 0 0 (by decide)),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2242,(zp false [23,29,54] [] 0 0 (by decide)),Z2242,Z2242⟩,bk109.2.2.1.2.2.1⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1490,(zp false [6,29,33] [] 0 0 (by decide)),Z1490,Z1490⟩,bk113.1.1.1.2.2.1,(zb 14 2 (by decide))⟩,⟨⟨(R (R Z930 u81 81) u90 90),(zp false [5,23] [46] 0 1 (by decide)),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R u64 Z1632 64),(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),(R u64 Z1632 64),(R u64 Z1632 64)⟩,(zl 51 1 [50,49,59,35,19] (by decide)),(zb 47 0 (by decide))⟩,⟨⟨Z1095,(zp false [3,23,39] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨(R u38 Z1962 38),(zp false [18,20,30] [] 0 0 (by decide)),(R u38 Z1962 38),(R u38 Z1962 38)⟩,(zu 55 1 [54,53,23] (by decide)),(R (R (R (R (zp true [7,25,47] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (R (zp true [7,35,55] [] 0 0 (by decide)) u8 8) u72 72),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1115,(zp false [5,6,29] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨(R u38 Z2050 38),(zp false [18,29,54] [] 0 0 (by decide)),(R u38 Z2050 38),(R u38 Z2050 38)⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨bk65.2.2.2.1.1,(zp true [19,26,62] [] 0 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R (R Z1279 u17 17) u26 26),(zp false [5,24,51] [] 0 0 (by decide)),(R (R Z1279 u17 17) u26 26),(R (R Z1279 u17 17) u26 26)⟩,⟨Z2294,(zp false [24,51,53] [] 0 0 (by decide)),Z2294,Z2294⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(zp true [26,28,35] [] 0 0 (by decide)),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u14 Z1527 14),(zp false [9,23,53] [] 0 0 (by decide)),(R u14 Z1527 14),(R u14 Z1527 14)⟩,bk113.1.2.1.2.2.1,(zb 24 2 (by decide))⟩,⟨⟨Z992,(zp false [20,30] [40] 1 0 (by decide)),Z992,Z992⟩,⟨(R (R Z1779 u97 97) u102 102),(zp false [17,18,20] [] 0 0 (by decide)),(R (R Z1779 u97 97) u102 102),(R (R Z1779 u97 97) u102 102)⟩,(R u126 (zu 53 1 [52,55,61] (by decide)) 126),(zb 57 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zp true [11,19,38] [] 0 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1140,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z1140,Z1140⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [20,24,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,bk107.2.2.2.2.1.2⟩,⟨⟨(R (R Z349 u72 72) u87 87),(zp true [19,59,62] [] 0 0 (by decide)),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1401,(zp false [5,39,51] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨bk109.2.1.2.1.1,(zp false [29,33,51] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(R u64 (R (zl 63 0 [62,61,59,55,31] (by decide)) u62 62) 64)⟩,⟨⟨(R Z748 u16 16),(zp true [28,55,62] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u23 Z1583 23),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R u23 Z1583 23),(R u23 Z1583 23)⟩,bk113.2.1.1.2.2.1,(m.conC 5 (by decide))⟩,⟨⟨Z1008,(zp false [3,5,17] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1858,(zp false [17,23,29] [] 0 0 (by decide)),Z1858,Z1858⟩,(zu 54 1 [55,50,38] (by decide)),(R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [11,35,47] [] 0 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u23 Z1160 23),(zp false [5,17,39] [] 0 0 (by decide)),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨bk107.1.2.2.2.2.2,(zp false [20,30,57] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [25,26,47] [] 0 0 (by decide)) u26 26) u90 90),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1434 u26 26),(zp false [6,20,29] [] 0 0 (by decide)),(R Z1434 u26 26),(R Z1434 u26 26)⟩,(zu 47 1 [45,39,15] (by decide)),(zb 11 1 (by decide))⟩,⟨⟨(R (R Z825 u72 72) u78 78),(zp true [47,59,62] [] 0 0 (by decide)),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1608,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),Z1608,Z1608⟩,(zu 51 1 [50,59,35] (by decide)),(zb 41 1 (by decide))⟩,⟨⟨(R Z1040 u92 92),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1887,(zp false [17,29,33] [] 0 0 (by decide)),Z1887,Z1887⟩,(R u64 (zu 55 0 [54,63,23] (by decide)) 64),(R (R (zp true [7,19,47] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,(zp true [14,28,55] [] 0 0 (by decide)),Z181,Z181⟩,⟨Z1219,(zp false [5,20,39] [] 0 0 (by decide)),Z1219,Z1219⟩,⟨bk43.2.1.2.1.1,(zp false [23,30,57] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R u126 (zu 61 1 [60,53,29] (by decide)) 126)⟩,⟨⟨Z579,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u26 26) u90 90),Z579,Z579⟩,⟨Z1497,(zp false [6,29,54] [] 0 0 (by decide)),Z1497,Z1497⟩,bk113.1.2.1.1.1,(zb 17 1 (by decide))⟩,⟨⟨(R (R Z934 u81 81) u90 90),(zp false [6,20] [40] 1 0 (by decide)),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R u64 Z1643 64),(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),(R u64 Z1643 64),(R u64 Z1643 64)⟩,bk49.2.2.1.1.2.2,(m.conC 10 (by decide))⟩,⟨⟨Z1099,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),Z1099,Z1099⟩,⟨Z2006,(zp false [18,23,51] [] 0 0 (by decide)),Z2006,Z2006⟩,(zu 55 1 [53,51,39] (by decide)),(R (R (zp true [7,26,28] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (R (zp true [7,38,55] [] 0 0 (by decide)) u8 8) u72 72),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1126,(zp false [5,9,23] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨(R u38 Z2060 38),(zp false [18,53,54] [] 0 0 (by decide)),(R u38 Z2060 38),(R u38 Z2060 38)⟩,(R (R (zl 57 0 [59,61,49,41,25] (by decide)) u26 26) u62 62)⟩,⟨⟨(R u38 (R u14 Z267 14) 38),(zp true [19,31,55] [] 0 0 (by decide)),(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨(R (R Z1302 u81 81) u90 90),(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩,⟨⟨bk109.1.1.1.1.1,(zp true [26,31,62] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u126 Z1554 126),(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),(R u126 Z1554 126),(R u126 Z1554 126)⟩,bk113.2.1.1.1.1,(zb 27 1 (by decide))⟩,⟨⟨Z996,(zp false [20,53] [40] 1 0 (by decide)),Z996,Z996⟩,⟨bk43.1.1.2.1.2.2,(zp false [17,18,29] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,(R u126 (zu 53 1 [55,61,21] (by decide)) 126),(m.conC 8 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (R (zp true [11,25,28] [] 0 0 (by decide)) u26 26) u90 90),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1145,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),Z1145,Z1145⟩,⟨Z2175,(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),Z2175,Z2175⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z406,(R (R (zp true [21,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z406,Z406⟩,⟨(R Z1408 u92 92),(zp false [5,53,54] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(zp false [29,39,53] [] 0 0 (by decide)),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,(m.conC 1 (by decide))⟩,⟨⟨Z764,(zp true [31,38,59] [] 0 0 (by decide)),Z764,Z764⟩,⟨(R u23 Z1587 23),(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),(R u23 Z1587 23),(R u23 Z1587 23)⟩,bk113.2.1.1.1.2.1,(zb 33 1 (by decide))⟩,⟨⟨Z1019,(zp false [3,5,30] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1870,(zp false [17,23,57] [] 0 0 (by decide)),Z1870,Z1870⟩,(R (zl 54 1 [55,52,50,62,22] (by decide)) u87 87),(R (R (zp true [7,14,26] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [14,19,26] [] 0 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u23 Z1164 23),(zp false [5,17,57] [] 0 0 (by decide)),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,bk45.2.2.2.2.1.2⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [25,28,35] [] 0 0 (by decide)) u26 26) u90 90),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R Z1439 u26 26),(R (zp false [6,24,27] [] 0 0 (by decide)) u92 92),(R Z1439 u26 26),(R Z1439 u26 26)⟩,(R (zl 47 1 [46,45,39,63,15] (by decide)) u128 128),(zb 13 0 (by decide))⟩,⟨⟨Z883,(zp false [3,29] [46] 0 1 (by decide)),Z883,Z883⟩,⟨Z1617,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),Z1617,Z1617⟩,(zu 51 1 [49,59,19] (by decide)),(zb 42 0 (by decide))⟩,⟨⟨(R Z1067 u17 17),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨(R u45 (R u38 Z1892 38) 45),(zp false [17,29,54] [] 0 0 (by decide)),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,(R u64 (zu 55 0 [53,63,39] (by decide)) 64),(R (R (zp true [7,21,26] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),(zp true [14,35,62] [] 0 0 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1242,(zp false [5,20,57] [] 0 0 (by decide)),Z1242,Z1242⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R u126 (zu 61 1 [53,45,29] (by decide)) 126)⟩,⟨⟨Z592,(R (R (zp true [25,38,47] [] 0 0 (by decide)) u26 26) u90 90),Z592,Z592⟩,⟨Z1504,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z1504,Z1504⟩,bk49.1.2.2.1.1,(zb 17 5 (by decide))⟩,⟨⟨(R Z960 u17 17),(zp false [17,20] [46] 0 1 (by decide)),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1659,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),Z1659,Z1659⟩,bk113.2.2.1.1.2.2,(zb 51 1 (by decide))⟩,⟨⟨Z1103,(zp false [3,29,51] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z2026,(zp false [18,24,30] [] 0 0 (by decide)),Z2026,Z2026⟩,(R (zl 55 1 [54,53,51,63,39] (by decide)) u128 128),(R (R (zp true [7,26,62] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2.1,(R (R (zp true [7,55,62] [] 0 0 (by decide)) u8 8) u72 72),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1131,(zp false [5,9,39] [] 0 0 (by decide)),Z1131,Z1131⟩,⟨Z2081,(zp false [20,23,33] [] 0 0 (by decide)),Z2081,Z2081⟩,(R u126 (zu 57 1 [59,61,41] (by decide)) 126)⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(zp true [19,35,59] [] 0 0 (by decide)),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1360,(zp false [5,29,51] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk109.1.2.2.1.2,(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩,⟨⟨(R u14 Z688 14),(zp true [28,31,47] [] 0 0 (by decide)),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u23 Z1574 23),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),(R u23 Z1574 23),(R u23 Z1574 23)⟩,bk49.2.1.2.1.2.1,(zb 28 0 (by decide))⟩,⟨⟨Z1000,(zp false [23,29] [46] 0 1 (by decide)),Z1000,Z1000⟩,⟨bk107.1.1.2.2.2.2,(zp false [17,20,24] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,(R u23 (zu 54 0 [55,62,22] (by decide)) 23),(zb 62 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (R (zp true [11,25,41] [] 0 0 (by decide)) u26 26) u90 90),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u23 Z1150 23),(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2201,(zp false [20,29,33] [] 0 0 (by decide)),Z2201,Z2201⟩,(m.sepC 59 (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [21,26,47] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1418,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),Z1418,Z1418⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [29,53,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(m.conC 5 (by decide))⟩,⟨⟨Z774,(zp true [31,47,62] [] 0 0 (by decide)),Z774,Z774⟩,⟨Z1591,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z1591,Z1591⟩,(zu 51 0 [59,35,19] (by decide)),(zb 34 5 (by decide))⟩,⟨⟨Z1027,(zp false [3,6,39] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z1877,(zp false [17,24,51] [] 0 0 (by decide)),Z1877,Z1877⟩,(R (zl 54 1 [52,50,62,38,22] (by decide)) u87 87),(R (R (zp true [7,14,38] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩,⟨⟨⟨Z161,(zp true [14,21,59] [] 0 0 (by decide)),Z161,Z161⟩,⟨(R u23 Z1168 23),(zp false [5,18,29] [] 0 0 (by decide)),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨bk107.1.2.1.2.2.2,(zp false [23,29,33] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R u126 bk109.2.2.1.2.2.2 126)⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [25,28,55] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1471,(zp false [6,24,53] [] 0 0 (by decide)),Z1471,Z1471⟩,bk49.1.1.2.1.2.2,(zb 13 4 (by decide))⟩,⟨⟨(R (R Z907 u17 17) u26 26),(zp false [5,17] [46] 0 1 (by decide)),(R (R Z907 u17 17) u26 26),(R (R Z907 u17 17) u26 26)⟩,⟨(R Z1623 u87 87),(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),(R Z1623 u87 87),(R Z1623 u87 87)⟩,(zu 51 1 [59,35,19] (by decide)),(zb 44 1 (by decide))⟩,⟨⟨(R (R Z1090 u81 81) u87 87),(zp false [3,20,29] [] 0 0 (by decide)),(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨(R u38 Z1947 38),(zp false [17,53,54] [] 0 0 (by decide)),(R u38 Z1947 38),(R u38 Z1947 38)⟩,(R u64 (zu 55 0 [63,39,23] (by decide)) 64),(R (R (R (R (zp true [7,25,31] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨bk1.2.2.1.2.1.2,(zp true [19,21,55] [] 0 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R (R Z1250 u72 72) u87 87),(zp false [5,23,30] [] 0 0 (by decide)),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨bk107.2.1.2.2.1.1,(zp false [24,29,33] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(R (R u126 (zl 61 1 [60,63,53,45,29] (by decide)) 126) u128 128)⟩,⟨⟨(R Z612 u92 92),(R (R (zp true [25,41,59] [] 0 0 (by decide)) u26 26) u90 90),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1510,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),Z1510,Z1510⟩,bk49.1.2.2.1.2.2,(zb 20 0 (by decide))⟩,⟨⟨(R (R Z983 u81 81) u87 87),(zp false [17,51] [46] 0 1 (by decide)),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R (R Z1676 u92 92) u128 128),(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,bk113.2.2.1.2.2.2,(zb 51 5 (by decide))⟩,⟨⟨Z1107,(zp false [3,33,39] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z2038,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z2038,Z2038⟩,(R (zl 55 1 [54,51,63,39,23] (by decide)) u128 128),(R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u8 8) u72 72),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z1112,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Z1112,Z1112⟩,⟨Z2047,(zp false [18,29,39] [] 0 0 (by decide)),Z2047,Z2047⟩,bk113.2.2.2.2.2.1⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u26 26) u90 90),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R (R Z1275 u17 17) u26 26),(zp false [5,23,57] [] 0 0 (by decide)),(R (R Z1275 u17 17) u26 26),(R (R Z1275 u17 17) u26 26)⟩,⟨bk107.2.1.1.2.2.2,(zp false [24,30,39] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R (zp true [25,55,59] [] 0 0 (by decide)) u26 26) u90 90),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1517,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z1517,Z1517⟩,bk113.1.2.2.1.1,(zb 23 2 (by decide))⟩,⟨⟨Z989,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z989,Z989⟩,⟨(R Z1755 u33 33),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),(R Z1755 u33 33),(R Z1755 u33 33)⟩,(m.sepC 53 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zp true [11,14,62] [] 0 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1137,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z1137,Z1137⟩,⟨(R (R Z2099 u72 72) u102 102),(zp false [20,24,29] [] 0 0 (by decide)),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R Z322 u8 8),(zp true [19,47,62] [] 0 0 (by decide)),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1383,(zp false [5,30,53] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk109.1.2.1.2.2.1,(zp false [29,30,53] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(R u64 (zu 63 0 [59,55,31] (by decide)) 64)⟩,⟨⟨Z724,(zp true [28,47,59] [] 0 0 (by decide)),Z724,Z724⟩,⟨(R u23 Z1580 23),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R u23 Z1580 23),(R u23 Z1580 23)⟩,bk113.2.1.2.2.1,(zb 29 0 (by decide))⟩,⟨⟨Z1005,(zp false [29,54] [40] 1 0 (by decide)),Z1005,Z1005⟩,⟨Z1850,(zp false [17,20,53] [] 0 0 (by decide)),Z1850,Z1850⟩,(zu 54 1 [55,52,62] (by decide)),(zb 63 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [11,26,28] [] 0 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u23 Z1155 23),(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨bk43.1.2.2.2.1.1,(zp false [20,29,57] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨(R u14 Z472 14),(zp true [21,35,62] [] 0 0 (by decide)),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1423,(zp false [6,18,29] [] 0 0 (by decide)),Z1423,Z1423⟩,(m.sepC 47 (by decide)),(zb 3 5 (by decide))⟩,⟨⟨Z813,(zp true [35,47,62] [] 0 0 (by decide)),Z813,Z813⟩,⟨Z1602,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z1602,Z1602⟩,(zl 51 0 [49,55,59,35,19] (by decide)),(zb 38 1 (by decide))⟩,⟨⟨(R Z1037 u92 92),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1884,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z1884,Z1884⟩,(R u64 (zu 55 0 [54,51,63] (by decide)) 64),(R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R (zp true [14,25,59] [] 0 0 (by decide)) u26 26) u90 90),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u23 Z1205 23),(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨bk43.2.1.2.1.2.2,(zp false [23,29,57] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,bk109.2.2.1.2.1⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1493,(zp false [6,29,39] [] 0 0 (by decide)),Z1493,Z1493⟩,bk113.1.1.1.2.2.2,(zb 14 3 (by decide))⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (zp false [5,27] [40] 0 0 (by decide)) u92 92),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R u64 Z1634 64),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),(R u64 Z1634 64),(R u64 Z1634 64)⟩,(zl 51 1 [50,55,59,35,19] (by decide)),(zb 47 1 (by decide))⟩,⟨⟨Z1096,(zp false [3,24,29] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨(R (R u38 Z1965 38) u46 46),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),(R (R u38 Z1965 38) u46 46),(R (R u38 Z1965 38) u46 46)⟩,(zu 55 1 [54,51,39] (by decide)),(R (R (R (R (zp true [7,25,55] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (R (zp true [7,35,59] [] 0 0 (by decide)) u8 8) u72 72),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1122,(zp false [5,6,54] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨(R u38 Z2051 38),(zp false [18,29,57] [] 0 0 (by decide)),(R u38 Z2051 38),(R u38 Z2051 38)⟩,(m.sepC 57 (by decide))⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [19,31,35] [] 0 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1292,(zp false [5,24,53] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨bk45.1.2.1.2.1,(zp false [24,51,57] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [26,28,38] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u14 Z1533 14),(zp false [9,24,29] [] 0 0 (by decide)),(R u14 Z1533 14),(R u14 Z1533 14)⟩,bk113.1.2.2.2.2.1,(zb 26 0 (by decide))⟩,⟨⟨Z993,(zp false [20,33] [40] 1 0 (by decide)),Z993,Z993⟩,⟨(R (R Z1780 u97 97) u102 102),(zp false [17,18,23] [] 0 0 (by decide)),(R (R Z1780 u97 97) u102 102),(R (R Z1780 u97 97) u102 102)⟩,(R u126 (zu 53 1 [52,61,21] (by decide)) 126),(zb 57 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [11,19,41] [] 0 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1142,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),Z1142,Z1142⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [20,24,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,bk107.2.2.2.1.2.2⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R (zp true [21,25,26] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1403,(zp false [5,39,53] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨(R u109 Z2328 109),(zp false [29,33,53] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u64 (zl 63 0 [62,59,55,47,31] (by decide)) 64)⟩,⟨⟨Z752,(zp true [28,59,62] [] 0 0 (by decide)),Z752,Z752⟩,⟨Z1584,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),Z1584,Z1584⟩,bk113.2.1.1.2.1,(zb 31 0 (by decide))⟩,⟨⟨Z1009,(zp false [3,5,20] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1863,(zp false [17,23,39] [] 0 0 (by decide)),Z1863,Z1863⟩,(zu 54 1 [55,62,38] (by decide)),(R (R (zp true [7,11,55] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [11,47,62] [] 0 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u23 Z1161 23),(zp false [5,17,51] [] 0 0 (by decide)),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R (zp true [25,26,55] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R Z1435 u26 26),(R (zp false [6,23,27] [] 0 0 (by decide)) u92 92),(R Z1435 u26 26),(R Z1435 u26 26)⟩,(zu 47 1 [43,39,15] (by decide)),(zb 11 2 (by decide))⟩,⟨⟨(R Z826 u78 78),(zp true [55,59,62] [] 0 0 (by decide)),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1610,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z1610,Z1610⟩,(zu 51 1 [50,59,19] (by decide)),(zb 41 2 (by decide))⟩,⟨⟨(R Z1041 u92 92),(zp false [3,17,20] [] 0 0 (by decide)),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1888,(zp false [17,29,39] [] 0 0 (by decide)),Z1888,Z1888⟩,(R u64 (zu 55 0 [53,51,63] (by decide)) 64),(R (R (zp true [7,19,55] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,(zp true [14,28,59] [] 0 0 (by decide)),Z187,Z187⟩,⟨(R Z1227 u8 8),(zp false [5,20,51] [] 0 0 (by decide)),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨bk43.2.1.2.2.2.1,(zp false [23,33,53] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(R u126 (zu 61 1 [57,53,45] (by decide)) 126)⟩,⟨⟨(R Z586 u16 16),(R (R (zp true [25,35,47] [] 0 0 (by decide)) u26 26) u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1498,(zp false [6,53,54] [] 0 0 (by decide)),Z1498,Z1498⟩,(R u113 (R (R (zl 48 1 [49,50,52,56,32,16] (by decide)) u81 81) u97 97) 113),(zb 17 2 (by decide))⟩,⟨⟨Z936,(zp false [9,20] [40] 1 0 (by decide)),Z936,Z936⟩,⟨(R Z1646 u16 16),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),(R Z1646 u16 16),(R Z1646 u16 16)⟩,bk49.2.1.2.2.2.2,(zb 48 0 (by decide))⟩,⟨⟨Z1100,(zp false [3,29,30] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z2017,(zp false [18,23,53] [] 0 0 (by decide)),Z2017,Z2017⟩,(zu 55 1 [53,51,23] (by decide)),(R (R (zp true [7,26,31] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (zp true [7,38,62] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1127,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),Z1127,Z1127⟩,⟨(R u38 Z2061 38),(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),(R u38 Z2061 38),(R u38 Z2061 38)⟩,(R u126 (zu 57 1 [56,59,61] (by decide)) 126)⟩,⟨⟨(R (R Z294 u72 72) u78 78),(zp true [19,31,59] [] 0 0 (by decide)),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R (R Z1304 u81 81) u90 90),(zp false [5,29,30] [] 0 0 (by decide)),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [26,35,38] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u126 Z1560 126),(zp false [9,29,53] [] 0 0 (by decide)),(R u126 Z1560 126),(R u126 Z1560 126)⟩,bk113.1.2.2.2.2.2,(zb 27 2 (by decide))⟩,⟨⟨Z997,(zp false [20,54] [40] 1 0 (by decide)),Z997,Z997⟩,⟨(R Z1807 u33 33),(zp false [17,18,39] [] 0 0 (by decide)),(R Z1807 u33 33),(R Z1807 u33 33)⟩,(R u126 (zu 53 1 [49,61,21] (by decide)) 126),(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (R (zp true [11,25,31] [] 0 0 (by decide)) u26 26) u90 90),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1146,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z1146,Z1146⟩,⟨(R Z2176 u46 46),(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),(R Z2176 u46 46),(R Z2176 u46 46)⟩,bk107.2.2.2.2.2.2⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [21,25,55] [] 0 0 (by decide)) u26 26) u90 90),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1409 u92 92),(zp false [5,53,57] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [29,39,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(m.conC 3 (by decide))⟩,⟨⟨Z767,(zp true [31,41,55] [] 0 0 (by decide)),Z767,Z767⟩,⟨Z1588,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),Z1588,Z1588⟩,(zl 50 1 [51,54,58,34,18] (by decide)),(zb 33 3 (by decide))⟩,⟨⟨Z1021,(zp false [3,5,39] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1874,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z1874,Z1874⟩,(R (zl 54 1 [55,52,50,38,22] (by decide)) u87 87),(R (R (zp true [7,14,28] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [14,19,55] [] 0 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u23 Z1165 23),(zp false [5,18,20] [] 0 0 (by decide)),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R u126 bk109.2.2.2.1.2.2 126)⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [25,28,38] [] 0 0 (by decide)) u26 26) u90 90),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1466,(zp false [6,24,29] [] 0 0 (by decide)),Z1466,Z1466⟩,(R (zl 47 1 [46,43,39,63,15] (by decide)) u128 128),(zb 13 1 (by decide))⟩,⟨⟨(R (R Z904 u17 17) u26 26),(zp false [3,39] [40] 1 0 (by decide)),(R (R Z904 u17 17) u26 26),(R (R Z904 u17 17) u26 26)⟩,⟨(R Z1619 u87 87),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),(R Z1619 u87 87),(R Z1619 u87 87)⟩,(zu 51 1 [55,59,35] (by decide)),(zb 42 2 (by decide))⟩,⟨⟨Z1076,(zp false [3,18,29] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨bk109.1.1.2.2.2.2,(zp false [17,29,57] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(R u64 (zu 55 0 [53,63,23] (by decide)) 64),(R (R (zp true [7,21,28] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,(zp true [14,47,55] [] 0 0 (by decide)),Z191,Z191⟩,⟨Z1245,(zp false [5,23,24] [] 0 0 (by decide)),Z1245,Z1245⟩,⟨bk43.2.2.1.1.1,(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(R (R u126 (zl 61 1 [60,63,57,53,45] (by decide)) 126) u128 128)⟩,⟨⟨Z596,(R (R (zp true [25,38,55] [] 0 0 (by decide)) u26 26) u90 90),Z596,Z596⟩,⟨Z1506,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z1506,Z1506⟩,bk49.1.2.1.2.2.1,(zb 18 0 (by decide))⟩,⟨⟨Z970,(zp false [17,23] [46] 0 1 (by decide)),Z970,Z970⟩,⟨Z1665,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),Z1665,Z1665⟩,bk113.2.2.1.1.2.1,(zb 51 2 (by decide))⟩,⟨⟨Z1104,(zp false [3,29,53] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z2028,(zp false [18,24,39] [] 0 0 (by decide)),Z2028,Z2028⟩,(R (zl 55 1 [54,53,51,63,23] (by decide)) u128 128),(R (R (zp true [7,28,35] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.2,(R (R (zp true [7,59,62] [] 0 0 (by decide)) u8 8) u72 72),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1132,(zp false [5,9,53] [] 0 0 (by decide)),Z1132,Z1132⟩,⟨Z2083,(zp false [20,23,51] [] 0 0 (by decide)),Z2083,Z2083⟩,(R u126 (zu 57 1 [61,49,41] (by decide)) 126)⟩,⟨⟨(R (R Z298 u78 78) u102 102),(zp true [19,35,62] [] 0 0 (by decide)),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1361,(zp false [5,29,53] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk109.2.1.1.2.1,(R (zp false [27,30,39] [] 0 0 (by decide)) u92 92),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(R u64 (zu 63 0 [62,55,47] (by decide)) 64)⟩,⟨⟨(R (R (R u14 Z693 14) u16 16) u46 46),(zp true [28,31,59] [] 0 0 (by decide)),(R (R (R u14 Z693 14) u16 16) u46 46),(R (R (R u14 Z693 14) u16 16) u46 46)⟩,⟨Z1575,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z1575,Z1575⟩,bk49.2.1.1.2.2.2,(zb 28 1 (by decide))⟩,⟨⟨Z1001,(zp false [23,51] [46] 0 1 (by decide)),Z1001,Z1001⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,(R u23 (zu 54 0 [55,38,22] (by decide)) 23),(m.conC 6 (by decide))⟩⟩,⟨⟨⟨Z87,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z87,Z87⟩,⟨(R u23 Z1151 23),(zp false [5,17,18] [] 0 0 (by decide)),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2202,(zp false [20,29,39] [] 0 0 (by decide)),Z2202,Z2202⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [21,26,55] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1419,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Z1419,Z1419⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [29,53,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(m.conC 11 (by decide))⟩,⟨⟨Z775,(zp true [31,55,59] [] 0 0 (by decide)),Z775,Z775⟩,⟨(R u23 Z1592 23),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(zl 51 0 [50,49,55,59,19] (by decide)),(zb 35 1 (by decide))⟩,⟨⟨Z1028,(zp false [3,9,39] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1879,(zp false [17,24,53] [] 0 0 (by decide)),Z1879,Z1879⟩,(m.sepC 55 (by decide)),(R (R (zp true [7,14,55] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (zp true [14,25,26] [] 0 0 (by decide)) u26 26) u90 90),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u23 Z1170 23),(zp false [5,18,51] [] 0 0 (by decide)),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨bk107.1.2.1.2.2.1,(zp false [23,29,39] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [25,28,59] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1477,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),Z1477,Z1477⟩,bk49.1.1.2.2.2.2,(zb 13 5 (by decide))⟩,⟨⟨(R (R Z908 u17 17) u26 26),(zp false [5,20] [40] 1 0 (by decide)),(R (R Z908 u17 17) u26 26),(R (R Z908 u17 17) u26 26)⟩,⟨(R Z1624 u87 87),(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),(R Z1624 u87 87),(R Z1624 u87 87)⟩,(zl 51 1 [50,49,55,59,35] (by decide)),(zb 44 2 (by decide))⟩,⟨⟨(R (R Z1091 u81 81) u87 87),(zp false [3,20,39] [] 0 0 (by decide)),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨(R u38 Z1955 38),(zp false [18,20,23] [] 0 0 (by decide)),(R u38 Z1955 38),(R u38 Z1955 38)⟩,(zl 55 0 [54,53,51,39,23] (by decide)),(R (R (R (R (zp true [7,25,35] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [19,25,26] [] 0 0 (by decide)) u26 26) u90 90),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R (R Z1251 u72 72) u87 87),(zp false [5,23,33] [] 0 0 (by decide)),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨bk107.2.1.2.1.1,(zp false [24,29,39] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R u126 (zl 61 1 [60,57,53,45,29] (by decide)) 126)⟩,⟨⟨(R Z614 u92 92),(R (R (zp true [25,41,62] [] 0 0 (by decide)) u26 26) u90 90),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1513,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z1513,Z1513⟩,bk49.1.2.2.1.2.1,(zb 20 2 (by decide))⟩,⟨⟨(R (R Z984 u81 81) u87 87),(zp false [18,20] [40] 1 0 (by decide)),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R (R Z1677 u92 92) u128 128),(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,bk113.2.2.1.2.2.1,(zb 53 2 (by decide))⟩,⟨⟨Z1108,(zp false [3,39,51] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z2041,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z2041,Z2041⟩,(R (zl 55 1 [53,51,63,39,23] (by decide)) u128 128),(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
